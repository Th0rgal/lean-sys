/-
  LeanSys.Reactor: Non-Blocking Poll Reactor & Pipelined HTTP/1.1 Keep-Alive Multiplexer
  (`0 import Lean`, `0 sorryAx`)
  - Gated by `LeanSys.Spec.verifyPollInterest` (`leansys_verify_poll_interest`)
  - Supports multi-request HTTP/1.1 Keep-Alive connection reuse, pipelined carryover buffering
    across consecutive requests on the same socket, and explicit error responses (`400`/`401`/`413`/`431`)
    before closing malformed or unauthorized sessions.
-/
import LeanSys.Spec
import LeanSys.Posix
import LeanSys.Http

namespace LeanSys.Reactor

open LeanSys.Spec
open LeanSys.Posix
open LeanSys.Http

/-- Reactor configuration for multiplexed & keep-alive connections. -/
structure ReactorConfig where
  maxConns        : UInt32 := 128
  maxKeepAliveReq : UInt32 := 64
  maxIdleMs       : UInt32 := 2000
  expectedBearer? : Option String := none

/-- Serialize an `HttpResponse` with configurable `Connection: keep-alive` or `close`. -/
def toKeepAliveWireBytes (r : HttpResponse) (keepAlive : Bool) : ByteArray :=
  let statusText := HttpResponse.reasonPhrase r.status
  let connHdr := if keepAlive then "keep-alive" else "close"
  let head :=
    s!"HTTP/1.1 {r.status} {statusText}\r\n" ++
    s!"Content-Type: {r.contentType}\r\n" ++
    s!"Content-Length: {r.body.size}\r\n" ++
    s!"Connection: {connHdr}\r\n\r\n"
  head.toUTF8 ++ r.body

/-- Serve a keep-alive HTTP/1.1 session on `clientFd`, preserving pipelined `carry` bytes across requests
    and gating every request via `leansys_verify_poll_interest`. -/
def serveKeepAliveSession (cfg : ReactorConfig) (activeConns : UInt32) (clientFd : Fd)
    (handler : HttpRequest → IO HttpResponse) : IO Nat := do
  let mut reqsServed : Nat := 0
  let mut carry := ByteArray.empty
  try
    let mut keepGoing := true
    while keepGoing do
      if verifyPollInterest activeConns cfg.maxConns reqsServed.toUInt32 cfg.maxKeepAliveReq 0 cfg.maxIdleMs != 1 then
        break
      match ← readHttpRequestStream clientFd carry cfg.expectedBearer? cfg.maxIdleMs with
      | .error errMsg =>
        if errMsg != "empty_socket_read" then
          let code := statusForParseError errMsg
          let errResp := HttpResponse.json code s!"\{\"ok\":false,\"error\":\"{errMsg}\"}"
          discard <| writeAll clientFd (toKeepAliveWireBytes errResp false) false
        keepGoing := false
      | .ok (req, nextCarry) =>
        carry := nextCarry
        reqsServed := reqsServed + 1
        let wantsClose := req.headers.any (fun (k, v) =>
          asciiEqIgnoreCase k "connection" && asciiEqIgnoreCase v "close")
        let canKeepAlive := !wantsClose &&
          verifyPollInterest activeConns cfg.maxConns reqsServed.toUInt32 cfg.maxKeepAliveReq 0 cfg.maxIdleMs == 1
        let resp ← handler req
        discard <| writeAll clientFd (toKeepAliveWireBytes resp canKeepAlive) false
        if !canKeepAlive then
          keepGoing := false
  finally
    discard <| closeFd clientFd
  return reqsServed

/-- Run the non-blocking poll reactor loop for up to `maxSessions` client connections. -/
def runReactorLoop (cfg : ReactorConfig) (listenFd : Fd) (maxSessions : Nat := 1)
    (handler : HttpRequest → IO HttpResponse) : IO Nat := do
  let mut totalReqs : Nat := 0
  let mut sessions : Nat := 0
  while sessions < maxSessions do
    match ← tcpAcceptPoll listenFd cfg.maxIdleMs with
    | .ok clientFd =>
      let n ← serveKeepAliveSession cfg 1 clientFd handler
      totalReqs := totalReqs + n
      sessions := sessions + 1
    | .error _ =>
      break
  return totalReqs


/-! ## Layer I `StepReactor` Runtime Driver & Multi-FD Non-Blocking Event Multiplexer -/

/-- Inbound event delivered to a pure `StepReactorSpec` state machine. -/
inductive ReactorEvent (Msg : Type) where
  | message (epoch : UInt64) (dedupKey : UInt64) (cost : UInt64) (payload : Msg)
  | tick (nowMs : UInt64)
  | childExited (pid : UInt32) (exitCode : UInt32)
  deriving Repr

/-- Outbound side-effect command emitted by a pure `StepReactorSpec` step. -/
inductive ReactorEffect (Out : Type) where
  | emitOutput (payload : Out)
  | appendWal (key : String) (val : ByteArray)
  | rejectTransition (reason : String)

/-- Governed state wrapper composing monotonic fencing epoch (`LinearLeaseSpec`), bounded outbox dedup ring
    (`IdempotentOutboxSpec`), and resource quota accounting (`QuotaCircuitSpec`) gated by `leansys_verify_step_reactor`. -/
structure GovernedReactorState (S : Type) where
  minEpoch    : UInt64 := 0
  usedQuota   : UInt64 := 0
  quotaCap    : UInt64 := 1048576
  activeConns : UInt32 := 0
  maxConns    : UInt32 := 62
  seenKeys    : Array UInt64 := #[]
  appState    : S

/-- Execute one pure deterministic `GovernedReactorState` step gated by `leansys_verify_step_reactor`. -/
def stepGoverned (st : GovernedReactorState S) (ev : ReactorEvent Msg)
    (onMsg : S → Msg → S × Array Out) : GovernedReactorState S × Array (ReactorEffect Out) :=
  match ev with
  | .tick _ => (st, #[])
  | .childExited _ _ => (st, #[])
  | .message epoch dedupKey cost msg =>
    let seen : UInt8 := if st.seenKeys.contains dedupKey then 1 else 0
    let nextUsed := st.usedQuota + cost
    if nextUsed < st.usedQuota ||
       verifyStepReactor epoch st.minEpoch nextUsed st.quotaCap st.activeConns st.maxConns seen != 1 then
      (st, #[.rejectTransition "step_reactor_gate_rejected"])
    else
      let (s', outs) := onMsg st.appState msg
      let nextSeen := if st.seenKeys.size >= 256 then (st.seenKeys.extract 1 st.seenKeys.size).push dedupKey else st.seenKeys.push dedupKey
      let st' : GovernedReactorState S := {
        st with
        minEpoch := epoch
        usedQuota := nextUsed
        seenKeys := nextSeen
        appState := s'
      }
      (st', outs.map ReactorEffect.emitOutput)

/-- Per-connection non-blocking HTTP/1.1 state machine inside the multi-FD `pollFdSet` multiplexer. -/
private structure ConnSlot where
  fd         : Fd
  rxBuf      : ByteArray := ByteArray.empty
  txBuf      : ByteArray := ByteArray.empty
  txOff      : Nat := 0
  reqsServed : Nat := 0
  closeAfter : Bool := false
  openedMs   : UInt64 := 0
  deriving Inhabited

/-- True non-blocking multi-FD `poll(2)` HTTP/1.1 Keep-Alive + subprocess multiplexer (`runMultiplexedReactor`):
    Simultaneously multiplexes `listenFd` + up to `61` concurrent non-blocking Keep-Alive client connections
    AND optional non-blocking `ChildGroup` reaping (`waitOrKillGroup _ 0 true`), so a slow client stalling mid-header
    never blocks sibling connections on the same thread. Every connection admission and request step is gated by
    `leansys_verify_poll_interest` and `leansys_verify_step_reactor`, and cleanup (`try ... finally`) closes all
    accepted sockets and kills/reaps remaining watched subprocesses even if `handler` throws or `maxLoopMs` expires. -/
def runMultiplexedReactor (cfg : ReactorConfig) (listenFd : Fd)
    (targetRequests : Nat) (handler : HttpRequest → IO HttpResponse)
    (watchedChildren : Array ChildGroup := #[])
    (maxLoopMs : UInt64 := 5000) : IO (Nat × Array (UInt32 × UInt32)) := do
  discard <| setNonBlocking listenFd true
  let capConns := Nat.min 61 cfg.maxConns.toNat
  let tStart ← IO.monoNanosNow
  let slotsRef ← IO.mkRef (#[] : Array ConnSlot)
  let completedRef ← IO.mkRef (0 : Nat)
  let reapedRef ← IO.mkRef (#[] : Array (UInt32 × UInt32))
  let pendingRef ← IO.mkRef watchedChildren

  try
    while (← completedRef.get) < targetRequests || !(← slotsRef.get).isEmpty || !(← pendingRef.get).isEmpty do
      let nowNs ← IO.monoNanosNow
      let elapsedMs : UInt64 := ((nowNs - tStart) / 1000000).toUInt64
      if elapsedMs > maxLoopMs then
        break
      if (← completedRef.get) >= targetRequests && (← slotsRef.get).isEmpty && (← pendingRef.get).isEmpty then
        break

      -- Poll any watched subprocess groups without blocking (`WNOHANG`)
      let curPending ← pendingRef.get
      let mut stillRunning : Array ChildGroup := #[]
      for cg in curPending do
        match ← waitOrKillGroup cg 0 true with
        | .ok (some code) => reapedRef.modify (·.push (cg.pid, code))
        | .ok none => stillRunning := stillRunning.push cg
        | .error .eintr => stillRunning := stillRunning.push cg
        | .error _ => pure ()
      pendingRef.set stillRunning

      if (← completedRef.get) >= targetRequests && (← slotsRef.get).isEmpty && (← pendingRef.get).isEmpty then
        break

      -- Build multi-FD poll array: index 0 is `listenFd` (while accepting), indices `1..slots.size` are client FDs
      let mut slots ← slotsRef.get
      let mut pollFds : Array Fd := #[listenFd]
      let mut outMask : UInt64 := 0
      for i in [0:slots.size] do
        let s := slots[i]!
        pollFds := pollFds.push s.fd
        if s.txOff < s.txBuf.size then
          outMask := outMask ||| ((1 : UInt64) <<< (i + 1).toUInt64)

      let sliceTimeout : UInt32 := if (← pendingRef.get).isEmpty then 25 else 5
      let readyIdxs ← match ← pollFdSet pollFds sliceTimeout outMask with
        | .ok r => pure r
        | .error _ => pure #[]

      -- 1. Accept any ready incoming connections on `listenFd` (slot 0)
      if readyIdxs.contains 0 && slots.size < capConns && (← completedRef.get) < targetRequests then
        let mut acceptMore := true
        while acceptMore && slots.size < capConns do
          match ← tcpAcceptPoll listenFd 0 with
          | .ok cfd =>
            if verifyPollInterest (slots.size + 1).toUInt32 cfg.maxConns 0 cfg.maxKeepAliveReq 0 cfg.maxIdleMs == 1 then
              discard <| setNonBlocking cfd true
              slots := slots.push { fd := cfd, openedMs := elapsedMs }
              slotsRef.set slots
            else
              discard <| closeFd cfd
              acceptMore := false
          | .error _ =>
            acceptMore := false

      -- 2. Advance every active client connection state machine without blocking.
      -- Keep `slotsRef` synchronized with the exact live open descriptors before every `handler` call and on `closeFd`,
      -- so exception cleanup (`finally`) never closes an already-dropped (and potentially reused) descriptor.
      let mut nextSlots : Array ConnSlot := #[]
      for idx in [0:slots.size] do
        let mut s := slots[idx]!
        let mut dropConn := false
        let idleAge : UInt32 := (elapsedMs - s.openedMs).toUInt32
        if idleAge > cfg.maxIdleMs then
          dropConn := true
        else if readyIdxs.contains (idx + 1) then
          if s.txOff >= s.txBuf.size && !s.closeAfter then
            let chunk ← readStreamChunk s.fd 16384
            if chunk.isEmpty then
              -- Either EOF or EAGAIN on non-blocking socket; if poll reported ready with 0 bytes, peer closed or stalled
              if s.rxBuf.isEmpty then
                dropConn := true
            else
              s := { s with rxBuf := if s.rxBuf.isEmpty then chunk else s.rxBuf ++ chunk, openedMs := elapsedMs }

          -- Drain all complete pipelined frames already buffered in `s.rxBuf`
          let mut parseLoop := !dropConn && !s.closeAfter && !s.rxBuf.isEmpty
          while parseLoop do
            match tryParseIncremental s.rxBuf cfg.expectedBearer? with
            | .error errMsg =>
              let code := statusForParseError errMsg
              let errResp := HttpResponse.json code s!"\{\"ok\":false,\"error\":\"{errMsg}\"}"
              let remTx := if s.txOff == 0 then s.txBuf else s.txBuf.extract s.txOff s.txBuf.size
              s := { s with rxBuf := ByteArray.empty, txBuf := remTx ++ toKeepAliveWireBytes errResp false, txOff := 0, closeAfter := true }
              parseLoop := false
            | .ok none =>
              parseLoop := false
            | .ok (some (req, rem)) =>
              let nextReqs := s.reqsServed + 1
              if verifyStepReactor 1 1 nextReqs.toUInt64 cfg.maxKeepAliveReq.toUInt64 (nextSlots.size + (slots.size - idx)).toUInt32 cfg.maxConns 0 != 1 then
                dropConn := true
                parseLoop := false
              else
                let wantsClose := req.headers.any fun (k, v) =>
                  asciiEqIgnoreCase k "connection" && asciiEqIgnoreCase v "close"
                let activeCount := (nextSlots.size + (slots.size - idx)).toUInt32
                let canKeep := !wantsClose &&
                  verifyPollInterest activeCount cfg.maxConns nextReqs.toUInt32 cfg.maxKeepAliveReq 0 cfg.maxIdleMs == 1
                slotsRef.set ((nextSlots.push s) ++ slots.extract (idx + 1) slots.size)
                let resp ← handler req
                completedRef.modify (· + 1)
                let remTx := if s.txOff == 0 then s.txBuf else s.txBuf.extract s.txOff s.txBuf.size
                s := {
                  s with
                  rxBuf := rem
                  txBuf := remTx ++ toKeepAliveWireBytes resp canKeep
                  txOff := 0
                  reqsServed := nextReqs
                  closeAfter := !canKeep
                  openedMs := elapsedMs
                }
                if !canKeep || rem.isEmpty then
                  parseLoop := false

        -- Flush outbound response slice `[s.txOff, s.txBuf.size)` via partial-write cursor tracking (`writeSlicePartial`)
        if !dropConn && s.txOff < s.txBuf.size then
          let pendingSlice : ByteSlice := { ba := s.txBuf, off := s.txOff, len := s.txBuf.size - s.txOff }
          match ← writeSlicePartial s.fd pendingSlice with
          | .ok sent =>
            let newOff := s.txOff + sent
            if newOff >= s.txBuf.size then
              s := { s with txBuf := ByteArray.empty, txOff := 0 }
              if s.closeAfter then
                dropConn := true
            else
              s := { s with txOff := newOff, openedMs := elapsedMs }
          | .error .eagain => pure ()
          | .error _ => dropConn := true

        if dropConn then
          slotsRef.set (nextSlots ++ slots.extract (idx + 1) slots.size)
          discard <| closeFd s.fd
        else
          nextSlots := nextSlots.push s
      slotsRef.set nextSlots
  finally
    let leftoverSlots ← slotsRef.get
    slotsRef.set #[]
    for s in leftoverSlots do
      discard <| closeFd s.fd
    let leftoverChildren ← pendingRef.get
    pendingRef.set #[]
    for cg in leftoverChildren do
      match ← waitOrKillGroup cg 9 false with
      | .ok (some code) => reapedRef.modify (·.push (cg.pid, code))
      | _ => pure ()
    discard <| setNonBlocking listenFd false

  return (← completedRef.get, ← reapedRef.get)

/-- Configuration for a governed SSE / HTTP/1.1 streaming reverse-proxy splice (`relayHttpStream`). -/
structure StreamRelayConfig where
  prefillMaxMs    : UInt64 := 600000
  idleMaxMs       : UInt64 := 120000
  keepaliveMs     : UInt64 := 10000
  maxBufferBytes  : UInt64 := 4194304
  keepaliveComment : ByteArray := ": keepalive\n\n".toUTF8

/-- Summary telemetry returned when a governed `relayHttpStream` session completes or aborts. -/
structure StreamRelayStats where
  bytesForwarded  : UInt64 := 0
  chunksForwarded : UInt64 := 0
  keepalivesSent  : UInt64 := 0
  firstByteMs     : UInt64 := 0
  abortedByClient : Bool := false
  abortedByGate   : Bool := false
  deriving Repr, DecidableEq

/-- True iff `ba` ends at a clean SSE event boundary (`\n\n` or `\r\n\r\n`), preventing mid-event comment injection. -/
@[inline]
def endsAtSseBoundary (ba : ByteArray) : Bool :=
  let n := ba.size
  (n >= 2 && ba.get! (n - 2) == 10 && ba.get! (n - 1) == 10) ||
  (n >= 4 && ba.get! (n - 4) == 13 && ba.get! (n - 3) == 10 && ba.get! (n - 2) == 13 && ba.get! (n - 1) == 10)

/-- Non-blocking HTTP/1.1 / SSE streaming splice between `clientFd` and `upstreamFd` (`relayHttpStream`):
    - Sends `upstreamReqWire` to `upstreamFd` using partial non-blocking writes while simultaneously watching `clientFd`
      for early disconnect (`POLLIN=EOF` / `POLLHUP`) via `pollFdSet`.
    - Once upstream headers arrive, immediately emits SSE-safe response headers (or forwards upstream headers/status)
      and splices chunks with zero full-response buffering, bounded backpressure (`cfg.maxBufferBytes`),
      and `leansys_verify_stream_relay` dual-clock (`prefillMaxMs` vs `idleMaxMs`) + `: keepalive\n\n` enforcement.
    - Guarantees deterministic `closeFd upstreamFd` inside `finally` on the exact tick `clientFd` disconnects or
      any deadline trips, immediately freeing upstream vLLM KV-cache / compute slots. -/
def relayHttpStream (cfg : StreamRelayConfig) (clientFd upstreamFd : Fd)
    (upstreamReqWire : ByteArray) (initialHeartbeatHeader? : Option ByteArray := none) :
    IO (SysResult StreamRelayStats) := do
  discard <| setNonBlocking clientFd true
  discard <| setNonBlocking upstreamFd true
  let tStartNs ← IO.monoNanosNow
  let mut upTxOff : Nat := 0
  let mut clientTxBuf : ByteArray := initialHeartbeatHeader?.getD ByteArray.empty
  let mut clientTxOff : Nat := 0
  let mut firstChunkSeen : UInt8 := 0
  let mut atBoundary : UInt8 := if initialHeartbeatHeader?.isSome then 1 else 0
  let mut lastActivityMs : UInt64 := 0
  let mut lastKeepaliveMs : UInt64 := 0
  let mut stats : StreamRelayStats := {}
  let mut done := false
  try
    while !done do
      let nowNs ← IO.monoNanosNow
      let elapsedMs : UInt64 := ((nowNs - tStartNs) / 1000000).toUInt64
      let idleMs : UInt64 := elapsedMs - lastActivityMs
      let kaIdleMs : UInt64 := elapsedMs - lastKeepaliveMs
      let pendingTx : UInt64 := (clientTxBuf.size - clientTxOff).toUInt64

      let gateVerdict := verifyStreamRelay 0 0 firstChunkSeen atBoundary
        elapsedMs cfg.prefillMaxMs idleMs cfg.idleMaxMs cfg.keepaliveMs pendingTx cfg.maxBufferBytes
      if gateVerdict == 0 then
        stats := { stats with abortedByGate := true }
        break
      if gateVerdict == 1 && kaIdleMs >= cfg.keepaliveMs && upTxOff >= upstreamReqWire.size then
        clientTxBuf := cfg.keepaliveComment
        clientTxOff := 0
        lastKeepaliveMs := elapsedMs
        stats := { stats with keepalivesSent := stats.keepalivesSent + 1 }

      let mut outMask : UInt64 := 0
      if clientTxOff < clientTxBuf.size then
        outMask := outMask ||| 1 -- index 0 = `clientFd`
      if upTxOff < upstreamReqWire.size then
        outMask := outMask ||| 2 -- index 1 = `upstreamFd`

      let ready ← match ← pollFdSet #[clientFd, upstreamFd] 50 outMask with
        | .ok r => pure r
        | .error _ =>
          stats := { stats with abortedByGate := true }
          break

      -- 1. Flush pending outbound bytes to `clientFd` (index 0) and check for downstream disconnect (`EOF` / `POLLHUP`)
      if clientTxOff < clientTxBuf.size then
        let slice : ByteSlice := { ba := clientTxBuf, off := clientTxOff, len := clientTxBuf.size - clientTxOff }
        match ← writeSlicePartial clientFd slice with
        | .ok sent =>
          let nextOff := clientTxOff + sent
          if nextOff >= clientTxBuf.size then
            clientTxBuf := ByteArray.empty
            clientTxOff := 0
          else
            clientTxOff := nextOff
        | .error .eagain => pure ()
        | .error _ =>
          stats := { stats with abortedByClient := true }
          break

      if ready.contains 0 && (outMask &&& 1) == 0 then
        -- Only when `POLLOUT` was NOT requested on `clientFd`, ready index 0 strictly means `POLLIN` / `POLLHUP` / `POLLERR`.
        -- Because the downstream HTTP request body was already parsed, a 0-byte read here is true client EOF/abort!
        let probe ← readStreamChunk clientFd 256
        if probe.isEmpty then
          stats := { stats with abortedByClient := true }
          break

      -- 2. Flush outbound request wire to `upstreamFd` (index 1)
      if upTxOff < upstreamReqWire.size then
        let reqSlice : ByteSlice := { ba := upstreamReqWire, off := upTxOff, len := upstreamReqWire.size - upTxOff }
        match ← writeSlicePartial upstreamFd reqSlice with
        | .ok sent =>
          upTxOff := upTxOff + sent
          lastActivityMs := elapsedMs
        | .error .eagain => pure ()
        | .error _ =>
          stats := { stats with abortedByGate := true }
          break

      -- 3. Splice readable upstream chunks (`upstreamFd`, index 1) when downstream backpressure permits
      let curPending := clientTxBuf.size - clientTxOff
      if ready.contains 1 && (outMask &&& 2) == 0 && upTxOff >= upstreamReqWire.size && curPending.toUInt64 < cfg.maxBufferBytes then
        let budget := Nat.min 32768 (cfg.maxBufferBytes.toNat - curPending)
        let chunk ← readStreamChunk upstreamFd budget
        if chunk.isEmpty then
          -- Clean upstream EOF: flush any remaining `clientTxBuf` before exiting
          while clientTxOff < clientTxBuf.size do
            let remSlice : ByteSlice := { ba := clientTxBuf, off := clientTxOff, len := clientTxBuf.size - clientTxOff }
            match ← writeSlicePartial clientFd remSlice with
            | .ok s => clientTxOff := clientTxOff + s
            | .error .eagain =>
              match ← pollFdSet #[clientFd] 50 1 with
              | .ok _ => pure ()
              | .error _ => break
            | .error _ =>
              stats := { stats with abortedByClient := true }
              break
          done := true
        else
          let payloadChunk ←
            if firstChunkSeen == 0 && initialHeartbeatHeader?.isSome then
              -- Strip upstream HTTP response header block if we already sent SSE headers early during prefill/swap
              match findHeaderEnd? chunk with
              | some bStart => pure (chunk.extract bStart chunk.size)
              | none => pure ByteArray.empty
            else
              pure chunk
          if firstChunkSeen == 0 then
            firstChunkSeen := 1
            stats := { stats with firstByteMs := elapsedMs }
          lastActivityMs := elapsedMs
          lastKeepaliveMs := elapsedMs
          if !payloadChunk.isEmpty then
            atBoundary := if endsAtSseBoundary payloadChunk then 1 else 0
            let remTx := if clientTxOff == 0 then clientTxBuf else clientTxBuf.extract clientTxOff clientTxBuf.size
            clientTxBuf := remTx ++ payloadChunk
            clientTxOff := 0
            stats := {
              stats with
              bytesForwarded := stats.bytesForwarded + payloadChunk.size.toUInt64
              chunksForwarded := stats.chunksForwarded + 1
            }
  finally
    discard <| closeFd upstreamFd
  return .ok stats

/-! ## Wave 2a — Verified `epoll`/`kqueue` + pure-Lean bounded timer-wheel reactor -/

/-- A single pending timer entry `(fd, deadline)` with absolute monotone `UInt64` nanosecond deadline. -/
structure TimerEntry where
  fd       : Nat
  deadline : UInt64
  deriving DecidableEq, Repr

/-- Hierarchical, **bounded** timer wheel with strictly positive geometry (`hpos_levels`, `hpos_slots`)
    and bounded capacity (`hmax : levels * slots ≤ maxSlots`). -/
structure TimerWheel where
  levels      : Nat
  slots       : Nat
  maxSlots    : Nat
  entries     : Array TimerEntry
  hpos_levels : 0 < levels
  hpos_slots  : 0 < slots
  hmax        : levels * slots ≤ maxSlots

/-- Insert is total and appends exactly one timer entry. -/
def TimerWheel.insert (w : TimerWheel) (fd : Nat) (deadlineNs : UInt64) : TimerWheel :=
  { w with entries := w.entries.push { fd := fd, deadline := deadlineNs } }

/-- Cancel removes **every** pending deadline for `fd` and frames all others. -/
def TimerWheel.cancel (w : TimerWheel) (fd : Nat) : TimerWheel :=
  { w with entries := w.entries.filter (fun e => e.fd != fd) }

/-- Fire all entries with `e.deadline ≤ nowNs` and keep all entries with `nowNs < e.deadline`. -/
def TimerWheel.popExpired (w : TimerWheel) (nowNs : UInt64) : TimerWheel × Array TimerEntry :=
  let fired := w.entries.filter (fun e => decide (e.deadline ≤ nowNs))
  let rem   := w.entries.filter (fun e => decide (nowNs < e.deadline))
  ({ w with entries := rem }, fired)

/-- **Bounded-wheel invariant:** every reachable wheel keeps `0 < levels`, `0 < slots`,
    and `levels * slots ≤ maxSlots`. -/
theorem TimerWheel.levels_bounded (w : TimerWheel) :
    0 < w.levels ∧ 0 < w.slots ∧ w.levels * w.slots ≤ w.maxSlots :=
  ⟨w.hpos_levels, w.hpos_slots, w.hmax⟩

/-- **Frozen target obligation (Wave 2a):** the inserted entry is pending immediately after `insert`. -/
theorem TimerWheel.insert_lookup (w : TimerWheel) (fd : Nat) (d : UInt64) :
    { fd := fd, deadline := d } ∈ (w.insert fd d).entries := by
  simp [TimerWheel.insert]

set_option linter.unusedVariables false in
/-- **Frozen target obligation (Wave 2a):** every pending entry of `fd` is gone after `cancel fd`.
    The frozen binder name `h` is mandated by ROADMAP_V2 §4.2; it is unused because the proof
    proceeds by contradiction from membership in the cancelled array. -/
theorem TimerWheel.cancel_removes (w : TimerWheel) (fd : Nat) (d : UInt64)
    (h : { fd := fd, deadline := d } ∈ w.entries) :
    { fd := fd, deadline := d } ∉ (w.cancel fd).entries := by
  intro hc
  simp [TimerWheel.cancel] at hc

/-- **Frozen target obligation (Wave 2a):** cancelling `fd` leaves every *other* fd's entry untouched. -/
theorem TimerWheel.cancel_frame (w : TimerWheel) (fd g : Nat) (dg : UInt64)
    (hg : g ≠ fd) (h : { fd := g, deadline := dg } ∈ w.entries) :
    { fd := g, deadline := dg } ∈ (w.cancel fd).entries := by
  simp [TimerWheel.cancel, h, hg]

/-- **Frozen target obligation (Wave 2a) — two-conjunct `↔` partition law:**
    `fired` contains an entry iff it was in `w.entries` and `e.deadline ≤ nowNs`;
    `rem` contains an entry iff it was in `w.entries` and `nowNs < e.deadline`. -/
theorem TimerWheel.popExpired_partition (w : TimerWheel) (nowNs : UInt64) (e : TimerEntry) :
    (e ∈ (w.popExpired nowNs).2 ↔ e ∈ w.entries ∧ e.deadline ≤ nowNs) ∧
    (e ∈ (w.popExpired nowNs).1.entries ↔ e ∈ w.entries ∧ nowNs < e.deadline) := by
  simp [TimerWheel.popExpired]

/-- Explicit Wave 2a timer-pop specification predicate. -/
def TimerPopSpec (pop : TimerWheel → UInt64 → TimerWheel × Array TimerEntry) : Prop :=
  ∀ (w : TimerWheel) (nowNs : UInt64) (e : TimerEntry),
    (e ∈ (pop w nowNs).2 ↔ e ∈ w.entries ∧ e.deadline ≤ nowNs) ∧
    (e ∈ (pop w nowNs).1.entries ↔ e ∈ w.entries ∧ nowNs < e.deadline)

/-- Concrete mutant: drops all fired timers instead of returning them. `_nowNs` is bound and
    discarded so that the mutation — ignoring the clock entirely — is explicit in the term,
    while the returned pair stays definitionally `(w, #[])`. -/
def dropExpiredMutant (w : TimerWheel) (_nowNs : UInt64) : TimerWheel × Array TimerEntry :=
  let _ := _nowNs
  (w, #[])

theorem dropExpiredMutant_refuted : ¬ TimerPopSpec dropExpiredMutant := by
  intro hspec
  let e0 : TimerEntry := { fd := 7, deadline := 5 }
  let w : TimerWheel := {
    levels := 1, slots := 4, maxSlots := 4, entries := #[e0],
    hpos_levels := by decide, hpos_slots := by decide, hmax := by decide
  }
  have hpart := (hspec w 5 e0).1
  have hmem : e0 ∈ (dropExpiredMutant w 5).2 :=
    hpart.mpr ⟨by simp [w, e0], by decide⟩
  simp [dropExpiredMutant] at hmem

/-- Pure reactor model: fd table ceiling `maxFds`, ownership map, and current registration set. -/
structure ReactorModel where
  maxFds     : Nat
  ownerOf    : Nat → Option Nat
  registered : Array Nat

def ReactorModel.owns (m : ReactorModel) (loopId : Nat) (fd : Nat) : Prop :=
  m.ownerOf fd = some loopId

/-- Register `fd` into the loop's registration set when `fd < m.maxFds`. -/
def ReactorModel.register (m : ReactorModel) (fd : Nat) : ReactorModel :=
  if fd < m.maxFds then
    { m with registered := m.registered.push fd }
  else
    m

/-- An event is deliverable only if `fd < m.maxFds`, the loop owns `fd`, and `fd` is registered. -/
def eventDeliverable (m : ReactorModel) (loopId : Nat) (fd : Nat) : Bool :=
  decide (fd < m.maxFds) && (m.ownerOf fd == some loopId) && m.registered.contains fd

/-- One reactor step: it observes `before`, produces `after`, and emits the events it delivered. -/
structure ReactorStep where
  before : ReactorModel
  after  : ReactorModel
  events : Array Nat

/-- Delivered events are exactly the observed events that were deliverable **before** the step. -/
def ReactorStep.delivers (s : ReactorStep) (loopId : Nat) : Array Nat :=
  s.events.filter (fun fd => eventDeliverable s.before loopId fd)

/-- **Frozen target obligation (Wave 2a):** `fd` is delivered iff it was observed **and**
    deliverable (`fd < maxFds`, owned, registered) *before* the step. -/
theorem ReactorStep.delivers_iff (s : ReactorStep) (loopId fd : Nat) :
    fd ∈ s.delivers loopId
      ↔ fd ∈ s.events ∧ eventDeliverable s.before loopId fd = true := by
  simp [ReactorStep.delivers]

/-- **Frozen target obligation (Wave 2a):** everything `delivers` emits is deliverable before the step. -/
theorem ReactorStep.deliver_sound (s : ReactorStep) (loopId fd : Nat)
    (h : fd ∈ s.delivers loopId) : eventDeliverable s.before loopId fd = true := by
  have h' := (ReactorStep.delivers_iff s loopId fd).mp h
  exact h'.2

/-- **Frozen target obligation (Wave 2a):** a delivered event's fd was owned by the loop. -/
theorem eventDeliverable_requires_owned (m : ReactorModel) (loopId fd : Nat)
    (h : eventDeliverable m loopId fd = true) : m.owns loopId fd := by
  unfold eventDeliverable at h
  unfold ReactorModel.owns
  simp at h
  simpa using h.1.2

set_option linter.unusedVariables false in
/-- **Frozen target obligation (Wave 2a):** registering an in-bounds owned `fd` adds it to `registered`.
    The frozen binder name `h` is mandated by ROADMAP_V2 §4.2; registration is unconditional on
    ownership, so only `hfd` is needed. -/
theorem register_sound (m : ReactorModel) (loopId fd : Nat)
    (hfd : fd < m.maxFds) (h : m.owns loopId fd) :
    fd ∈ (m.register fd).registered := by
  simp [ReactorModel.register, hfd]

/-- Explicit Wave 2a reactor-delivery specification predicate. -/
def ReactorDeliverSpec (deliver : ReactorStep → Nat → Array Nat) : Prop :=
  ∀ (s : ReactorStep) (loopId fd : Nat),
    fd ∈ deliver s loopId ↔ fd ∈ s.events ∧ eventDeliverable s.before loopId fd = true

/-- Concrete mutant: omits the `registered` check and leaks owned-but-unregistered fds. -/
def readyLeakMutant (s : ReactorStep) (loopId : Nat) : Array Nat :=
  s.events.filter (fun fd => s.before.ownerOf fd == some loopId)

theorem readyLeakMutant_refuted : ¬ ReactorDeliverSpec readyLeakMutant := by
  intro hspec
  let m : ReactorModel := { maxFds := 8, ownerOf := fun _ => some 0, registered := #[] }
  let step : ReactorStep := { before := m, after := m, events := #[3] }
  have hiff := hspec step 0 3
  have hin : 3 ∈ readyLeakMutant step 0 := by
    simp [readyLeakMutant, step, m]
  have hdel := (hiff.mp hin).2
  simp [step, m, eventDeliverable] at hdel

end LeanSys.Reactor
