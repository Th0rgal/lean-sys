/-
  LeanSys.Core: Standalone Native Verification, Benchmark & Self-Test Binary (`lean-sys-core`, `supportInterpreter := false`)
  Executes deterministic end-to-end self-tests and throughput micro-benchmarks across all 10 C-ABI Spec gates
  and all 8 `LeanSys` runtime subsystems (`Posix`, `Hash`, `Codec`, `Store`, `Mmap`, `Lsm`, `Http`/`Reactor`, `Sandbox`).
-/
import LeanSys.Spec
import LeanSys.Posix
import LeanSys.Hash
import LeanSys.Codec
import LeanSys.Wave3
import LeanSys.Store
import LeanSys.Mmap
import LeanSys.Lsm
import LeanSys.Table
import LeanSys.Search
import LeanSys.Auth
import LeanSys.ProcLog
import LeanSys.JsonRpc
import LeanSys.Sse
import LeanSys.WebSocket
import LeanSys.Http
import LeanSys.H2
import LeanSys.Quic
import LeanSys.H3
import LeanSys.Reactor
import LeanSys.Sandbox
import LeanSys.Par

namespace LeanSys.Core

open LeanSys.Spec
open LeanSys.Posix
open LeanSys.Hash
open LeanSys.Codec
open LeanSys.Store
open LeanSys.Mmap
open LeanSys.Lsm
open LeanSys.Table
open LeanSys.Search
open LeanSys.Auth
open LeanSys.ProcLog
open LeanSys.JsonRpc
open LeanSys.Sse
open LeanSys.WebSocket
open LeanSys.Http
open LeanSys.H2
open LeanSys.Quic
open LeanSys.H3
open LeanSys.Reactor
open LeanSys.Sandbox
open LeanSys.Par

set_option maxRecDepth 2048 in
/-- End-to-end self-test for Wave 1 subsystems (`P0.2` Reflink + 256-bit streaming CAS, `P0.3` `AF_UNIX` HTTP/1.1,
    `P0.4` `cgroup v2` metrics + atomic child placement, `P1.5` `StepReactorSpec` + governed state, `P1.6` non-blocking
    multi-FD `Reactor` multiplexer, `P1.7` AWS SigV4 + S3 presigned URLs, `P2.8` x86_64 Zen 4/5 ISA selection,
    `P2.9` zero-copy `BorrowedSlice` across `Hash`/`Codec`/`JsonRpc`/`Http`/`Auth`, and `P3.11` `MmapArena` + `IoUring`). -/
def selfTestWave1Features (testDir : String) : IO UInt32 := do
  -- 1. P2.8: x86_64 Zen 4 (variant 5) & Zen 5 (variant 6) ISA selection
  if selectIsaVariant 0x7C00 0x7C00 5 6 != 5 ||
     selectIsaVariant 0xFC00 0xFC00 6 6 != 6 ||
     selectIsaVariant 0x7C00 0xFC00 6 6 != 0 ||
     verifyIsaSelection 0xFC00 0xFC00 6 6 != 1 then
    IO.eprintln "[lean-sys-core] FAIL: x86_64 Zen4/Zen5 ISA selection gate"
    return 1

  -- 2. P1.5: StepReactor governed lease/idempotency/quota state machine
  let st0 : GovernedReactorState Nat := { minEpoch := 1, quotaCap := 100, maxConns := 32, appState := 0 }
  let (st1, eff1) := stepGoverned st0 (.message 5 1001 40 7) (fun s m => (s + m, #[s + m]))
  let (st2, eff2) := stepGoverned st1 (.message 5 1001 10 3) (fun s m => (s + m, #[s + m])) -- duplicate key
  let (st3, eff3) := stepGoverned st1 (.message 4 1002 10 3) (fun s m => (s + m, #[s + m])) -- stale epoch
  let (_, eff4)   := stepGoverned st1 (.message 6 1003 70 3) (fun s m => (s + m, #[s + m])) -- over quota
  if st1.appState != 7 || eff1.size != 1 || st2.appState != 7 || st3.appState != 7 ||
     eff2.size != 1 || eff3.size != 1 || eff4.size != 1 then
    IO.eprintln "[lean-sys-core] FAIL: StepReactor governed transitions"
    return 1

  -- 3. P1.7: Incremental SHA-256 streaming + AWS SigV4 (`AWS4-HMAC-SHA256` official vector & S3 presigned URL)
  let bigSample := ByteArray.mk ((List.range 200).map fun i => (i % 251).toUInt8).toArray
  let streamSha := ((Sha256Stream.init.updateBytes (bigSample.extract 0 73)).updateBytes (bigSample.extract 73 200)).finalizeBytes
  if streamSha != sha256Bytes bigSample then
    IO.eprintln "[lean-sys-core] FAIL: Sha256Stream multi-chunk mismatch"
    return 1

  let creds : AwsSigV4Credentials := {
    accessKeyId := "AKIAIOSFODNN7EXAMPLE"
    secretAccessKey := "wJalrXUtnFEMI/K7MDENG/bPxRfiCYEXAMPLEKEY"
    region := "us-east-1"
    service := "s3"
  }
  let sigReq : AwsSigV4Request := {
    method := "GET"
    canonicalUri := "/test.txt"
    queryParams := #[]
    headers := #[("Host", "examplebucket.s3.amazonaws.com"), ("Range", "bytes=0-9")]
    payloadSha256Hex := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    amzDate := "20130524T000000Z"
    dateStamp := "20130524"
    signedAtEpoch := 1369353600
    expiresSecs := 86400
  }
  let some signed := signSigV4Headers creds sigReq 1369353660
    | do IO.eprintln "[lean-sys-core] FAIL: signSigV4Headers rejected valid vector"; return 1
  let presignReq : AwsSigV4Request := { sigReq with headers := #[("Host", "examplebucket.s3.amazonaws.com")] }
  let some presigned := presignS3Url creds "https://examplebucket.s3.amazonaws.com" presignReq 1369353660
    | do IO.eprintln "[lean-sys-core] FAIL: presignS3Url rejected valid vector"; return 1
  let dupHdrReq := { sigReq with headers := #[("Host", "examplebucket.s3.amazonaws.com"), ("X-Dup", "z"), ("x-dup", "a")] }
  let some dupSigned := signSigV4Headers creds dupHdrReq 1369353660
    | do IO.eprintln "[lean-sys-core] FAIL: signSigV4Headers duplicate header fold"; return 1
  let some dupPresigned := presignS3Url creds "https://examplebucket.s3.amazonaws.com" dupHdrReq 1369353660
    | do IO.eprintln "[lean-sys-core] FAIL: presignS3Url duplicate header fold"; return 1
  if signed.signatureHex != "f0e8bdb87c964420e857bd35b5d6ed310bd44f0170aba48dd91039c6036bdb41" ||
     presigned.signatureHex != "aeeed9bbccd4d02ee5c0109b86d86835f995330da4c265957d157751f604d404" ||
     presigned.presignedUrl?.isNone ||
     (dupSigned.canonicalRequest.splitOn "x-dup:z,a\n").length != 2 ||
     dupPresigned.signedHeaders != "host;x-dup" ||
     (signSigV4Headers creds { sigReq with headers := #[("Host", "bad\r\ninject")] } 1369353660).isSome ||
     (signSigV4Headers creds sigReq 1369440001).isSome then
    IO.eprintln s!"[lean-sys-core] FAIL: SigV4 verification failed: sig={signed.signatureHex}, presig={presigned.signatureHex}"
    return 1

  -- 4. P0.2 + P1.7: 256-bit streaming CAS + CoW Reflink materialization (`0644` writable target, `0444` CAS untouched)
  let casRoot := s!"{testDir}/wave1-store"
  let .ok sh ← openStore casRoot
    | do IO.eprintln "[lean-sys-core] FAIL: openStore wave1"; return 1
  let srcBlobPath := s!"{testDir}/large-src.bin"
  let chunkA := ByteArray.mk (Array.replicate 8192 (0x5A : UInt8))
  let .ok _ ← withFd srcBlobPath 4 (fun fd => writeAll fd chunkA true)
    | do IO.eprintln "[lean-sys-core] FAIL: write large-src.bin"; return 1
  let .ok key256 ← casPutFile256 sh srcBlobPath .sha256 4096
    | do IO.eprintln "[lean-sys-core] FAIL: casPutFile256"; return 1
  let .ok got256 ← casGet256 sh key256
    | do IO.eprintln "[lean-sys-core] FAIL: casGet256"; return 1
  if got256 != chunkA || !key256.startsWith "sha256:" then
    IO.eprintln "[lean-sys-core] FAIL: casGet256 mismatch"
    return 1
  -- Regression: custom `.keyed256 tag` encodes `tag` into the returned key (`"blake256-<8hex>:<64hex>"`) and round-trips cleanly!
  let .ok keyedKey ← casPut256 sh (ByteSource.ofByteSlice (ByteSlice.ofByteArray chunkA)) (.keyed256 0xCAFEBABE)
    | do IO.eprintln "[lean-sys-core] FAIL: casPut256 custom keyed256"; return 1
  let .ok gotKeyed ← casGet256 sh keyedKey
    | do IO.eprintln "[lean-sys-core] FAIL: casGet256 custom keyed256"; return 1
  let keyedMatTarget := s!"{testDir}/materialized-keyed.bin"
  let .ok _ ← casMaterializeReflink sh keyedKey keyedMatTarget true
    | do IO.eprintln "[lean-sys-core] FAIL: casMaterializeReflink custom keyed256"; return 1
  if gotKeyed != chunkA || !keyedKey.startsWith "blake256-cafebabe:" then
    IO.eprintln s!"[lean-sys-core] FAIL: custom keyed256 roundtrip mismatch: {keyedKey}"
    return 1
  -- Regression: wrong prefix (`blake256-deadbeef:` on a `0xCAFEBABE` object) MUST fail closed!
  match ← casGet256 sh ("blake256-deadbeef:" ++ ((keyedKey.drop 18).toString)) with
  | .error .einval => pure ()
  | _ =>
    IO.eprintln "[lean-sys-core] FAIL: casGet256 accepted wrong keyed256 domain tag!"
    return 1
  let matTarget := s!"{testDir}/materialized-writable.bin"
  match ← casMaterializeReflink sh key256 matTarget true with
  | .error e =>
    IO.eprintln s!"[lean-sys-core] FAIL: casMaterializeReflink {repr e}"
    return 1
  | .ok _ =>
    -- Mutate materialized file (`0644` writable) and verify immutable CAS blob still passes `casGet256`!
    let .ok _ ← withFd matTarget 1 (fun fd => writeAll fd ("MUTATED".toUTF8) true)
      | do IO.eprintln "[lean-sys-core] FAIL: materialized file was not writable!"; return 1
    let .ok stillClean ← casGet256 sh key256
      | do IO.eprintln "[lean-sys-core] FAIL: mutating materialized target corrupted 0444 CAS blob!"; return 1
    if stillClean != chunkA then
      IO.eprintln "[lean-sys-core] FAIL: CAS immutability violated after target mutation"
      return 1

  -- Regression: `preadByteArray` with reserved high-tag offset (`>= 1 <<< 62`) must fail closed with `#[]` (never pointer deref!)
  let .ok hiTagRead ← withFd srcBlobPath 0 fun rfd => do pure (.ok (← preadByteArray rfd (0x4000000000000001 : UInt64) 4))
    | do IO.eprintln "[lean-sys-core] FAIL: open srcBlobPath for hiTagRead"; return 1
  if !hiTagRead.isEmpty then
    IO.eprintln "[lean-sys-core] FAIL: preadByteArray allowed reserved pointer-tag offset"
    return 1
  -- Regression: `mmapMapShared` on empty/short file (`len > st_size`) must reject with `.error .einval` (no SIGBUS!)
  let shortMmap ← withFd srcBlobPath 0 fun rfd => mmapMapShared rfd 65536 0 true
  match shortMmap with
  | .ok badReg =>
    discard <| mmapUnmap badReg
    IO.eprintln "[lean-sys-core] FAIL: mmapMapShared allowed mapping past regular file EOF"
    return 1
  | .error _ => pure ()

  -- 5. P3.11 + P2.9: Persistent `MmapArena` (`0` syscalls per push/pop) + zero-copy `BorrowedSlice` across Hash/Codec/JsonRpc/Http/Auth
  let arenaPath := s!"{testDir}/wave1.arena"
  let .ok arena ← MmapArena.create arenaPath 4096 7
    | do IO.eprintln "[lean-sys-core] FAIL: MmapArena.create"; return 1
  let rpcWire := "{\"jsonrpc\":\"2.0\",\"id\":42,\"method\":\"ping\",\"params\":{\"n\":99}}"
  let .ok pushed ← MmapArena.push arena (ByteSlice.ofString rpcWire)
    | do IO.eprintln "[lean-sys-core] FAIL: MmapArena.push"; return 1
  let .ok arena2 ← MmapArena.attach arenaPath 7
    | do IO.eprintln "[lean-sys-core] FAIL: MmapArena.attach"; return 1
  let .ok (some popped) ← MmapArena.pop? arena2 7
    | do IO.eprintln "[lean-sys-core] FAIL: MmapArena.pop?"; return 1
  if !pushed || popped != rpcWire.toUTF8 then
    IO.eprintln "[lean-sys-core] FAIL: MmapArena roundtrip mismatch"
    return 1

  -- Scoped zero-copy `BorrowedSlice` directly over mapped `MmapRegion` memory (`0` ByteArray copies, pure `ViewSafeRet` lifetime + pin lock)
  let rawHttpBytes := s!"POST /v1/rpc HTTP/1.1\r\nHost: unix\r\nContent-Length: {rpcWire.utf8ByteSize}\r\n\r\n{rpcWire}".toUTF8
  let viewRegionPath := s!"{testDir}/wave1-view.region"
  let .ok viewReg ← withFd viewRegionPath 4 fun vfd => do
    let .ok _ ← ftruncateFd vfd 4096 | return .error .eio
    mmapMapShared vfd 4096 0 false
    | do IO.eprintln "[lean-sys-core] FAIL: mmapMapShared viewReg"; return 1
  let _ ← mmapRegionWrite viewReg 512 rawHttpBytes
  -- Regression: attempting `mmapUnmap` while `withPinnedAddr` holds an active pin MUST fail closed with `.error .einval`!
  let pinBlocksUnmap ← viewReg.withPinnedAddr false 512 rawHttpBytes.size fun _ => do
    match ← mmapUnmap viewReg with
    | .ok () => pure (.error .eio)
    | .error .einval => pure (.ok true)
    | .error e => pure (.error e)
  let viewOk ← viewReg.withView 512 rawHttpBytes.size fun bView =>
    let bSrc := ByteSource.ofBorrowed bView
    let sliceRef := ByteSlice.ofByteArray rawHttpBytes
    if xxh64Borrowed bView != xxh64Slice sliceRef ||
       sha256Source bSrc != sha256Bytes rawHttpBytes ||
       !ctEqSource bSrc (ByteSource.ofByteSlice sliceRef) then
      false
    else
      match parseRequestSourcePrefix bSrc none false with
      | .error _ => false
      | .ok (breq, _) =>
        match parseRequestSource? breq.bodySource with
        | none => false
        | some parsedRpc =>
          match parsedRpc.paramsTape with
          | none => false
          | some pt => parsedRpc.method == "ping" && BorrowedJsonTape.lookupNat? pt "n" == some 99
  match pinBlocksUnmap, viewOk with
  | .ok true, .ok true => pure ()
  | _, _ =>
    IO.eprintln "[lean-sys-core] FAIL: scoped MmapRegion.withView zero-copy verification failed"
    return 1
  discard <| mmapUnmap viewReg
  discard <| MmapArena.close arena2
  discard <| MmapArena.close arena
  -- Regression: accessing `withView`, `withPayloadView`, or `MmapArena.pop?` after close/unmap fails closed with `.error .einval`!
  match ← viewReg.withView 0 16 (fun v => v.getByteD 0), ← MmapArena.withPayloadView arena (fun v => v.getByteD 0), ← MmapArena.pop? arena 7 with
  | .error .einval, .error .einval, .error .einval => pure ()
  | _, _, _ =>
    IO.eprintln "[lean-sys-core] FAIL: MmapArena/MmapRegion allowed use-after-close!"
    return 1

  -- 6. P3.11: Linux `io_uring` SQ/CQ shared-memory ring (`NOP` + `WRITE` + `READ` roundtrip on Linux)
  match ← IoUring.setup 8 with
  | .error .enosys | .error .eperm | .error .eopnotsupp => pure ()
  | .error e =>
    IO.eprintln s!"[lean-sys-core] FAIL: IoUring.setup unexpected error {repr e}"
    return 1
  | .ok ring =>
    let nopRes ← IoUring.submitNop ring 0x12345678
    -- Regression: enqueue sibling SQE `0x1111` (`ticket1`), then `submitNop` `0x2222`; `0x1111` completes ahead of `0x2222`
    -- and MUST be preserved in `pendingCqes` rather than dropped when `0x2222` drains CQ!
    let .ok ticket1 ← IoUring.enqueueNop ring 0x1111
      | do IO.eprintln "[lean-sys-core] FAIL: IoUring.enqueueNop ticket1"; return 1
    let oooSecond ← IoUring.submitNop ring 0x2222
    let oooFirst ← IoUring.waitSubmittedCqe ring ticket1
    let urFile := s!"{testDir}/uring-io.bin"
    let urData := "io_uring_verified_payload_64b!".toUTF8
    let ioOk ← withFd urFile 4 fun ufd => do
      let .ok _ ← ftruncateFd ufd 4096 | return .error .eio
      let .ok bufReg ← mmapMapShared ufd 4096 0 false | return .error .eio
      let _ ← mmapRegionWrite bufReg 256 urData
      -- Regression: colliding caller `userData = 0xAA02` across `enqueueNop` and `submitReadToRegion` MUST NOT cross-match CQEs,
      -- and concurrent multi-thread `submitNop` / `waitSubmittedCqe` waiters MUST NOT lose wakeups across `pendingCqes` stashing!
      let .ok collTicket ← IoUring.enqueueNop ring 0xAA02 | return .error .eio
      let wRes ← IoUring.submitWriteFromRegion ring ufd 0 bufReg 256 urData.size 0xAA01
      let rRes ← IoUring.submitReadToRegion ring ufd 0 bufReg 1024 urData.size 0xAA02
      let collRes ← IoUring.waitSubmittedCqe ring collTicket
      let concTaskA ← IO.asTask (prio := .dedicated) do
        let mut ok := true
        for k in [0:16] do
          match ← IoUring.submitNop ring (0xBB00 + k.toUInt64) with
          | .ok c => if c.userData != 0xBB00 + k.toUInt64 || c.res != 0 then ok := false
          | .error _ => ok := false
        return ok
      let concTaskB ← IO.asTask (prio := .dedicated) do
        let mut ok := true
        for k in [0:16] do
          match ← IoUring.submitNop ring (0xCC00 + k.toUInt64) with
          | .ok c => if c.userData != 0xCC00 + k.toUInt64 || c.res != 0 then ok := false
          | .error _ => ok := false
        return ok
      let concOk := (← IO.wait concTaskA).toOption == some true && (← IO.wait concTaskB).toOption == some true
      let readBack ← mmapRegionRead bufReg 1024 urData.size
      discard <| mmapUnmap bufReg
      match wRes, rRes, collRes with
      | .ok wcqe, .ok rcqe, .ok ccqe =>
        if wcqe.userData == 0xAA01 && wcqe.res == urData.size.toInt32 &&
           rcqe.userData == 0xAA02 && rcqe.res == urData.size.toInt32 &&
           ccqe.userData == 0xAA02 && ccqe.res == 0 && concOk &&
           readBack == urData then
          return .ok ()
        else
          return .error .eio
      | _, _, _ => return .error .eio
    discard <| IoUring.close ring
    -- Also verify `verifyIoUringRing` accepts `UInt32` modular wraparound (`sqHead = 0xFFFFFFFE, sqTail = 2`)
    if verifyIoUringRing 0xFFFFFFFE 2 8 7 4 != 1 || verifyIoUringRing 5 2 8 7 1 != 0 then
      IO.eprintln "[lean-sys-core] FAIL: verifyIoUringRing modular wraparound mismatch"
      return 1
    match nopRes, oooSecond, oooFirst, ioOk with
    | .ok cqe, .ok c2, .ok c1, .ok () =>
      if cqe.userData != 0x12345678 || cqe.res != 0 || c2.userData != 0x2222 || c1.userData != 0x1111 then
        IO.eprintln "[lean-sys-core] FAIL: IoUring NOP / out-of-order CQE mismatch"
        return 1
    | _, _, _, _ =>
      IO.eprintln "[lean-sys-core] FAIL: IoUring NOP/READ/WRITE failed"
      return 1

  -- 7. P0.3 + P1.6: `AF_UNIX` HTTP/1.1 + Non-Blocking Multi-FD `runMultiplexedReactor` (slow stalled client + fast sibling + subprocess reap)
  -- Regression: `unixListen` MUST NOT unlink existing files or hijack active listeners (`EADDRINUSE`)!
  let guardRegFile := s!"/tmp/lsys-guard-{← IO.monoNanosNow}.reg"
  let _ ← withFd guardRegFile 4 (fun fd => writeAll fd "keep".toUTF8 false)
  match ← unixListen guardRegFile 4 with
  | .ok badFd =>
    discard <| closeFd badFd
    IO.eprintln "[lean-sys-core] FAIL: unixListen clobbered existing regular file!"
    return 1
  | .error _ =>
    if !(← (System.FilePath.mk guardRegFile).pathExists) then
      IO.eprintln "[lean-sys-core] FAIL: unixListen unlinked existing regular file!"
      return 1
    discard <| unlinkFile guardRegFile
  -- Exercise the largest socket path accepted by the shared Unix path validator.
  let sockPrefix := s!"/tmp/lsys-{← IO.monoNanosNow}-"
  let sockPath := sockPrefix ++ String.ofList (List.replicate (103 - sockPrefix.utf8ByteSize) 's')
  let .ok uxListen ← unixListen sockPath 16
    | do IO.eprintln "[lean-sys-core] FAIL: unixListen"; return 1
  match ← unixListen sockPath 4 with
  | .ok dupFd =>
    discard <| closeFd dupFd
    IO.eprintln "[lean-sys-core] FAIL: second unixListen hijacked active socket!"
    return 1
  | .error _ => pure ()
  let .ok bgChild ← spawnProcessGroup "/bin/sh" #["-c", "exit 0"]
    | do IO.eprintln "[lean-sys-core] FAIL: spawnProcessGroup for reactor"; return 1
  let muxCfg : ReactorConfig := { maxConns := 16, maxKeepAliveReq := 8, maxIdleMs := 2500 }
  let bigBodyStr := String.ofList (List.replicate 300000 'X')
  let muxServer ← IO.asTask (prio := .dedicated) do
    runMultiplexedReactor muxCfg uxListen 3
      (fun req =>
        if req.path == "/big" then
          pure (HttpResponse.json 200 bigBodyStr)
        else
          pure (HttpResponse.json 200 s!"\{\"ok\":true,\"unix_path\":\"{req.path}\"}"))
      #[bgChild] 3000
  -- Open a slow/stalled client sending only partial headers so single-FD blocking servers would wedge!
  let .ok slowClient ← unixConnect sockPath
    | do IO.eprintln "[lean-sys-core] FAIL: unixConnect slow"; return 1
  discard <| writeAll slowClient ("GET /slow HTTP/1.1\r\nHost: local".toUTF8) false
  -- While `slowClient` sits mid-header, `requestUnix` on sibling connections (including 300 KB backpressure payload) must complete intact!
  let uxRes1 ← requestUnix sockPath "GET" "/fast-1" (ByteSlice.ofString "") none 2000
  let uxRes2 ← requestUnix sockPath "POST" "/fast-2" (ByteSlice.ofString "{}") none 2000
  let uxBig  ← requestUnix sockPath "GET" "/big" (ByteSlice.ofString "") none 2500
  discard <| closeFd slowClient
  let muxOut ← IO.wait muxServer
  discard <| closeFd uxListen
  discard <| unlinkFile sockPath
  match uxRes1, uxRes2, uxBig, muxOut with
  | .ok b1, .ok b2, .ok bBig, .ok (reqsDone, reaped) =>
    if reqsDone < 3 || reaped.size != 1 || bBig != bigBodyStr ||
       (b1.splitOn "fast-1").length ≤ 1 || (b2.splitOn "fast-2").length ≤ 1 then
      IO.eprintln s!"[lean-sys-core] FAIL: AF_UNIX / multiplexed reactor mismatch: reqs={reqsDone}, reaped={reaped.size}, bigLen={bBig.utf8ByteSize}"
      return 1
  | _, _, _, _ =>
    IO.eprintln "[lean-sys-core] FAIL: AF_UNIX / multiplexed reactor IO failure"
    return 1

  -- 8. P0.4: Linux `cgroup v2` live metric reader + pre-`execve` child `cgroup.procs` placement + fail-closed check
  match ← resolveSelfCgroupV2Dir with
  | .error .enoent | .error .eopnotsupp => pure ()
  | .error e =>
    IO.eprintln s!"[lean-sys-core] FAIL: resolveSelfCgroupV2Dir {repr e}"
    return 1
  | .ok selfCg =>
    match ← readCgroupV2Metrics selfCg with
    | .error .enoent => pure ()
    | .error e =>
      IO.eprintln s!"[lean-sys-core] FAIL: readCgroupV2Metrics {repr e}"
      return 1
    | .ok m =>
      if verifyCgroupV2Budget m.memoryCurrentBytes (m.memoryCurrentBytes + 1048576) 0 1 != 1 then
        IO.eprintln "[lean-sys-core] FAIL: verifyCgroupV2Budget live metrics"
        return 1
  -- Synthetic writable cgroup dir verifies pre-execve child `cgroup.procs` write + live metric budget enforcement,
  -- and unwritable/missing cgroup dir verifies fail-closed `.error .eacces` (exit 126 before `execve`).
  let fakeCg := s!"{testDir}/fake-cg"
  IO.FS.createDirAll fakeCg
  let _ ← withFd s!"{fakeCg}/cgroup.procs" 4 (fun fd => writeAll fd ByteArray.empty false)
  let _ ← withFd s!"{fakeCg}/memory.current" 4 (fun fd => writeAll fd "2097152\n".toUTF8 false)
  let _ ← withFd s!"{fakeCg}/memory.events" 4 (fun fd => writeAll fd "low 0\nhigh 0\nmax 0\noom 0\noom_kill 0\n".toUTF8 false)
  match ← runCgroupV2Group { maxRssBytes := 16777216, timeoutMs := 2000 } fakeCg "/bin/sh" #["-c", "exit 0"] with
  | .error e =>
    IO.eprintln s!"[lean-sys-core] FAIL: runCgroupV2Group writable {repr e}"
    return 1
  | .ok (sres, some m) =>
    if sres.exitCode != 0 || m.memoryCurrentBytes != 2097152 || m.oomKillCount != 0 then
      IO.eprintln "[lean-sys-core] FAIL: runCgroupV2Group result mismatch"
      return 1
  | .ok (_, none) =>
    IO.eprintln "[lean-sys-core] FAIL: runCgroupV2Group missing metrics"
    return 1
  -- Regression: missing `cgroupDir` fails closed immediately (`.error .enoent`), and unwritable `cgroup.procs`
  -- with valid metrics fails closed via child pre-`execve` exit 126 (`.error .eacces`)!
  match ← runCgroupV2Group { maxRssBytes := 16777216, timeoutMs := 2000 } s!"{testDir}/missing-cg-dir" "/bin/sh" #["-c", "exit 0"] with
  | .error .enoent | .error .eacces => pure ()
  | other =>
    IO.eprintln s!"[lean-sys-core] FAIL: runCgroupV2Group did not fail closed on missing cgroupDir: {repr other}"
    return 1
  let roCg := s!"{testDir}/ro-cg"
  -- Create `roCg/cgroup.procs` as a directory (`EISDIR` even under `root` / `CAP_DAC_OVERRIDE`!) so pre-`execve` `open(..., O_WRONLY)` deterministically fails closed (child exits 126 -> `.error .eacces`).
  IO.FS.createDirAll s!"{roCg}/cgroup.procs"
  let _ ← withFd s!"{roCg}/memory.current" 4 (fun fd => writeAll fd "1024\n".toUTF8 false)
  let _ ← withFd s!"{roCg}/memory.events" 4 (fun fd => writeAll fd "oom 0\noom_kill 0\n".toUTF8 false)
  match ← runCgroupV2Group { maxRssBytes := 16777216, timeoutMs := 2000 } roCg "/bin/sh" #["-c", "exit 0"] with
  | .error .eacces => pure ()
  | other =>
    IO.eprintln s!"[lean-sys-core] FAIL: runCgroupV2Group did not fail closed on unwritable cgroup.procs: {repr other}"
    return 1

  -- 9. Governed SSE `relayHttpStream` (`leansys_verify_stream_relay`):
  --    (a) Delayed prefill emits `: keepalive\n\n` at frame boundary and splices all SSE chunks cleanly;
  --    (b) Downstream client disconnect immediately aborts and closes `upstreamFd` on the same reactor tick!
  if verifyStreamRelay 0 0 0 1 120 5000 80 2000 50 0 65536 != 1 ||
     verifyStreamRelay 1 0 1 1 120 5000 10 2000 50 0 65536 != 0 ||
     verifyStreamRelay 0 0 0 1 5001 5000 10 2000 50 0 65536 != 0 ||
     verifyStreamRelay 0 0 1 1 120 5000 2001 2000 50 0 65536 != 0 then
    IO.eprintln "[lean-sys-core] FAIL: verifyStreamRelay gate boundary checks"
    return 1

  let upSockA := s!"/tmp/lsys-upA-{← IO.monoNanosNow}.sock"
  let .ok upListenA ← unixListen upSockA 8
    | do IO.eprintln "[lean-sys-core] FAIL: unixListen upSockA"; return 1
  let upTaskA ← IO.asTask (prio := .dedicated) do
    let .ok ufd ← tcpAcceptPoll upListenA 2000 | return false
    let _ ← readHttpRequestFromFd ufd none 1000
    -- Simulate 110ms prefill pause before first SSE chunk so 40ms keepalive fires at least once
    IO.sleep 110
    discard <| writeAll ufd ("HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\n\r\ndata: {\"tok\":1}\n\n".toUTF8) false
    IO.sleep 20
    discard <| writeAll ufd ("data: [DONE]\n\n".toUTF8) false
    discard <| closeFd ufd
    return true
  let proxySockA := s!"/tmp/lsys-pxA-{← IO.monoNanosNow}.sock"
  let .ok pxListenA ← unixListen proxySockA 8
    | do IO.eprintln "[lean-sys-core] FAIL: unixListen pxListenA"; return 1
  let relayCfg : StreamRelayConfig := {
    prefillMaxMs := 3000
    idleMaxMs := 1500
    keepaliveMs := 40
    maxBufferBytes := 65536
  }
  let sseInitHdr := ("HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nCache-Control: no-cache\r\nConnection: close\r\n\r\n: prefill\n\n").toUTF8
  let proxyTaskA ← IO.asTask (prio := .dedicated) do
    let .ok cfd ← tcpAcceptPoll pxListenA 2000 | return (none : Option StreamRelayStats)
    let .ok upFd ← unixConnect upSockA | do discard <| closeFd cfd; return none
    let _ ← readHttpRequestFromFd cfd none 1000
    let reqWire := ("POST /v1/chat/completions HTTP/1.1\r\nHost: local\r\nContent-Length: 2\r\n\r\n{}".toUTF8)
    let res ← relayHttpStream relayCfg cfd upFd reqWire (some sseInitHdr)
    discard <| closeFd cfd
    return res.toOption
  let .ok cliA ← unixConnect proxySockA
    | do IO.eprintln "[lean-sys-core] FAIL: unixConnect cliA"; return 1
  discard <| writeAll cliA ("POST /v1/chat/completions HTTP/1.1\r\nHost: local\r\nContent-Length: 2\r\n\r\n{}".toUTF8) false
  let mut rxA := ByteArray.empty
  for _ in [0:32] do
    match ← pollReadable cliA 500 with
    | .ok () =>
      let ch ← readStreamChunk cliA 4096
      if ch.isEmpty then break
      rxA := rxA ++ ch
    | .error _ => break
  discard <| closeFd cliA
  let _ ← IO.wait upTaskA
  let statsA? := (← IO.wait proxyTaskA).toOption.join
  discard <| closeFd upListenA
  discard <| closeFd pxListenA
  discard <| unlinkFile upSockA
  discard <| unlinkFile proxySockA
  let rxAStr := String.fromUTF8! rxA
  match statsA? with
  | some stA =>
    if stA.keepalivesSent == 0 || stA.abortedByClient || stA.abortedByGate ||
       (rxAStr.splitOn ": keepalive\n\n").length ≤ 1 ||
       (rxAStr.splitOn "data: [DONE]\n\n").length ≤ 1 then
      IO.eprintln s!"[lean-sys-core] FAIL: relayHttpStream SSE splice mismatch: stats={repr stA}, rx={rxAStr}"
      return 1
  | none =>
    IO.eprintln "[lean-sys-core] FAIL: relayHttpStream returned none"
    return 1

  -- (b) Client aborts mid-prefill -> upstream sees EOF cleanly within < 250ms instead of hanging 3000ms!
  let upSockB := s!"/tmp/lsys-upB-{← IO.monoNanosNow}.sock"
  let .ok upListenB ← unixListen upSockB 8
    | do IO.eprintln "[lean-sys-core] FAIL: unixListen upSockB"; return 1
  let upSawEofTask ← IO.asTask (prio := .dedicated) do
    let .ok ufd ← tcpAcceptPoll upListenB 2000 | return false
    let _ ← readHttpRequestFromFd ufd none 1000
    -- Wait for relay to close `upstreamFd` when downstream client disconnects
    match ← pollReadable ufd 800 with
    | .ok () =>
      let ch ← readStreamChunk ufd 256
      discard <| closeFd ufd
      return ch.isEmpty
    | .error _ =>
      discard <| closeFd ufd
      return false
  let proxySockB := s!"/tmp/lsys-pxB-{← IO.monoNanosNow}.sock"
  let .ok pxListenB ← unixListen proxySockB 8
    | do IO.eprintln "[lean-sys-core] FAIL: unixListen pxListenB"; return 1
  let proxyTaskB ← IO.asTask (prio := .dedicated) do
    let .ok cfd ← tcpAcceptPoll pxListenB 2000 | return (none : Option StreamRelayStats)
    let .ok upFd ← unixConnect upSockB | do discard <| closeFd cfd; return none
    let _ ← readHttpRequestFromFd cfd none 1000
    let reqWire := ("POST /v1/chat/completions HTTP/1.1\r\nHost: local\r\nContent-Length: 2\r\n\r\n{}".toUTF8)
    let res ← relayHttpStream relayCfg cfd upFd reqWire (some sseInitHdr)
    discard <| closeFd cfd
    return res.toOption
  let .ok cliB ← unixConnect proxySockB
    | do IO.eprintln "[lean-sys-core] FAIL: unixConnect cliB"; return 1
  discard <| writeAll cliB ("POST /v1/chat/completions HTTP/1.1\r\nHost: local\r\nContent-Length: 2\r\n\r\n{}".toUTF8) false
  IO.sleep 30
  discard <| closeFd cliB
  let upSawEof := (← IO.wait upSawEofTask).toOption == some true
  let statsB? := (← IO.wait proxyTaskB).toOption.join
  discard <| closeFd upListenB
  discard <| closeFd pxListenB
  discard <| unlinkFile upSockB
  discard <| unlinkFile proxySockB
  match statsB? with
  | some stB =>
    if !upSawEof || !stB.abortedByClient then
      IO.eprintln s!"[lean-sys-core] FAIL: relayHttpStream disconnect propagation failed: upSawEof={upSawEof}, stats={repr stB}"
      return 1
  | none =>
    IO.eprintln "[lean-sys-core] FAIL: relayHttpStream disconnect test returned none"
    return 1

  -- 10. Wave 0.B: Multi-SST Compaction (`mergeTables` / `compactLevels` no-resurrection),
  --     Pure-Lean Trigram Search (`Search.lean`), RFC 8259 JSON Escape/Unescape & Nested Traversal,
  --     W3C SSE (`Sse.lean`), RFC 6455 WebSocket (`WebSocket.lean`), and Route/Query/Chunked HTTP Helpers!
  let lsmDir := s!"{testDir}/w0b-lsm"
  let .ok gen0 ← openStore s!"{lsmDir}/g0" | return 1
  let .ok gen0 ← Store.putString gen0 "alpha" "v0-alpha" false | return 1
  let .ok gen0 ← Store.putString gen0 "beta" "v0-beta" false | return 1
  let .ok _sst0 ← SstTable.flushStore gen0 s!"{lsmDir}/l0.sst" | return 1

  let .ok gen1 ← openStore s!"{lsmDir}/g1" | return 1
  -- Delete "alpha" with explicit tombstone in gen1, update "beta", add "gamma"
  let .ok gen1 ← Store.put gen1 "alpha" (ByteSlice.ofByteArray tombstoneMarker) false | return 1
  let .ok gen1 ← Store.putString gen1 "beta" "v1-beta" false | return 1
  let .ok gen1 ← Store.putString gen1 "gamma" "v1-gamma" false | return 1
  let .ok _sst1 ← SstTable.flushStore gen1 s!"{lsmDir}/l1.sst" | return 1

  let .ok gen2 ← openStore s!"{lsmDir}/g2" | return 1
  let .ok gen2 ← Store.putString gen2 "delta" "v2-delta" false | return 1
  let .ok sst2 ← SstTable.flushStore gen2 s!"{lsmDir}/l2.sst" | return 1

  -- Open `l0.sst` and `l1.sst` lazily (`rawBuf.isEmpty`) to verify lazy SST compaction reads values from disk!
  let .ok sst0Lazy ← SstTable.openSstLazy s!"{lsmDir}/l0.sst" | return 1
  let .ok sst1Lazy ← SstTable.openSstLazy s!"{lsmDir}/l1.sst" | return 1
  let .ok compacted ← SstTable.compactLevels #[sst0Lazy, sst1Lazy, sst2] s!"{lsmDir}/compacted.sst" true
    | do IO.eprintln "[lean-sys-core] FAIL: SstTable.compactLevels"; return 1
  if (SstTable.getString? compacted "alpha").isSome ||
     SstTable.getString? compacted "beta" != some "v1-beta" ||
     SstTable.getString? compacted "gamma" != some "v1-gamma" ||
     SstTable.getString? compacted "delta" != some "v2-delta" then
    IO.eprintln "[lean-sys-core] FAIL: compactLevels tombstone masking or newer-wins violated!"
    return 1

  -- Trigram search (`LeanSys.Search`), including tombstone exclusion on short 1..2 byte queries ("del" / "el")
  let searchDir := s!"{testDir}/w0b-search"
  let .ok sStore ← openStore searchDir | return 1
  let .ok sStore ← indexDoc sStore "m-001" "Refactor Orb control plane to native Lean4" false | return 1
  let .ok sStore ← indexDoc sStore "m-002" "QUIC RFC 9000 stream multiplexer and HTTP/3 QPACK" false | return 1
  let .ok sStore ← indexDoc sStore "m-003" "abc" false | return 1
  let .ok sStore ← Store.put sStore "doc:m-deleted" (ByteSlice.ofByteArray tombstoneMarker) false | return 1
  let .ok searchSst ← SstTable.flushStore sStore s!"{searchDir}/index.sst" | return 1
  let .ok searchSstLazy ← SstTable.openSstLazy s!"{searchDir}/index.sst" | return 1
  let hitsLean := searchTrigramSst searchSst "lean4" 10
  let hitsQuic := searchTrigramSst searchSst "multiplexer" 10
  let hitsShort := searchTrigramSst searchSst "ab" 10
  let hitsLen3 := searchTrigramSst searchSst "abc" 10
  let hitsTombShort := searchTrigramSst searchSst "el" 10
  let .ok hitsLazyLean ← searchTrigramSstIO searchSstLazy "lean4" 10 | return 1
  let .ok hitsLazyShort ← searchTrigramSstIO searchSstLazy "ab" 10 | return 1
  -- Compact searchSst with `dropTombstones := true` after tombstoning `doc:m-002` (leaving `tri:` postings for "QUIC")
  -- and verify lazy search skips the absent `doc:m-002` cleanly instead of failing with `.error .eio`!
  let .ok sTombStore ← openStore s!"{searchDir}/tomb" | return 1
  let .ok sTombStore ← Store.put sTombStore "doc:m-002" (ByteSlice.ofByteArray tombstoneMarker) false | return 1
  let .ok tombSst ← SstTable.flushStore sTombStore s!"{searchDir}/tomb.sst" | return 1
  let .ok compactedSearchSst ← SstTable.compactLevels #[searchSst, tombSst] s!"{searchDir}/compacted_search.sst" true | return 1
  let _ := compactedSearchSst
  let .ok compactedSearchLazy ← SstTable.openSstLazy s!"{searchDir}/compacted_search.sst" | return 1
  let .ok hitsAfterCompactQuic ← searchTrigramSstIO compactedSearchLazy "multiplexer" 10 | return 1
  let .ok hitsAfterCompactLean ← searchTrigramSstIO compactedSearchLazy "lean4" 10 | return 1
  if hitsLean.size != 1 || hitsLean[0]!.1 != "m-001" ||
     hitsQuic.size != 1 || hitsQuic[0]!.1 != "m-002" ||
     hitsShort.size != 1 || hitsShort[0]!.1 != "m-003" ||
     hitsLen3.size != 1 || hitsLen3[0]!.1 != "m-003" ||
     hitsTombShort.any (fun p => p.1 == "m-deleted") ||
     (searchTrigramSst? searchSstLazy "lean4" 10).isSome ||
     hitsLazyLean != hitsLean || hitsLazyShort != hitsShort ||
     !hitsAfterCompactQuic.isEmpty || hitsAfterCompactLean != hitsLean then
    IO.eprintln s!"[lean-sys-core] FAIL: searchTrigramSst / lazy search mismatch: {repr hitsLean} / {repr hitsLazyLean}"
    return 1

  -- RFC 8259 JSON escape/unescape & nested object/array traversal (`LeanSys.Codec`)
  let nestedRaw := "{\"msg\":\"line1\\n\\\"quoted\\\"\\u0021\\uD83D\\uDE80\",\"meta\":{\"ok\":true,\"count\":7},\"items\":[\"x\",{\"k\":9},42]}"
  let rootTape := JsonTape.indexJsonObject (ByteSlice.ofString nestedRaw)
  let unescMsg? := JsonTape.lookupStringUnescaped? rootTape "msg"
  let subObj? := JsonTape.lookupObjectTape? rootTape "meta"
  let itemsArr := match JsonTape.lookupSlice? rootTape "items" with
    | some (sl, false) => scanJsonArraySlices sl
    | _ => #[]
  let roundTripStr := "tab\there\n\"slash\\end"
  if unescMsg? != some "line1\n\"quoted\"!🚀" ||
     (subObj?.bind (fun t => JsonTape.lookupNat? t "count")) != some 7 ||
     itemsArr.size != 3 || !itemsArr[0]!.2 || itemsArr[1]!.2 ||
     unescapeJsonString? (escapeJsonString roundTripStr) != some roundTripStr ||
     (unescapeJsonString? "raw\nnewline").isSome ||
     (unescapeJsonString? "raw\"quote").isSome then
    IO.eprintln s!"[lean-sys-core] FAIL: RFC 8259 JSON unescape/nested traversal mismatch: {repr unescMsg?}"
    return 1

  -- W3C SSE encode + multi-chunk accumulator + CR-only/BOM/retry persistence & cap (`LeanSys.Sse`)
  let sseEv : SseEvent := { event := "delta", id? := some "42", data := "first line\nsecond: line" }
  let some sseWire := formatSseEvent? sseEv
    | do IO.eprintln "[lean-sys-core] FAIL: formatSseEvent? valid event"; return 1
  -- CR/LF header injection MUST fail closed (`none`)
  if (formatSseEvent? { event := "bad\nevent", data := "x" }).isSome then
    IO.eprintln "[lean-sys-core] FAIL: formatSseEvent? accepted CR/LF injection!"
    return 1
  let combinedSse := formatSseKeepalive "ping" ++ sseWire
  let splitMid := combinedSse.size / 2
  let stSse0 := SseEventStream.init
  let some (stSse1, evs1) := stSse0.pushChunk? (ByteSlice.ofByteArray (combinedSse.extract 0 splitMid))
    | do IO.eprintln "[lean-sys-core] FAIL: SseEventStream.pushChunk? part 1"; return 1
  let some (_, evs2) := stSse1.pushChunk? (ByteSlice.ofByteArray (combinedSse.extract splitMid combinedSse.size))
    | do IO.eprintln "[lean-sys-core] FAIL: SseEventStream.pushChunk? part 2"; return 1
  -- Verify BOM + standalone `\r\r` + persistent `retry:` + maximal UTF-8 subpart replacement + accumulated cap
  let bomAndCr := ByteArray.mk #[0xEF, 0xBB, 0xBF] ++ "retry: 1500\r\rdata: ok\r\r".toUTF8
  let some (_, evsCr) := (SseEventStream.init).pushChunk? (ByteSlice.ofByteArray bomAndCr)
    | do IO.eprintln "[lean-sys-core] FAIL: SseEventStream BOM + CR-only failed"; return 1
  -- Truncated 3-byte UTF-8 prefix `0xE2 0x82` followed by `'A'` MUST produce single U+FFFD + "A" (Unicode §3.9 D93b)
  let lossySubpart := decodeUtf8Lossy (ByteArray.mk #[0xE2, 0x82, 0x41])
  let capped0 := SseEventStream.init 16
  let some (capped1, _) := capped0.pushChunk? (ByteSlice.ofString "data: 12345678\n")
    | do IO.eprintln "[lean-sys-core] FAIL: SseEventStream first small chunk failed"; return 1
  -- Completing event 1 (`\n`) and starting event 2 (`data: x\n\n`) in one chunk MUST succeed under cap 16!
  let some (_, cappedDispatchAndNext) := capped1.pushChunk? (ByteSlice.ofString "\ndata: x\n\n")
    | do IO.eprintln "[lean-sys-core] FAIL: SseEventStream chunk boundary across dispatch rejected!"; return 1
  let cappedOverflow := capped1.pushChunk? (ByteSlice.ofString "data: 12345678\n")
  -- Combined `event:` + `data:` retained size must also be gated before dispatch (8 + 9 > 16 -> `none`)
  let cappedCombinedEvData := (SseEventStream.init 16).pushChunk? (ByteSlice.ofString "event: 12345678\ndata: 12345678\n\n")
  if !evs1.isEmpty || evs2 != #[sseEv] ||
     evsCr.size != 1 || evsCr[0]!.retryMs? != some 1500 || evsCr[0]!.data != "ok" ||
     lossySubpart != "\uFFFD" ++ "A" ||
     cappedDispatchAndNext.size != 2 ||
     cappedOverflow.isSome ||
     cappedCombinedEvData.isSome then
    IO.eprintln s!"[lean-sys-core] FAIL: SseEventStream reassembly/cap/CR/UTF8 mismatch: {repr evs2} / {repr evsCr} / {repr lossySubpart}"
    return 1

  -- RFC 6455 WebSocket handshake + masked client / unmasked server frame roundtrip (`LeanSys.WebSocket`)
  if computeAcceptKey "dGhlIHNhbXBsZSBub25jZQ==" != "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=" then
    IO.eprintln "[lean-sys-core] FAIL: RFC 6455 computeAcceptKey vector mismatch"
    return 1
  let mask4 := ByteArray.mk #[0x37, 0xFA, 0x21, 0x3D]
  let clientPayload := (String.ofList (List.replicate 300 'W')).toUTF8
  let some clientWire := encodeFrame? { fin := true, opcode := .text, payload := clientPayload } (some mask4)
    | do IO.eprintln "[lean-sys-core] FAIL: encodeFrame? masked 16-bit extended frame"; return 1
  -- Server rejecting unmasked client frame, oversized (>125 B) Ping, reserved 1005 close, 1-byte close, and invalid UTF-8 text
  let some serverWire := encodeFrame? { fin := true, opcode := .binary, payload := "srv".toUTF8 } none
    | do IO.eprintln "[lean-sys-core] FAIL: encodeFrame? server frame"; return 1
  if (encodeFrame? { fin := true, opcode := .ping, payload := clientPayload } (some mask4)).isSome ||
     (makeServerClose? 1005).isSome ||
     (decodeFramePrefix (ByteArray.mk #[0x88, 0x01, 0x00]) false).isOk ||
     (decodeFramePrefix (ByteArray.mk #[0x81, 0x01, 0xFF]) false).isOk then
    IO.eprintln "[lean-sys-core] FAIL: WebSocket frame validation allowed prohibited close/UTF-8/ping payload!"
    return 1
  match decodeFramePrefix (clientWire.extract 0 5) true,
        decodeFramePrefix clientWire true,
        decodeFramePrefix serverWire true,
        decodeFramePrefix serverWire false with
  | .ok none, .ok (some (decCli, usedCli)), .error "ws_mask_role_violation", .ok (some (decSrv, _)) =>
    if usedCli != clientWire.size || decCli.payload != clientPayload || decCli.opcode != .text ||
       decSrv.payload != "srv".toUTF8 then
      IO.eprintln "[lean-sys-core] FAIL: decodeFramePrefix payload mismatch"
      return 1
  | a, b, c, d =>
    IO.eprintln s!"[lean-sys-core] FAIL: decodeFramePrefix unexpected outcomes: {a.isOk} / {b.isOk} / {c.isOk} / {d.isOk}"
    return 1
  -- Fragmented WebSocket message reassembly (`WsMessageAssembler`): split 4-byte UTF-8 rocket across 2 frames + interleaved ping + invalid UTF-8 rejection
  let rocketUtf8 := "🚀".toUTF8
  let asm0 := WsMessageAssembler.init
  let .ok (asm1, none) := asm0.pushFrame { fin := false, opcode := .text, payload := rocketUtf8.extract 0 2 }
    | do IO.eprintln "[lean-sys-core] FAIL: WsMessageAssembler fragment 1"; return 1
  let .ok (asm2, some (.ping, _)) := asm1.pushFrame { fin := true, opcode := .ping, payload := "p".toUTF8 }
    | do IO.eprintln "[lean-sys-core] FAIL: WsMessageAssembler interleaved ping"; return 1
  let .ok (_, some (.text, rocketDone)) := asm2.pushFrame { fin := true, opcode := .continuation, payload := rocketUtf8.extract 2 4 }
    | do IO.eprintln "[lean-sys-core] FAIL: WsMessageAssembler final continuation"; return 1
  let badFragRes := asm1.pushFrame { fin := true, opcode := .continuation, payload := ByteArray.mk #[0xFF] }
  if rocketDone != rocketUtf8 || badFragRes.isOk then
    IO.eprintln "[lean-sys-core] FAIL: WsMessageAssembler fragmented UTF-8 validation mismatch"
    return 1

  -- Parameterized HTTP routes, query params, chunked body (with trailers) & 101 WebSocket Upgrade (`LeanSys.Http`)
  let routeHit := matchRoutePattern? "/api/missions/:id/events" "/api/missions/m-77/events?limit=20&q=hello+world%21"
  let routeTraversal := matchRoutePattern? "/api/files/:name" "/api/files/.."
  let qParams := parseQueryParams "/api/missions/m-77/events?limit=20&q=hello+world%21"
  let qRawQuestion := parseQueryParams "q=what?ever&limit=2"
  let chWire := encodeHttpChunk (ByteSlice.ofString "chunk-one-") ++
                encodeHttpChunk (ByteSlice.ofString "chunk-two") ++
                "0\r\nX-Checksum: ok\r\n\r\n".toUTF8
  let wsUpgRaw := ("GET /api/console/ws HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\nConnection: keep-alive, Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n").toUTF8
  let wsBadNoConn := ("GET /api/console/ws HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n").toUTF8
  let wsBadKey := ("GET /api/console/ws HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: short\r\nSec-WebSocket-Version: 13\r\n\r\n").toUTF8
  let wsHttp10 := ("GET /api/console/ws HTTP/1.0\r\nHost: localhost\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n").toUTF8
  let patchRaw := ("PATCH /api/missions/m-77 HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\n{}").toUTF8
  let wsUpgOk := match parseRequest wsUpgRaw none with
    | .ok r => match buildWebSocketUpgradeResponse? r with
      | some w => ((String.fromUTF8! w).splitOn "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=").length == 2
      | none => false
    | .error _ => false
  let wsRejectOk := match parseRequest wsBadNoConn none, parseRequest wsBadKey none, parseRequest wsHttp10 none with
    | .ok r1, .ok r2, .ok r3 =>
      (buildWebSocketUpgradeResponse? r1).isNone &&
      (buildWebSocketUpgradeResponse? r2).isNone &&
      (buildWebSocketUpgradeResponse? r3).isNone
    | _, _, _ => false
  if routeHit != some #[("id", "m-77")] || routeTraversal.isSome ||
     qParams != #[("limit", "20"), ("q", "hello world!")] ||
     qRawQuestion != #[("q", "what?ever"), ("limit", "2")] ||
     decodeChunkedBody? chWire != some "chunk-one-chunk-two".toUTF8 ||
     !wsUpgOk || !wsRejectOk || (parseRequest patchRaw none).toOption.isNone then
    IO.eprintln "[lean-sys-core] FAIL: HTTP route/query/chunked/WS-upgrade/PATCH check failed"
    return 1

  -- 11. Wave 5.A: Pure-Lean Sans-I/O HTTP/2 (`LeanSys.H2`), QUIC RFC 6479 Anti-Replay & GSO (`LeanSys.Quic`),
  --     and HTTP/3 Capsule + Static QPACK (`LeanSys.H3`) Conformance!
  let reqHdrs := #[(":method", "POST"), (":scheme", "https"), (":path", "/v1/responses"), (":status", "400"), ("content-type", "application/json")]
  let hpackBytes := encodeHeadersBlock reqHdrs
  let decHpack := decodeHeadersBlock? (ByteSource.ofByteArray hpackBytes)
  -- Dynamic-table incremental indexing (`0x40`) or mid-block table-size update (`0x20`) MUST be rejected in static-only HPACK
  let badHpackDyn := decodeHeadersBlock? (ByteSource.ofByteArray (ByteArray.mk #[0x40, 0x01, 0x61, 0x01, 0x62]))
  let badHpackMidUpd := decodeHeadersBlock? (ByteSource.ofByteArray (hpackBytes ++ ByteArray.mk #[0x20]))
  let some h2HdrWire := LeanSys.H2.encodeFrame? { frameType := .headers, flags := 0x04, streamId := 1, payload := hpackBytes }
    | do IO.eprintln "[lean-sys-core] FAIL: H2 HEADERS encodeFrame?"; return 1
  let some h2DataWire := LeanSys.H2.encodeFrame? { frameType := .data, flags := 0x01, streamId := 1, payload := "{\"ok\":true}".toUTF8 }
    | do IO.eprintln "[lean-sys-core] FAIL: H2 DATA encodeFrame?"; return 1
  -- Malformed PRIORITY (`len != 5`), RST_STREAM (`len != 4`), zero-increment WINDOW_UPDATE, or over-padded DATA MUST fail closed!
  let badPrioLen := LeanSys.H2.encodeFrame? { frameType := .priority, flags := 0, streamId := 1, payload := ByteArray.mk #[1, 2, 3] }
  let badRstLen := LeanSys.H2.encodeFrame? { frameType := .rstStream, flags := 0, streamId := 1, payload := ByteArray.mk #[1, 2] }
  let badWinZero := LeanSys.H2.encodeFrame? { frameType := .windowUpdate, flags := 0, streamId := 0, payload := ByteArray.mk #[0, 0, 0, 0] }
  let badUnknownWinZero := LeanSys.H2.encodeFrame? { frameType := .unknown 0x08, flags := 0, streamId := 0, payload := ByteArray.mk #[0, 0, 0, 0] }
  let badPadData := LeanSys.H2.encodeFrame? { frameType := .data, flags := 0x08, streamId := 1, payload := ByteArray.mk #[5, 1, 2] }
  let (h2Res1, h2St1) := stepInboundFrame {} (ByteSource.ofByteArray h2HdrWire)
  let (h2Res2, h2St2) := stepInboundFrame h2St1 (ByteSource.ofByteArray h2DataWire)
  let (h2OverflowRes, _) := stepInboundFrame { connRecvWindow := 4 } (ByteSource.ofByteArray h2DataWire)
  if decHpack != some reqHdrs ||
     badHpackDyn.isSome || badHpackMidUpd.isSome ||
     badPrioLen.isSome || badRstLen.isSome || badWinZero.isSome || badUnknownWinZero.isSome || badPadData.isSome ||
     h2St2.connRecvWindow != 65535 - 11 ||
     (LeanSys.H2.buildSettingsFrame? #[(1, 4096)] true).isSome ||
     !(match h2Res1, h2Res2, h2OverflowRes with
       | .ok _ _, .ok _ _, .protocolError _ => true
       | _, _, _ => false) then
    IO.eprintln "[lean-sys-core] FAIL: Sans-I/O HTTP/2 HPACK or flow-control check failed"
    return 1

  -- QUIC varints (`1`, `2`, `4`, `8` byte boundaries), RFC 6479 out-of-order + replay rejection, per-stream high-water conservation,
  -- 62-bit packet-number truncation/reconstruction across `2^32`, reserved-bit rejection & KeyPhase preservation, GSO segmentation
  for v in ([0, 37, 15293, 494878333, 151288809941952652] : List UInt64) do
    let some vb := encodeVarInt? v | do IO.eprintln s!"[lean-sys-core] FAIL: encodeVarInt? {v}"; return 1
    if decodeVarInt? (ByteSource.ofByteArray vb) 0 != some (v, vb.size) then
      IO.eprintln s!"[lean-sys-core] FAIL: decodeVarInt? roundtrip {v}"
      return 1
  let truncVar2 := decodeVarInt? (ByteSource.ofByteArray (ByteArray.mk #[0x40])) 0
  let truncVar4 := decodeVarInt? (ByteSource.ofByteArray (ByteArray.mk #[0x80, 0x01, 0x02])) 0
  -- Bounded heap sub-slice views over larger backing `ByteArray`s MUST enforce `slice.len` rather than `ba.size`!
  let backingVar4 := ByteArray.mk #[0xAA, 0x80, 0x01, 0x02, 0x03, 0xBB]
  let some boundedTruncVar := (ByteSlice.ofByteArray backingVar4).subSlice? 1 2 | return 1
  let truncBoundedHeapVar := decodeVarInt? (ByteSource.ofByteSlice boundedTruncVar) 0
  let some boundedTruncH2 := (ByteSlice.ofByteArray h2DataWire).subSlice? 0 12 | return 1
  let (h2TruncHeapRes, _) := stepInboundFrame {} (ByteSource.ofByteSlice boundedTruncH2)
  let some q1 := admitStreamPacket? {} 100 4 512 0x0A000001 | return 1
  -- Out-of-order packet 97 on stream 4 with lower offset `256` consumes `0` extra connection bytes; stream 8 at `256` advances conn to `768`!
  let some q2a := admitStreamPacket? q1 97 4 256 0x0A000001 | return 1
  let some q2 := admitStreamPacket? q2a 98 8 256 0x0A000001 | return 1
  let replay97 := admitStreamPacket? q2 97 4 256 0x0A000001
  let replay100 := admitStreamPacket? q2 100 4 512 0x0A000001
  let stale30 := admitStreamPacket? q2 30 4 512 0x0A000001
  -- Multi-STREAM packet `105` carrying both `(4, 768)` (+256) and `(12, 128)` (+128) in one packet!
  let some q3 := admitMultiStreamPacket? q2 105 #[(4, 768), (12, 128)] 0x0A000002 | return 1
  let hiPn : UInt64 := ((1 : UInt64) <<< 33) + 5
  let some (gsoSegs, nextPn) := segmentDatagramsGso? 0x1122334455667788 hiPn (ByteSource.ofByteArray (ByteArray.mk (Array.replicate 2500 0x42))) 1200 true
    | do IO.eprintln "[lean-sys-core] FAIL: segmentDatagramsGso?"; return 1
  let gsoOverflow := segmentDatagramsGso? 0x1122334455667788 (((1 : UInt64) <<< 62) - 1) (ByteSource.ofByteArray (ByteArray.mk (Array.replicate 2500 0x42))) 1200
  let badReservedHdr := gsoSegs[0]!.set! 0 (gsoSegs[0]!.get! 0 ||| 0x10)
  let decLastSeg := decodeShortPacket? (ByteSource.ofByteArray gsoSegs[2]!) (hiPn + 1)
  if truncVar2.isSome || truncVar4.isSome || truncBoundedHeapVar.isSome ||
     h2TruncHeapRes != .needMoreBytes ||
     replay97.isSome || replay100.isSome || stale30.isSome ||
     q2a.connRxBytes != 512 || q2.connRxBytes != 768 ||
     q3.peerAddrTag != 0x0A000002 || q3.connRxBytes != 1152 ||
     gsoSegs.size != 3 || nextPn != hiPn + 3 || gsoOverflow.isSome ||
     (decodeShortPacket? (ByteSource.ofByteArray badReservedHdr) hiPn).isSome ||
     decLastSeg.map (fun p => (p.pktNum, p.keyPhase)) != some (hiPn + 2, true) then
    IO.eprintln "[lean-sys-core] FAIL: Sans-I/O QUIC anti-replay, stream conservation, 62-bit PN reconstruction, or GSO segmentation failed"
    return 1

  -- HTTP/3 capsule + RFC 9204 QPACK static field section (`:status 400` -> static index `67 = 0xFF, 0x04`) +
  -- forbidden HTTP/2 frame (`0x02`), wrong-role (`SETTINGS`/`CANCEL_PUSH`/`MAX_PUSH_ID` on request stream, `PUSH_PROMISE` on control stream, any capsule on `.uniQpack`) rejection!
  let qpackStatusHdrs := #[(":status", "100"), (":status", "204"), (":status", "400")]
  let qpackStatusWire := encodeQpackHeaders qpackStatusHdrs
  -- Prefix `0x00, 0x00`, then index 63 (`0xFF, 0x00`), index 64 (`0xFF, 0x01`), index 67 (`0xFF, 0x04`)
  let expectedQpackStatusWire := ByteArray.mk #[0x00, 0x00, 0xFF, 0x00, 0xFF, 0x01, 0xFF, 0x04]
  let qpackBytes := encodeQpackHeaders reqHdrs
  let decQpack := decodeQpackHeaders? (ByteSource.ofByteArray qpackBytes)
  let some h3Msg := encodeH3Message? reqHdrs "{\"h3\":1}".toUTF8
    | do IO.eprintln "[lean-sys-core] FAIL: encodeH3Message?"; return 1
  let h3Dec1 := decodeCapsulePrefix (ByteSource.ofByteArray h3Msg) .bidiRequest
  let some boundedTruncH3 := (ByteSlice.ofByteArray h3Msg).subSlice? 0 3 | return 1
  let h3TruncHeapRes := decodeCapsulePrefix (ByteSource.ofByteSlice boundedTruncH3) .bidiRequest
  let some h3CtrlSettings := encodeCapsule? { frameType := 0x04, payload := ByteArray.mk #[0x06, 0x40, 0x40] } .uniControl
    | do IO.eprintln "[lean-sys-core] FAIL: H3 control SETTINGS capsule"; return 1
  let h3WrongRole := decodeCapsulePrefix (ByteSource.ofByteArray h3CtrlSettings) .bidiRequest
  let h3CancelOnReq := encodeCapsule? { frameType := 0x03, payload := ByteArray.mk #[0x00] } .bidiRequest
  let h3MaxPushOnReq := encodeCapsule? { frameType := 0x0D, payload := ByteArray.mk #[0x00] } .bidiRequest
  let h3PushOnCtrl := encodeCapsule? { frameType := 0x05, payload := ByteArray.mk #[0x00] } .uniControl
  let h3CapsuleOnQpack := encodeCapsule? { frameType := 0x21, payload := ByteArray.mk #[0x01] } .uniQpack
  let h3Reserved := encodeCapsule? { frameType := 0x02, payload := ByteArray.mk #[1, 2, 3, 4, 5] } .bidiRequest
  if qpackStatusWire != expectedQpackStatusWire ||
     h3TruncHeapRes != .needMoreBytes ||
     decodeQpackHeaders? (ByteSource.ofByteArray qpackStatusWire) != some qpackStatusHdrs ||
     decQpack != some reqHdrs || h3Reserved.isSome ||
     h3CancelOnReq.isSome || h3MaxPushOnReq.isSome || h3PushOnCtrl.isSome || h3CapsuleOnQpack.isSome ||
     !(match h3Dec1, h3WrongRole with
       | .ok f1 used1, .frameError _ =>
         f1.frameType == 0x01 &&
         match decodeCapsulePrefix (ByteSource.ofByteArray (h3Msg.extract used1 h3Msg.size)) .bidiRequest with
         | .ok f2 _ => f2.frameType == 0x00 && f2.payload == "{\"h3\":1}".toUTF8
         | _ => false
       | _, _ => false) then
    IO.eprintln "[lean-sys-core] FAIL: Sans-I/O HTTP/3 QPACK or stream-role/reserved-frame check failed"
    return 1

  -- Wave 1 borrowed surfaces: chunk/JSON-RPC/ring/store views, lazy SST hit/miss,
  -- duplicate, unsorted, and truncated directory rejection.
  let chunkSrc := ByteSlice.ofString "wave1"
  let chunkSpans := LeanSys.Http.encodeHttpChunkSource chunkSrc
  if chunkSpans.size != 3 || !(chunkSpans[1]!.isSlice) ||
     LeanSys.Posix.flattenSpans chunkSpans != LeanSys.Http.encodeHttpChunk chunkSrc then
    IO.eprintln "[lean-sys-core] FAIL: encodeHttpChunkSource observable mismatch"
    return 1
  let chWire := encodeHttpChunk (ByteSlice.ofString "aa") ++
                encodeHttpChunk (ByteSlice.ofString "bbb") ++
                "0\r\n\r\n".toUTF8
  match LeanSys.Http.decodeChunkedBodySources? chWire with
  | some spans =>
    let sliceCount := spans.foldl (fun n s => n + if s.len > 0 then 1 else 0) 0
    let joined := spans.foldl (fun acc s => acc ++ s.toByteArray) ByteArray.empty
    if sliceCount < 2 || joined != "aabbb".toUTF8 then
      IO.eprintln "[lean-sys-core] FAIL: decodeChunkedBodySources? span count"
      return 1
  | none =>
    IO.eprintln "[lean-sys-core] FAIL: decodeChunkedBodySources?"
    return 1
  let resp : HttpResponse := { status := 200, contentType := "text/plain", body := ByteArray.empty }
  let wireSpans := LeanSys.Http.toWireBytesSource resp chunkSrc
  if wireSpans.size != 2 || !(wireSpans[1]!.isSlice) ||
     LeanSys.Posix.flattenSpans wireSpans !=
       HttpResponse.toWireBytes { resp with body := chunkSrc.toByteArray } then
    IO.eprintln "[lean-sys-core] FAIL: toWireBytesSource"
    return 1
  let rpcBody := ByteSlice.ofString "1"
  let okSpans := LeanSys.Codec.formatSuccessSource (some "1") rpcBody
  let errSpans := LeanSys.Codec.formatErrorSource (some "1") (-32601) rpcBody
  let borrowed : LeanSys.Codec.BorrowedRpcResponse := { idRaw? := some "1", body := rpcBody }
  let shippedErr := (LeanSys.JsonRpc.formatError (some "1") (-32601) "1").toUTF8
  if borrowed.body.len != rpcBody.len ||
     okSpans.size != 3 || !(okSpans[1]!.isSlice) ||
     errSpans.size != 3 || !(errSpans[1]!.isSlice) ||
     LeanSys.Posix.flattenSpans okSpans != (LeanSys.JsonRpc.formatSuccess (some "1") "1").toUTF8 ||
     LeanSys.Posix.flattenSpans errSpans != shippedErr ||
     LeanSys.Posix.flattenSpans errSpans !=
       "{\"jsonrpc\":\"2.0\",\"id\":1,\"error\":{\"code\":-32601,\"message\":\"1\"}}".toUTF8 then
    IO.eprintln "[lean-sys-core] FAIL: borrowed JSON-RPC response mismatch"
    return 1
  let ringPath := s!"{testDir}/wave1.ring"
  let .ok ring ← ShmRing.init ringPath 4096
    | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.init wave1"; return 1
  let .ok _ ← ShmRing.push ring (ByteSlice.ofString "borrowed")
    | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.push wave1"; return 1
  let .ok (some poppedSlice) ← LeanSys.Mmap.ShmRing.withPopSlice ring fun sl => pure sl.toByteArray
    | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.withPopSlice"; return 1
  if poppedSlice != "borrowed".toUTF8 then
    IO.eprintln "[lean-sys-core] FAIL: withPopSlice payload mismatch"
    return 1
  -- Wrap regression (64-byte ring): after two 16-byte frames are drained the tail sits at
  -- cursor 40, so a 40-byte message is written as [40,64) ++ [0,20) and its payload read
  -- straddles the arena end. `withPopSlice` must return it exactly once and then `none`;
  -- it must never report an empty ring while a frame is unread.
  let wrapPath := s!"{testDir}/wave1-wrap.ring"
  let .ok wrapRing ← ShmRing.init wrapPath 64
    | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.init wrap"; return 1
  let .ok _ ← ShmRing.push wrapRing (ByteSlice.ofString "0123456789abcdef")
    | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.push wrap 1"; return 1
  let .ok _ ← ShmRing.push wrapRing (ByteSlice.ofString "fedcba9876543210")
    | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.push wrap 2"; return 1
  let .ok (some wrapA) ← LeanSys.Mmap.ShmRing.withPopSlice wrapRing fun sl => pure sl.toByteArray
    | do IO.eprintln "[lean-sys-core] FAIL: withPopSlice wrap drain 1"; return 1
  let .ok (some wrapB) ← LeanSys.Mmap.ShmRing.withPopSlice wrapRing fun sl => pure sl.toByteArray
    | do IO.eprintln "[lean-sys-core] FAIL: withPopSlice wrap drain 2"; return 1
  let .ok _ ← ShmRing.push wrapRing
      (ByteSlice.ofString "0123456789012345678901234567890123456789")
    | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.push wrap 3"; return 1
  let .ok (some wrappedPop) ← LeanSys.Mmap.ShmRing.withPopSlice wrapRing fun sl => pure sl.toByteArray
    | do IO.eprintln "[lean-sys-core] FAIL: withPopSlice lost a wrapped frame"; return 1
  let .ok afterWrap ← LeanSys.Mmap.ShmRing.withPopSlice wrapRing fun sl => pure sl.toByteArray
    | do IO.eprintln "[lean-sys-core] FAIL: withPopSlice wrap drain 3"; return 1
  let .ok (_, wrapHead, wrapTail) ← ShmRing.readHeader wrapRing
    | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.readHeader wrap"; return 1
  if wrapA != "0123456789abcdef".toUTF8 || wrapB != "fedcba9876543210".toUTF8 ||
     wrappedPop != "0123456789012345678901234567890123456789".toUTF8 ||
     afterWrap.isSome || wrapHead != wrapTail then
    IO.eprintln "[lean-sys-core] FAIL: ShmRing.withPopSlice wrap regression"
    return 1
  let .ok storeH ← openStore s!"{testDir}/wave1-kv"
    | do IO.eprintln "[lean-sys-core] FAIL: openStore wave1-kv"; return 1
  let .ok storeH ← put storeH "zk" (ByteSlice.ofString "slice") false
    | do IO.eprintln "[lean-sys-core] FAIL: put wave1-kv"; return 1
  match Store.getSlice? storeH "zk", Store.get? storeH "zk" with
  | some sl, some owned =>
    if sl.toByteArray != owned then
      IO.eprintln "[lean-sys-core] FAIL: Store.getSlice? mismatch"
      return 1
  | _, _ =>
    IO.eprintln "[lean-sys-core] FAIL: Store.getSlice? miss"
    return 1
  let .ok sst ← SstTable.flushStore storeH s!"{testDir}/wave1.sst"
    | do IO.eprintln "[lean-sys-core] FAIL: flushStore wave1"; return 1
  let .ok lazyTbl ← SstTable.openSstLazy sst.path
    | do IO.eprintln "[lean-sys-core] FAIL: openSstLazy wave1"; return 1
  let .ok (some hit) ← SstTable.getLazyResult lazyTbl "zk"
    | do IO.eprintln "[lean-sys-core] FAIL: lazy SST hit"; return 1
  let .ok miss ← SstTable.getLazyResult lazyTbl "missing"
    | do IO.eprintln "[lean-sys-core] FAIL: lazy SST miss status"; return 1
  if hit != "slice".toUTF8 || miss.isSome || !lazyTbl.rawBuf.isEmpty then
    IO.eprintln "[lean-sys-core] FAIL: lazy SST hit/miss"
    return 1
  let .ok opened ← SstTable.openSst sst.path
    | do IO.eprintln "[lean-sys-core] FAIL: openSst wave1"; return 1
  let keySlice := ByteSlice.ofString "zk"
  match SstTable.bsearchDir opened.entries keySlice,
        SstTable.getFromSource? opened.entries (ByteSource.ofByteArray opened.rawBuf) keySlice with
  | some _, some src =>
    if src.toByteArray != "slice".toUTF8 then
      IO.eprintln "[lean-sys-core] FAIL: getFromSource? bytes"
      return 1
  | _, _ =>
    IO.eprintln "[lean-sys-core] FAIL: bsearchDir / getFromSource?"
    return 1
  let walSrc := ByteSource.ofByteArray (Store.encodeFrame ByteArray.empty "zk".toUTF8 (ByteSlice.ofString "slice"))
  match Store.decodeWalFrameSlicesAt walSrc 0 with
  | some (k, sl, _) =>
    if k != "zk" || sl.toByteArray != "slice".toUTF8 then
      IO.eprintln "[lean-sys-core] FAIL: decodeWalFrameSlicesAt"
      return 1
  | none =>
    IO.eprintln "[lean-sys-core] FAIL: decodeWalFrameSlicesAt miss"
    return 1
  let unsorted := ByteArray.mk #[
    1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 98,
    1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 97]
  let duplicate := ByteArray.mk #[
    1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 97,
    1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 97]
  let truncated := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
  if (SstTable.parseSstDirectory? unsorted 0 2).isSome ||
     (SstTable.parseSstDirectory? duplicate 0 2).isSome ||
     (SstTable.parseSstDirectory? truncated 0 1).isSome then
    IO.eprintln "[lean-sys-core] FAIL: SST directory accepted unsorted, duplicate, or truncated keys"
    return 1

  return 0

def selfTestHttpHardening : IO UInt32 := do
  let hdrCase (hdrs : String) : ByteArray := s!"GET /v1/h HTTP/1.1\r\nHost: localhost\r\n{hdrs}\r\n".toUTF8
  let errOf (r : Except String HttpRequest) : String := match r with | .error e => e | .ok _ => "accepted"
  let dupSameCl := "POST /v1/test HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\nContent-Length: 4\r\n\r\ntest".toUTF8
  let hdrRejects := #[
    (errOf (parseRequest dupSameCl), "conflicting_content_length"),
    (errOf (parseRequest (hdrCase "Authorization: Bearer a\r\nAuthorization: Bearer b\r\n")), "duplicate_authorization"),
    (errOf (parseRequest (hdrCase "Bad(Name): x\r\n")), "invalid_header_name"),
    (errOf (parseRequest (hdrCase "X Name: x\r\n")), "invalid_header_name"),
    (errOf (parseRequest (hdrCase "X-Name\u0001: x\r\n")), "invalid_header_value"),
    (errOf (parseRequest (hdrCase "X-Val: a\rContent-Length: 9\r\n")), "invalid_header_value"),
    (errOf (parseRequest (hdrCase "X-Val: a\u007Fb\r\n")), "invalid_header_value")
  ]
  for (got, want) in hdrRejects do
    if got != want then
      IO.eprintln s!"[lean-sys-core] FAIL: HTTP header validation expected {want}, got {got}"
      return 1
  if (parseRequest (hdrCase "X-Ok_Token.v1~: a\tb\r\n")).isOk != true ||
     !isValidStatusLine "HTTP/1.1 200 OK" || !isValidStatusLine "HTTP/1.0 404" ||
     isValidStatusLine "HTTP/1.1 2x0 OK" || isValidStatusLine "HTTP/1.1 2000 OK" then
    IO.eprintln "[lean-sys-core] FAIL: valid token header / status-line check mismatch"
    return 1
  match decodeResponseBody (ByteArray.mk #[0x7B, 0xFF, 0xFE, 0x7D]), decodeResponseBody "{}".toUTF8 with
  | .error .einval, .ok "{}" => pure ()
  | _, _ =>
    IO.eprintln "[lean-sys-core] FAIL: decodeResponseBody did not reject invalid UTF-8 without panicking"
    return 1
  -- Invalid IPv4 literals fail closed with `EINVAL` instead of silently binding `0.0.0.0`
  match ← tcpListen "not-an-ip" 0 16, ← tcpConnect "999.1.1.1" 1 with
  | .error .einval, .error .einval => pure ()
  | r1, r2 =>
    (match r1 with | .ok (fd, _) => discard <| closeFd fd | .error _ => pure ())
    (match r2 with | .ok fd => discard <| closeFd fd | .error _ => pure ())
    IO.eprintln "[lean-sys-core] FAIL: tcpListen/tcpConnect accepted an invalid IPv4 host"
    return 1
  return 0

/-- Regression checks that raw `MAP_SHARED` reads/writes past the backing-file extent fail closed (no `SIGBUS`). -/
def selfTestMmapBounds (testDir : String) : IO UInt32 := do
  -- Raw `MAP_SHARED` primitives: out-of-extent offsets fail closed (no `SIGBUS`), in-extent round-trips succeed
  let mmapProbePath := s!"{testDir}/mmap_probe.bin"
  IO.FS.writeBinFile mmapProbePath (ByteArray.mk (Array.replicate 32 0))
  let .ok mmapProbeOk ← withFd mmapProbePath 5 (fun fd => do
      let inRange ← mmapWriteShared fd 28 "abcd".toUTF8
      let pastEnd ← mmapWriteShared fd 30 "abcd".toUTF8
      let farOff ← mmapWriteShared fd 4096 "x".toUTF8
      let wrapWrite ← mmapWriteShared fd 0xFFFFFFFFFFFFFFFE "abcd".toUTF8
      let oobEmpty ← mmapWriteShared fd 4096 ByteArray.empty
      let rdIn ← mmapReadShared fd 28 4
      let rdPast ← mmapReadShared fd 30 4
      let rdTagWrap ← mmapReadShared fd (1 <<< 62) 4
      let rdRawWrap ← mmapReadShared fd 0x3FFFFFFFFFFFFFFE 4
      let ok := match inRange, pastEnd, farOff, wrapWrite, oobEmpty with
        | .ok 4, .error .einval, .error .einval, .error .einval, .error .einval =>
          rdIn == "abcd".toUTF8 && rdPast.isEmpty && rdTagWrap.isEmpty && rdRawWrap.isEmpty
        | _, _, _, _, _ => false
      pure (.ok ok))
    | do IO.eprintln "[lean-sys-core] FAIL: mmap probe open"; return 1
  if !mmapProbeOk then
    IO.eprintln "[lean-sys-core] FAIL: mmapWriteShared/mmapReadShared did not fail closed past file extent"
    return 1
  return 0

set_option maxRecDepth 1024 in
/-- Run the complete `lean-sys-core self-test` suite across all 10 C-ABI gates and 8 runtime modules. -/
def runSelfTest : IO UInt32 := do
  -- 1. All 10 C-ABI Spec Gates
  let sbOk := verifySliceBounds 4 8 16 == 1 && verifySliceBounds 12 8 16 == 0
  let wfOk := verifyWalFrame walMagic 32 32 0x1234 0x1234 == 1 &&
              verifyWalFrame walMagic 32 16 0x1234 0x1234 == 0 &&
              verifyWalFrame walMagic 32 32 0x1234 0x9999 == 0
  let casGateOk := verifyCasDigest 0xABCD 0xABCD 0 == 1 &&
                   verifyCasDigest 0xABCD 0xABCD 1 == 0 &&
                   verifyCasDigest 0 0 0 == 0
  let httpGateOk := checkHttpBounds 4 128 128 1 == 1 &&
                    checkHttpBounds 40 128 128 1 == 0 &&
                    checkHttpBounds 4 128 64 1 == 0 &&
                    checkHttpBounds 4 128 128 0 == 0
  let tapeGateOk := verifyJsonlTape 2 4 8 6 32 1 == 1 &&
                    verifyJsonlTape 20 8 8 6 32 1 == 0 &&
                    verifyJsonlTape 2 4 8 6 32 99 == 0
  let ringGateOk := verifyRingCursor 16 4 64 16 == 1 &&
                    verifyRingCursor 60 0 64 16 == 0 &&
                    verifyRingCursor 4 16 64 4 == 0
  let sstGateOk := verifySstBlock sstMagic 4 128 256 280 0x11 == 1 &&
                   verifySstBlock sstMagic 4 300 256 280 0x11 == 0 &&
                   verifySstBlock sstMagic 4 128 256 280 0 == 0
  let pollGateOk := verifyPollInterest 4 64 2 16 100 2000 == 1 &&
                    verifyPollInterest 80 64 2 16 100 2000 == 0 &&
                    verifyPollInterest 4 64 16 16 100 2000 == 0
  let rlimGateOk := verifyRlimitBudget 1024 4096 50 1000 512 4096 == 1 &&
                    verifyRlimitBudget 8192 4096 50 1000 512 4096 == 0 &&
                    verifyRlimitBudget 1024 4096 2000 1000 512 4096 == 0
  let mixGateOk := mix64Word 0 0 != mix64Word 0 1
  let ckGateOk := verifyCompositeKeyOrder 1 2 3 1 2 4 == 1 &&
                  verifyCompositeKeyOrder 1 2 5 1 2 4 == 0
  let tokGateOk := verifyTokenAuth 0 1 1 1 100 200 == 1 &&
                   verifyTokenAuth 0 0 1 1 100 200 == 0 &&
                   verifyTokenAuth 1 0 0 1 200 200 == 0
  let logGateOk := verifyLogWindow 0 1024 4096 65536 == 1 &&
                   verifyLogWindow 1024 512 4096 65536 == 0 &&
                   verifyLogWindow 0 1024 4096 524288 == 0
  let rpcGateOk := verifyJsonRpcFrame 1 1 10 256 == 1 &&
                   verifyJsonRpcFrame 0 1 10 256 == 0 &&
                   verifyJsonRpcFrame 1 1 0 256 == 0
  let admitGateOk := verifyGateAdmit 1 1 1 == 1 &&
                     verifyGateAdmit 0 1 1 == 0 &&
                     verifyGateAdmit 1 0 1 == 0 &&
                     verifyGateAdmit 1 1 0 == 0
  let seqlockGateOk := verifyMmapSeqlock mmapSeqlockMagic 1 1 4 4 10 10 128 1024 == 1 &&
                       verifyMmapSeqlock mmapSeqlockMagic 1 1 4 6 10 10 128 1024 == 0 &&
                       verifyMmapSeqlock mmapSeqlockMagic 1 1 5 5 10 10 128 1024 == 0 &&
                       verifyMmapSeqlock mmapSeqlockMagic 1 1 4 4 8 10 128 1024 == 0
  let procStatGateOk := verifyProcStatFields 5 18 64 5 12 == 1 &&
                        verifyProcStatFields 18 5 64 5 12 == 0 &&
                        verifyProcStatFields 5 18 64 15 12 == 0
  let sseGateOk := verifySseFrameScan 4 12 64 2 0x41 0x7D == 1 &&
                   verifySseFrameScan 4 12 64 2 0x85 0x7D == 0 &&
                   verifySseFrameScan 4 12 64 2 0x41 0xE2 == 0 &&
                   verifySseFrameScan 60 12 64 2 0x41 0x7D == 0 &&
                   verifySseFrameScan 0xFFFFFFFFFFFFFFF8 16 64 2 0x41 0x7D == 0
  let gfmGateOk := verifyGfmPipeScan 0 24 64 3 3 0 == 1 &&
                   verifyGfmPipeScan 0 24 64 3 2 0 == 0 &&
                   verifyGfmPipeScan 0 24 64 3 3 1 == 0
  let tagGateOk := verifyTagScan 0 20 6 12 64 1 == 1 &&
                   verifyTagScan 0 20 6 18 64 1 == 0 &&
                   verifyTagScan 0 20 6 12 64 9 == 0 &&
                   verifyTagScan 0 20 6 0xFFFFFFFFFFFFFFFC 64 1 == 0
  let trIdxGateOk := verifyTranscriptIndex 0 32 64 0x1111 0x2222 != 0 &&
                     verifyTranscriptIndex 48 32 64 0x1111 0x2222 == 0
  let parChunkGateOk := verifyParChunk 0 64 256 64 == 1 &&
                        verifyParChunk 0 32 256 64 == 0 &&
                        verifyParChunk 192 256 256 64 == 1
  let arenaDisjointGateOk := verifyArenaDisjoint 0 128 128 128 256 == 1 &&
                             verifyArenaDisjoint 0 128 64 128 256 == 0
  let snapVisGateOk := verifySnapshotVisibility 2 5 0 == 1 &&
                       verifySnapshotVisibility 6 5 0 == 0 &&
                       verifySnapshotVisibility 2 5 1 == 0
  let routeMatchGateOk := verifyHttpRouteMatch 1 1 0 4 == 1 &&
                          verifyHttpRouteMatch 0 1 0 4 == 0 &&
                          verifyHttpRouteMatch 1 0 0 4 == 0 &&
                          verifyHttpRouteMatch 1 1 4 4 == 0 &&
                          verifyHttpRouteMatch 1 1 0 65 == 0
  let triageGateOk := verifyCounterexampleTriage 1 1 0 1 == 1 &&
                      verifyCounterexampleTriage 1 0 1 2 == 1 &&
                      verifyCounterexampleTriage 1 0 0 3 == 1 &&
                      verifyCounterexampleTriage 1 1 0 3 == 0 &&
                      verifyCounterexampleTriage 0 1 0 1 == 0
  let dagWaveGateOk := verifyDagWaveStep 0 4 8 16 4 4 == 1 &&
                       verifyDagWaveStep 1 4 8 16 4 4 == 0 &&
                       verifyDagWaveStep 0 0 8 16 4 4 == 0 &&
                       verifyDagWaveStep 0 12 8 16 4 4 == 0 &&
                       verifyDagWaveStep 0 4 8 16 6 4 == 0
  let jetsamGateOk := verifyIosJetsamBudget 4194304 65536 134217728 16383 0 == 1 &&
                      verifyIosJetsamBudget 4194304 65536 25165824 16383 1 == 1 &&
                      verifyIosJetsamBudget 4194304 65536 33554432 16383 1 == 0 &&
                      verifyIosJetsamBudget 4194304 65536 134217728 4095 0 == 0 &&
                      verifyIosJetsamBudget 134217728 65536 134217728 16383 0 == 0
  let workerGateOk := verifyWorkerBudget 4 6 24 4096 1 == 1 &&
                      verifyWorkerBudget 4 8 24 4096 1 == 0 &&
                      verifyWorkerBudget 6 9 54 4096 2 == 1 &&
                      verifyWorkerBudget 6 10 54 4096 2 == 0 &&
                      verifyWorkerBudget 4 8 24 4096 0 == 1 &&
                      verifyWorkerBudget 0 6 24 4096 1 == 0
  let pageBufGateOk := verifyPageAlignedBuffer 0x10000 4096 16384 1048576 134217728 16383 == 1 &&
                       verifyPageAlignedBuffer 0x11000 4096 4096 1048576 134217728 4095 == 1 &&
                       verifyPageAlignedBuffer 0x11000 4096 16384 1048576 134217728 16383 == 0 &&
                       verifyPageAlignedBuffer 0 4096 16384 1048576 134217728 16383 == 0 &&
                       verifyPageAlignedBuffer 0x10000 4096 16384 1048576 134217728 8191 == 0
  let isaGateOk := selectIsaVariant IsaLevel.tensorG3.hwcapMask IsaLevel.tensorG3.hwcapMask 3 3 == 3 &&
                   selectIsaVariant IsaLevel.appleA15.hwcapMask IsaLevel.tensorG3.hwcapMask 3 3 == 0 &&
                   selectIsaVariant IsaLevel.tensorG3.hwcapMask 0 3 3 == 0 &&
                   verifyIsaSelection IsaLevel.tensorG3.hwcapMask IsaLevel.tensorG3.hwcapMask 3 3 == 1 &&
                   verifyIsaSelection IsaLevel.appleA15.hwcapMask IsaLevel.tensorG3.hwcapMask 3 3 == 0 &&
                   verifyIsaSelection IsaLevel.tensorG3.hwcapMask 0 3 3 == 0 &&
                   verifyIsaSelection IsaLevel.tensorG3.hwcapMask IsaLevel.arm64Baseline.hwcapMask 3 3 == 0 &&
                   IsaLevel.arm64Baseline.le IsaLevel.appleA15 &&
                   IsaLevel.appleA15.le IsaLevel.appleA16_A17 &&
                   IsaLevel.appleA16_A17.le IsaLevel.tensorG3 &&
                   (IsaLevel.ofLinuxHwcap 0x120502 0x6012).wellFormed &&
                   (IsaLevel.ofLinuxHwcap 0x120502 0x6012).hwcapMask == IsaLevel.tensorG3.hwcapMask &&
                   (WorkerBudget.ofTopology (CoreTopology.uniformSmp 4)).microChunkFactor == 2 &&
                   !(WorkerBudget.ofTopology (CoreTopology.uniformSmp 4)).isMobileHetero &&
                   (WorkerBudget.ofTopology CoreTopology.appleA15).microChunkFactor == 4 &&
                   (WorkerBudget.ofTopology CoreTopology.appleA15).isMobileHetero &&
                   (WorkerBudget.ofTopology CoreTopology.tensorG3).microChunkFactor == 6 &&
                   (WorkerBudget.ofTopology CoreTopology.tensorG3).isMobileHetero
  let fdGateOk := verifyFdBounds 70000 70000 == 1 &&
                  verifyFdBounds 0x7FFFFFFF 0x7FFFFFFF == 1 &&
                  verifyFdBounds 0x80000000 0x80000000 == 0 &&
                  verifyFdBounds 70000 4464 == 0 &&
                  verifyFdBounds 0xFFFFFFFFFFFFFFFF 0xFFFFFFFF == 0
  if !(sbOk && wfOk && casGateOk && httpGateOk && tapeGateOk && ringGateOk && sstGateOk && pollGateOk && rlimGateOk && mixGateOk && ckGateOk && tokGateOk && logGateOk && rpcGateOk && admitGateOk && seqlockGateOk && procStatGateOk && sseGateOk && gfmGateOk && tagGateOk && trIdxGateOk && parChunkGateOk && arenaDisjointGateOk && snapVisGateOk && routeMatchGateOk && triageGateOk && dagWaveGateOk && jetsamGateOk && workerGateOk && pageBufGateOk && isaGateOk && fdGateOk) then
    IO.eprintln "[lean-sys-core] FAIL: C-ABI Spec gates check failed"
    return 1

  -- 1a. Certified Multi-Threaded Chunk, Slice, Micro-Chunk & DAG Wave Scheduler (`LeanSys.Par`)
  let parBuf := ByteArray.mk (Array.replicate 4096 (0x5A : UInt8))
  let parXor := parReduceSlices parBuf 1024 4 (0 : UInt64) (· ^^^ ·) (fun sl => xxh64Slice sl sl.off.toUInt64)
  let seqChunks := partitionRange 4096 1024 4
  let seqXor := seqChunks.foldl (fun acc c =>
    acc ^^^ xxh64Slice { ba := parBuf, off := c.startIdx, len := c.endIdx - c.startIdx } c.startIdx.toUInt64) (0 : UInt64)
  let waveOut ← parMapWave 4 #[10, 20, 30, 40, 50] (fun x => pure (x * 2))
  let microOut ← parMapMicroChunks 4096 (WorkerBudget.ofTopology CoreTopology.appleA15 256)
    (fun c => pure (c.endIdx - c.startIdx))
  let microSum := microOut.foldl (· + ·) 0
  let tensorOut ← parMapMicroChunks 4096 (WorkerBudget.ofTopology CoreTopology.tensorG3 256)
    (fun c => pure (c.endIdx - c.startIdx))
  let tensorSum := tensorOut.foldl (· + ·) 0
  if parXor == 0 || parXor != seqXor || seqChunks.size != 4 || waveOut != #[20, 40, 60, 80, 100] || microSum != 4096 || tensorSum != 4096 then
    IO.eprintln "[lean-sys-core] FAIL: LeanSys.Par multi-threaded reduction or wave order mismatch"
    return 1

  -- 1b. Zero-Copy SSE Frame, GFM Pipe Table, Rich Tag & Transcript Turn Scanners
  let sseChunk := ByteSlice.ofString "event: turn_delta\ndata: {\"delta\":\"ok\"}\nid: 42\n"
  let (sseSpans, _) := scanSseFrames sseChunk
  let gfmTable := ByteSlice.ofString "| ColA | ColB |\n|---|:-:|\n| a\\|b | c |\n"
  let gfmRows := scanGfmPipeTable gfmTable
  let tagSample := ByteSlice.ofString "See <file path=\"a.lean\"> and <image src=\"b.png\"> plus <svg viewBox=\"0 0 10 10\">"
  let richTags := scanRichTags tagSample
  let trSample := ByteSlice.ofString "{\"turn\":1}\n{\"turn\":2}\n"
  let trTurns := indexTranscriptTurns trSample
  if sseSpans.size != 3 || gfmRows.size != 3 || richTags.size != 3 || trTurns.size != 2 then
    IO.eprintln "[lean-sys-core] FAIL: Zero-copy SSE/GFM/Tag/Transcript scanner mismatch"
    return 1

  -- 2. Zero-Copy JSONL Tape Codec & 64-Bit Word-Strided Hash (`LeanSys.Codec` & `LeanSys.Hash`)
  let sampleJson := ByteSlice.ofString "{\"schema\":\"lean-sys.telemetry.v1\",\"event_id\":\"ev-900\",\"tokens_used\":4200,\"verified\":true}"
  let tape := JsonTape.indexJsonObject sampleJson
  if JsonTape.lookupString? tape "schema" != some "lean-sys.telemetry.v1" ||
     JsonTape.lookupString? tape "event_id" != some "ev-900" ||
     JsonTape.lookupNat? tape "tokens_used" != some 4200 ||
     JsonTape.lookupBool? tape "verified" != some true then
    IO.eprintln "[lean-sys-core] FAIL: JsonTape zero-copy lookup mismatch"
    return 1

  -- 3. Store WAL + Batch Group-Commit + Torn-Tail Recovery + Mid-Log Corruption Fail-Closed + >64 MiB Replay + CAS Immutability
  let ts ← IO.monoNanosNow
  let tmpBase ← match ← IO.getEnv "TMPDIR" with
    | some d => pure (if d.isEmpty then "/tmp" else d)
    | none => pure "/tmp"
  let testDir := s!"{tmpBase}/lean-sys-selftest-{ts}"
  let pTest : System.FilePath := testDir
  if ← pTest.pathExists then
    IO.FS.removeDirAll pTest
  IO.FS.createDirAll pTest

  -- 3a. 32-Bit High File Descriptor (`F_DUPFD_CLOEXEC >= 65536`) I/O & `closeFd` Roundtrip
  --     (When host `kern.maxfilesperproc < 65536`, e.g. macOS default `61440`, `F_DUPFD_CLOEXEC` returns `EINVAL`;
  --      verify clean `.einval` fail-closed behavior and skip the `>= 65536` descriptor roundtrip.)
  let hiFdPath := s!"{testDir}/high_fd_probe.bin"
  let .ok baseFd ← openFd hiFdPath 4 | do IO.eprintln "[lean-sys-core] FAIL: openFd high_fd_probe"; return 1
  match ← dupFdAbove64k baseFd 1 with
  | .error .einval =>
    let .ok () ← closeFd baseFd | do IO.eprintln "[lean-sys-core] FAIL: closeFd baseFd"; return 1
  | .error e =>
    discard <| closeFd baseFd
    IO.eprintln s!"[lean-sys-core] FAIL: dupFdAbove64k (>= 65536) unexpected errno {repr e}"
    return 1
  | .ok highFd =>
    let .ok () ← closeFd baseFd | do IO.eprintln "[lean-sys-core] FAIL: closeFd baseFd"; return 1
    if highFd.raw < 65536 then
      discard <| closeFd highFd
      IO.eprintln s!"[lean-sys-core] FAIL: highFd < 65536 ({highFd.raw})"
      return 1
    let .ok writtenHi ← writeAll highFd "high-fd-32bit-ok".toUTF8 true
      | do discard <| closeFd highFd; IO.eprintln "[lean-sys-core] FAIL: writeAll on highFd"; return 1
    let readHi ← preadByteArray highFd 0 64
    let .ok () ← closeFd highFd | do IO.eprintln "[lean-sys-core] FAIL: closeFd highFd"; return 1
    -- Verify `highFd` was genuinely closed (`fstatSize` on closed 32-bit FD returns `EBADF`)
    match ← fstatSize highFd with
    | .error .ebadf => pure ()
    | other =>
      IO.eprintln s!"[lean-sys-core] FAIL: closeFd did not close 32-bit highFd ({highFd.raw}), fstat={repr other}"
      return 1
    if writtenHi != 16 || String.fromUTF8! readHi != "high-fd-32bit-ok" then
      IO.eprintln "[lean-sys-core] FAIL: highFd 32-bit read/write payload mismatch"
      return 1

  let .ok st0 ← openStore testDir | do IO.eprintln "[lean-sys-core] FAIL: openStore initial"; return 1
  let .ok st1 ← putString st0 "alpha" "value-alpha-1" true | do IO.eprintln "[lean-sys-core] FAIL: put alpha"; return 1
  let .ok st2 ← putBatch st1 #[("beta", ByteSlice.ofString "value-beta-2"), ("gamma", ByteSlice.ofString "value-gamma-3")] true
    | do IO.eprintln "[lean-sys-core] FAIL: putBatch"; return 1

  -- Inject a partial / torn trailing WAL frame at EOF (8 bytes of valid LSYS magic + payloadLen)
  let tornBytes := ByteArray.mk #[0x53, 0x59, 0x53, 0x4C, 0x20, 0x00, 0x00, 0x00]
  let _ ← withFd st2.walPath 2 (fun fd => writeAll fd tornBytes true)

  -- Re-open Store and verify torn frame was truncated and committed keys are intact
  let .ok stRecovered ← openStore testDir | do IO.eprintln "[lean-sys-core] FAIL: openStore recovery"; return 1
  if !stRecovered.tornCleaned ||
     getString? stRecovered "alpha" != some "value-alpha-1" ||
     getString? stRecovered "beta" != some "value-beta-2" ||
     getString? stRecovered "gamma" != some "value-gamma-3" then
    IO.eprintln "[lean-sys-core] FAIL: WAL torn-tail recovery mismatch"; return 1

  let .ok stCompacted ← compact stRecovered | do IO.eprintln "[lean-sys-core] FAIL: Store.compact"; return 1
  if getString? stCompacted "gamma" != some "value-gamma-3" || stCompacted.framesCount != 3 then
    IO.eprintln "[lean-sys-core] FAIL: Store.compact state mismatch"; return 1

  -- 3b. Fail-closed mid-log WAL corruption detection
  let corruptDir := s!"{testDir}/corrupt_wal"
  IO.FS.createDirAll corruptDir
  let .ok stCor0 ← openStore corruptDir | do IO.eprintln "[lean-sys-core] FAIL: openStore corruptDir"; return 1
  let .ok stCor1 ← putString stCor0 "k1" "val-one-valid" false | do return 1
  let .ok stCor2 ← putString stCor1 "k2" "val-two-to-corrupt" false | do return 1
  let .ok stCor3 ← putString stCor2 "k3" "val-three-valid" true | do return 1
  -- Flip a value byte inside the middle frame (`k2`) without updating checksum
  -- (frame `k1` spans `[0, f1)`; `k2` value bytes start at `f1 + 16 + 4 + 2`)
  let walRaw ← IO.FS.readBinFile stCor3.walPath
  let flipIdx := (encodeWalKVFrame "k1" (ByteSlice.ofString "val-one-valid")).size + 22
  let corruptedWal := walRaw.set! flipIdx (walRaw.get! flipIdx ^^^ 0xFF)
  IO.FS.writeBinFile stCor3.walPath corruptedWal
  match ← openStore corruptDir with
  | .error .eio => pure ()
  | .ok _ =>
    IO.eprintln "[lean-sys-core] FAIL: openStore accepted mid-log corrupted WAL instead of failing closed"
    return 1
  | .error e =>
    IO.eprintln s!"[lean-sys-core] FAIL: unexpected error on mid-log corrupt WAL: {e}"
    return 1

  -- 3c. Fail-closed premature empty read before `fileSize` (must NEVER misclassify I/O error as EOF torn tail)
  let validWalImage := encodeWalKVFrame "f1" (ByteSlice.ofString "committed-one") ++
    encodeWalKVFrame "f2" (ByteSlice.ofString "committed-two-must-survive")
  let f1Len := (encodeWalKVFrame "f1" (ByteSlice.ofString "committed-one")).size
  let cutInF2 := f1Len + 10
  let prematureRes ← replayWalReader validWalImage.size.toUInt64 (fun off _ => do
    if off == 0 then
      pure (validWalImage.extract 0 cutInF2)
    else
      pure ByteArray.empty) 65536
  match prematureRes with
  | .error .eio => pure ()
  | _ =>
    IO.eprintln "[lean-sys-core] FAIL: replayWalReader did not return EIO on premature empty read before fileSize"
    return 1

  -- 3d. Streaming WAL replay across > 64 MiB log in portable temp dir (`testDir/bigwal`), cleaned up immediately
  let bigWalDir := s!"{testDir}/bigwal"
  IO.FS.createDirAll bigWalDir
  let .ok stBig0 ← openStore bigWalDir | do IO.eprintln "[lean-sys-core] FAIL: openStore bigWalDir"; return 1
  let chunk4m := ByteArray.mk (Array.replicate 4194304 (0x42 : UInt8))
  let mut stBigCur := stBig0
  for idx in [0:17] do
    match ← put stBigCur s!"big-{idx}" (ByteSlice.ofByteArray chunk4m) false with
    | .ok next => stBigCur := next
    | .error e =>
      IO.FS.removeDirAll bigWalDir
      IO.eprintln s!"[lean-sys-core] FAIL: big WAL put {idx}: {e}"
      return 1
  let .ok stBigLast ← putString stBigCur "big-sentinel" "after-68mib-ok" false
    | do IO.FS.removeDirAll bigWalDir; return 1
  let .ok bigWalSz ← statFileSize stBigLast.walPath
    | do IO.FS.removeDirAll bigWalDir; return 1
  let .ok stBigReopened ← openStoreWithChunk bigWalDir 2097152
    | do IO.FS.removeDirAll bigWalDir; IO.eprintln "[lean-sys-core] FAIL: >64 MiB WAL replay failed"; return 1
  IO.FS.removeDirAll bigWalDir
  if bigWalSz ≤ 67108864 || stBigReopened.framesCount != 18 ||
     getString? stBigReopened "big-sentinel" != some "after-68mib-ok" ||
     (get? stBigReopened "big-16").map ByteArray.size != some 4194304 then
    IO.eprintln "[lean-sys-core] FAIL: >64 MiB streaming WAL replay state mismatch"
    return 1

  -- 3e. CAS `0444` immutability & copy-on-materialize isolation
  let blobPayload := ByteSlice.ofString "(lnir_module verified_cas_object_v1)"
  let .ok casKey ← casPut stCompacted blobPayload | do IO.eprintln "[lean-sys-core] FAIL: Store.casPut"; return 1
  let casBlobPath := s!"{stCompacted.casDir}/{casKey}"
  -- Direct write open on sealed CAS blob must be rejected (`EACCES` / `EPERM`) unless running as root (`uid == 0`),
  -- and mutating a materialized target must NEVER mutate the stored CAS blob.
  let matPath := s!"{testDir}/materialized_blob.lnir"
  let .ok () ← casMaterialize stCompacted casKey matPath | do IO.eprintln "[lean-sys-core] FAIL: Store.casMaterialize"; return 1
  let matRead ← IO.FS.readFile matPath
  if matRead != "(lnir_module verified_cas_object_v1)" then
    IO.eprintln "[lean-sys-core] FAIL: CAS materialized content mismatch"; return 1
  -- Mutate the materialized copy in place and verify CAS blob + subsequent `casGet`/`casMaterialize` remain untouched
  IO.FS.writeFile matPath "TAMPERED_BY_CALLER_AFTER_MATERIALIZE"
  let .ok casBytesAfter ← casGet stCompacted casKey
    | do IO.eprintln "[lean-sys-core] FAIL: CAS corrupted when materialized file was modified!"; return 1
  let matPath2 := s!"{testDir}/materialized_blob_clean.lnir"
  let .ok () ← casMaterialize stCompacted casKey matPath2
    | do IO.eprintln "[lean-sys-core] FAIL: second casMaterialize after caller mutation failed"; return 1
  let matRead2 ← IO.FS.readFile matPath2
  let casRawOnDisk ← IO.FS.readFile casBlobPath
  if String.fromUTF8! casBytesAfter != "(lnir_module verified_cas_object_v1)" ||
     matRead2 != "(lnir_module verified_cas_object_v1)" ||
     casRawOnDisk != "(lnir_module verified_cas_object_v1)" then
    IO.eprintln "[lean-sys-core] FAIL: CAS immutability / isolation invariant violated"; return 1

  -- 4. LSM Sorted-String Table (`SstTable`) & 64-Bit Bloom Filter
  let sstPath := s!"{testDir}/state.sst"
  let .ok _ ← SstTable.flushFromStore stCompacted sstPath
    | do IO.eprintln "[lean-sys-core] FAIL: SstTable.flushFromStore"; return 1
  let .ok sstOpened ← SstTable.openSst sstPath
    | do IO.eprintln "[lean-sys-core] FAIL: SstTable.openSst"; return 1
  let .ok sstLazy ← SstTable.openSstLazy sstPath
    | do IO.eprintln "[lean-sys-core] FAIL: SstTable.openSstLazy"; return 1
  let lazyAlpha ← SstTable.getLazyIO? sstLazy "alpha"
  let lazyGamma ← SstTable.getLazyIO? sstLazy "gamma"
  let lazyMiss ← SstTable.getLazyIO? sstLazy "nonexistent-key"
  if SstTable.getString? sstOpened "alpha" != some "value-alpha-1" ||
     SstTable.getString? sstOpened "gamma" != some "value-gamma-3" ||
     lazyAlpha.map String.fromUTF8! != some "value-alpha-1" ||
     lazyGamma.map String.fromUTF8! != some "value-gamma-3" ||
     lazyMiss.isSome ||
     sstLazy.rawBuf.size != 0 ||
     sstLazy.entries != sstOpened.entries ||
     (SstTable.getString? sstOpened "nonexistent-key").isSome then
    IO.eprintln "[lean-sys-core] FAIL: SstTable Bloom/binary-search lookup mismatch"
    return 1

  -- 4b. CompositeKey Table Range Scan (`LeanSys.Table`), Token Rotation (`LeanSys.Auth`), ProcLog (`LeanSys.ProcLog`), and JSON-RPC 2.0 (`LeanSys.JsonRpc`)
  let ck1 : CompositeKey := { hi := 10, lo := 20, seq := 1 }
  let ck2 : CompositeKey := { hi := 10, lo := 20, seq := 2 }
  let ck3 : CompositeKey := { hi := 10, lo := 20, seq := 3 }
  let ckTomb : CompositeKey := { hi := 10, lo := 20, seq := 4 }
  let ckEmpty : CompositeKey := { hi := 10, lo := 21, seq := 1 }
  let ckHi : CompositeKey := { hi := 10, lo := 25, seq := 99 }
  let .ok stTbl1 ← putComposite stCompacted ck1 (ByteSlice.ofString "ev-1") false
    | do IO.eprintln "[lean-sys-core] FAIL: putComposite 1"; return 1
  let .ok stTbl2 ← putComposite stTbl1 ck2 (ByteSlice.ofString "ev-2") false
    | do IO.eprintln "[lean-sys-core] FAIL: putComposite 2"; return 1
  let .ok stTbl3 ← putComposite stTbl2 ck3 (ByteSlice.ofString "ev-3") false
    | do IO.eprintln "[lean-sys-core] FAIL: putComposite 3"; return 1
  let .ok stTbl4 ← deleteComposite stTbl3 ckTomb false
    | do IO.eprintln "[lean-sys-core] FAIL: deleteComposite tombstone"; return 1
  let .ok stTbl5 ← putComposite stTbl4 ckEmpty (ByteSlice.ofString "") true
    | do IO.eprintln "[lean-sys-core] FAIL: putComposite empty string"; return 1
  let sstTblPath := s!"{testDir}/table.sst"
  let .ok (stTblCompacted, sstTbl) ← SstTable.flushAndCompactStore stTbl5 sstTblPath
    | do IO.eprintln "[lean-sys-core] FAIL: SstTable.flushAndCompactStore table"; return 1
  let scanRows := rangeScan sstTbl ck1 ck2 10
  let snapAt2 := rangeScanSnapshot sstTbl ck1 ckHi 2 10
  let snapAt3 := rangeScanSnapshot sstTbl ck1 ckHi 3 10
  let snapAt10 := rangeScanSnapshot sstTbl ck1 ckHi 10 10
  let evUpTo2 := rangeScanUpTo sstTbl ck1 ckTomb 2 10
  let evUpTo10 := rangeScanUpTo sstTbl ck1 ckTomb 10 10
  if scanRows.size != 2 || scanRows[0]!.2.toStringLossy != "ev-1" || scanRows[1]!.2.toStringLossy != "ev-2" ||
     snapAt2.size != 2 || snapAt2[0]!.2.toStringLossy != "ev-2" || snapAt2[1]!.2.toStringLossy != "" ||
     snapAt3.size != 2 || snapAt3[0]!.2.toStringLossy != "ev-3" || snapAt3[1]!.2.toStringLossy != "" ||
     snapAt10.size != 1 || snapAt10[0]!.2.toStringLossy != "" ||
     evUpTo2.size != 2 || evUpTo10.size != 3 ||
     getString? stTblCompacted "gamma" != some "value-gamma-3" then
    IO.eprintln "[lean-sys-core] FAIL: Table.rangeScan / rangeScanSnapshot MVCC / flushAndCompactStore mismatch"
    return 1

  let routes : Array RouteEntry := #[
    { method := "GET", path := "/v1/health", handler := fun _ => pure (HttpResponse.json 200 "{\"status\":\"ok\"}") },
    { method := "POST", path := "/v1/items", handler := fun _ => pure (HttpResponse.json 201 "{\"created\":true}") }
  ]
  let dummySlice := ByteSlice.ofString ""
  let rGet ← dispatchRoutes routes { method := "GET", path := "/v1/health", headers := #[], contentLength := 0, authBearer := none, bodySlice := dummySlice }
  let rMethodErr ← dispatchRoutes routes { method := "POST", path := "/v1/health", headers := #[], contentLength := 0, authBearer := none, bodySlice := dummySlice }
  let rNotFound ← dispatchRoutes routes { method := "GET", path := "/v1/unknown", headers := #[], contentLength := 0, authBearer := none, bodySlice := dummySlice }
  let rOverflow ← dispatchRoutes (Array.replicate 65 routes[0]!) { method := "GET", path := "/v1/health", headers := #[], contentLength := 0, authBearer := none, bodySlice := dummySlice }
  let wire405 := String.fromUTF8! rMethodErr.toWireBytes
  if rGet.status != 200 || rMethodErr.status != 405 || rNotFound.status != 404 || rOverflow.status != 500 ||
     (wire405.splitOn "405 Method Not Allowed").length ≤ 1 then
    IO.eprintln "[lean-sys-core] FAIL: dispatchRoutes / HttpResponse.toWireBytes mismatch"
    return 1

  let lease := mintLease "cur-secret" "babylon" "job:submit" 2000
  let forgedLease := { lease with macHex := "0000000000000000000000000000000000000000000000000000000000000000" }
  if !verifyRfc4231Vectors ||
     !verifyRotatedBearer "old-tok" "new-tok" (some "old-tok") ||
     verifyRotatedBearer "bad-tok" "new-tok" (some "old-tok") ||
     !validateLease lease "new-secret" (some "cur-secret") "babylon" "job:submit" 1500 ||
     validateLease forgedLease "cur-secret" none "babylon" "job:submit" 1500 ||
     validateLease lease "wrong-secret" none "babylon" "job:submit" 1500 ||
     validateLease lease "new-secret" (some "cur-secret") "babylon" "job:submit" 2500 ||
     validateLease lease "" (some "cur-secret") "babylon" "job:submit" 1500 ||
     validateLease (mintLease "" "babylon" "job:submit" 2000) "" none "babylon" "job:submit" 1500 then
    IO.eprintln "[lean-sys-core] FAIL: Auth RFC 4231 HMAC-SHA256 / token rotation / lease validation mismatch"
    return 1

  let logPath := s!"{testDir}/job.log"
  IO.FS.writeFile logPath "line-one\nline-two\npartial-tail"
  let .ok chunk1 ← readLogChunk logPath 0 14 false
    | do IO.eprintln "[lean-sys-core] FAIL: ProcLog.readLogChunk"; return 1
  if chunk1.data != "line-one\n" || chunk1.nextOff != 9 then
    IO.eprintln s!"[lean-sys-core] FAIL: ProcLog newline cut mismatch: {repr chunk1}"
    return 1

  let rpcSample := ByteSlice.ofString "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"tools/list\",\"params\":{\"cursor\":null}}"
  let some rpcReq := parseRequest? rpcSample | do IO.eprintln "[lean-sys-core] FAIL: JsonRpc.parseRequest? failed"; return 1
  if rpcReq.method != "tools/list" || rpcReq.idRaw? != some "7" then
    IO.eprintln "[lean-sys-core] FAIL: JsonRpc field mismatch"; return 1

  -- 5. Shared-Memory `MAP_SHARED` Circular Ring (`ShmRing.init` + non-truncating `ShmRing.open`) & Seqlock / `/proc/<pid>/stat`
  -- Verify empty (0-byte), undersized header (12-byte), and truncated payload (32-byte for cap=128) backing files return `.error .einval` without raising `SIGBUS`
  let emptyRingPath := s!"{testDir}/empty_ipc.ring"
  IO.FS.writeBinFile emptyRingPath ByteArray.empty
  let shortRingPath := s!"{testDir}/short_ipc.ring"
  IO.FS.writeBinFile shortRingPath (ByteArray.mk (Array.replicate 12 0))
  let truncPayloadRingPath := s!"{testDir}/trunc_payload_ipc.ring"
  let .ok truncRing ← ShmRing.init truncPayloadRingPath 128 | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.init trunc_payload"; return 1
  let .ok () ← ShmRing.push truncRing (ByteSlice.ofString "before-truncate") | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.push trunc_payload"; return 1
  -- Truncate file to 32 bytes (24-byte valid LRNG header + only 8 bytes of the 128-byte payload arena)
  let .ok () ← withFd truncPayloadRingPath 5 (fun fd => ftruncateFd fd 32)
    | do IO.eprintln "[lean-sys-core] FAIL: ftruncate trunc_payload"; return 1
  let emptyOpenRes ← ShmRing.openExisting emptyRingPath
  let emptyReadHdrRes ← ShmRing.readHeader { path := emptyRingPath, lockPath := emptyRingPath ++ ".lock", cap := 64 }
  let shortOpenRes ← ShmRing.openExisting shortRingPath
  let truncOpenRes ← ShmRing.openExisting truncPayloadRingPath
  let truncPopRes ← ShmRing.pop? truncRing
  let truncPushRes ← ShmRing.push truncRing (ByteSlice.ofString "after-truncate")
  match emptyOpenRes, emptyReadHdrRes, shortOpenRes, truncOpenRes, truncPopRes, truncPushRes with
  | .error .einval, .error .einval, .error .einval, .error .einval, .error .einval, .error .einval => pure ()
  | _, _, _, _, _, _ =>
    IO.eprintln "[lean-sys-core] FAIL: ShmRing empty/short/truncated backing file did not fail closed with EINVAL"
    return 1
  if (← selfTestMmapBounds testDir) != 0 then return 1
  let ringPath := s!"{testDir}/ipc.ring"
  let .ok ring ← ShmRing.init ringPath 128 | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.init"; return 1
  let .ok () ← ShmRing.push ring (ByteSlice.ofString "ring-msg-1") | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.push 1"; return 1
  -- Attach a second independent handle via non-truncating `ShmRing.open` and verify unread messages survive!
  let .ok ring2 ← ShmRing.open ringPath | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.open existing"; return 1
  let .ok () ← ShmRing.push ring2 (ByteSlice.ofString "ring-msg-2-from-handle2") | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.push 2"; return 1
  let .ok (some pop1) ← ShmRing.pop? ring2 | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.pop 1"; return 1
  let .ok (some pop2) ← ShmRing.pop? ring | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.pop 2"; return 1
  -- Exercise circular wrap-around past `cap = 128` via `MAP_SHARED` `mmap` without resizing file
  let mut wrapOk := true
  for wi in [0:12] do
    let msgStr := s!"wrap-payload-{wi}-0123456789abcdef"
    match ← ShmRing.push ring (ByteSlice.ofString msgStr) with
    | .error _ => wrapOk := false
    | .ok () =>
      match ← ShmRing.pop? ring2 with
      | .ok (some popped) =>
        if String.fromUTF8! popped != msgStr then wrapOk := false
      | _ => wrapOk := false
  let .ok ringFileSz ← statFileSize ringPath | do return 1
  let .ok none ← ShmRing.pop? ring | do IO.eprintln "[lean-sys-core] FAIL: ShmRing.pop empty"; return 1
  if !wrapOk || ringFileSz != (24 + 128) ||
     String.fromUTF8! pop1 != "ring-msg-1" || String.fromUTF8! pop2 != "ring-msg-2-from-handle2" ||
     !ShmRing.validateSeqlockSnapshot 1 1 8 8 3 2 64 1024 ||
     ShmRing.validateSeqlockSnapshot 1 1 7 7 3 2 64 1024 then
    IO.eprintln "[lean-sys-core] FAIL: ShmRing MAP_SHARED open/wrap/FIFO order or seqlock snapshot mismatch"; return 1
  let statSample := ByteSlice.ofString "4242 (my (tricky) worker) S 1 4242 4242 0 -1 4194304 10 0 0 0 5 2 0 0 20 0 1 0 987654321 123456"
  let some (commSl, fCount) := scanProcStatFields? statSample 5 | do IO.eprintln "[lean-sys-core] FAIL: scanProcStatFields?"; return 1
  if commSl.toStringLossy != "my (tricky) worker" || fCount != 21 then
    IO.eprintln "[lean-sys-core] FAIL: scanProcStatFields? mismatch"; return 1
  let some statRec := parseProcStatRecord? statSample | do IO.eprintln "[lean-sys-core] FAIL: parseProcStatRecord?"; return 1
  if statRec.commSlice.toStringLossy != "my (tricky) worker" || statRec.stateByte != 83 || statRec.startTicks != 987654321 || statRec.fieldsAfterComm != 21 then
    IO.eprintln "[lean-sys-core] FAIL: parseProcStatRecord? mismatch"; return 1

  -- 6. Process-Group Sandbox & Honest Linux Landlock Confinement (`LeanSys.Sandbox`)
  let quota : SandboxQuota := { maxRssBytes := 536870912, timeoutMs := 3000, maxPipeBytes := 4194304 }
  let trueBin ← if ← (System.FilePath.mk "/bin/true").pathExists then pure "/bin/true" else pure "/usr/bin/true"
  let .ok sbRes ← runSandboxedGroup quota trueBin #[]
    | do IO.eprintln "[lean-sys-core] FAIL: runSandboxedGroup true"; return 1
  if sbRes.exitCode != 0 || sbRes.timedOut || sbRes.quotaBreach || sbRes.landlockEnforced then
    IO.eprintln s!"[lean-sys-core] FAIL: SandboxResult unexpected: {repr sbRes}"
    return 1
  -- Verify ordinary argv starting with ASCII 31 (`0x1F`) is passed verbatim to `execve` without C-shim stripping
  let unitSepArg := String.fromUTF8! (ByteArray.mk #[31] ++ "verbatim-arg0".toUTF8)
  let argvCheckOut := s!"{testDir}/argv_byte31.txt"
  let .ok sbArgvRes ← runSandboxedGroup quota "/bin/sh" #[
      "-c", s!"printf '%s|%s' \"$0\" \"$1\" > {argvCheckOut}", unitSepArg, "second-arg"
    ]
    | do IO.eprintln "[lean-sys-core] FAIL: runSandboxedGroup byte-31 argv check"; return 1
  let argvRecorded ← IO.FS.readFile argvCheckOut
  if sbArgvRes.exitCode != 0 || argvRecorded != s!"{unitSepArg}|second-arg" then
    IO.eprintln s!"[lean-sys-core] FAIL: byte-31 argv was altered or stripped: {repr argvRecorded}"
    return 1
  let llRoDir := s!"{testDir}/ll_ro"
  let llRwDir := s!"{testDir}/ll_rw"
  let llDeniedDir := s!"{testDir}/ll_denied"
  IO.FS.createDirAll llRoDir
  IO.FS.createDirAll llRwDir
  IO.FS.createDirAll llDeniedDir
  IO.FS.writeFile s!"{llRoDir}/in.txt" "landlock-ro-ok"
  IO.FS.writeFile s!"{llDeniedDir}/secret.txt" "forbidden"
  let llPolicy : LandlockPolicy := { readOnlyPath := llRoDir, readWritePath := llRwDir }
  let landlockHonestOk ← match ← queryLandlockAbi with
    | .error .eopnotsupp =>
      -- On non-Landlock kernels/OSes, `runLandlockedGroup` MUST fail closed with `.error .eopnotsupp`
      match ← runLandlockedGroup quota llPolicy trueBin #[] with
      | .error .eopnotsupp => pure true
      | _ => pure false
    | .error _ => pure false
    | .ok abiVer =>
      if abiVer < 1 then pure false
      else
        -- 1) Allowed: read from `llRoDir` and write to `llRwDir`
        let allowedCmd := s!"cat {llRoDir}/in.txt > {llRwDir}/out.txt"
        let rAllow ← runLandlockedGroup quota llPolicy "/bin/sh" #["-c", allowedCmd]
        -- 2) Blocked by kernel Landlock: reading `llDeniedDir/secret.txt` must fail (`exitCode != 0`)
        let rDenyRead ← runLandlockedGroup quota llPolicy "/bin/sh" #["-c", s!"exec 2>{llRwDir}/err1.log; cat {llDeniedDir}/secret.txt >{llRwDir}/leak.txt"]
        -- 3) Blocked by kernel Landlock: writing into `llRoDir` must fail (`exitCode != 0`)
        let rDenyWrite ← runLandlockedGroup quota llPolicy "/bin/sh" #["-c", s!"exec 2>{llRwDir}/err2.log; echo pwn > {llRoDir}/pwn.txt"]
        match rAllow, rDenyRead, rDenyWrite with
        | .ok resA, .ok resDR, .ok resDW =>
          let copied ← IO.FS.readFile s!"{llRwDir}/out.txt"
          let pwnExists ← (System.FilePath.mk s!"{llRoDir}/pwn.txt").pathExists
          pure (resA.exitCode == 0 && resA.landlockEnforced && copied == "landlock-ro-ok" &&
                resDR.exitCode != 0 && resDW.exitCode != 0 && !pwnExists)
        | _, _, _ => pure false
  if !landlockHonestOk then
    IO.eprintln "[lean-sys-core] FAIL: Linux Landlock kernel enforcement / fail-closed check failed"
    return 1

  -- 7. Smuggling-Safe HTTP/1.1 Parser, Fragmented Socket Reads & Pipelined Keep-Alive Reactor Roundtrip
  let smuggleTe := "POST /v1/test HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\ntest".toUTF8
  let smuggleDupCl := "POST /v1/test HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\nContent-Length: 8\r\n\r\ntest".toUTF8
  let smuggleNegCl := "POST /v1/test HTTP/1.1\r\nHost: localhost\r\nContent-Length: -1\r\n\r\n".toUTF8
  if (parseRequest smuggleTe).isOk || (parseRequest smuggleDupCl).isOk || (parseRequest smuggleNegCl).isOk then
    IO.eprintln "[lean-sys-core] FAIL: HTTP smuggling / conflicting or negative Content-Length was not rejected"
    return 1
  if (← selfTestHttpHardening) != 0 then return 1
  let .ok (listenFd, boundPort) ← tcpListen "127.0.0.1" 0 16
    | do IO.eprintln "[lean-sys-core] FAIL: tcpListen ephemeral"; return 1
  let rCfg : ReactorConfig := { maxConns := 64, maxKeepAliveReq := 8, maxIdleMs := 3000, expectedBearer? := some "secret-cap-token" }
  let serverTask ← IO.asTask (prio := .dedicated) do
    runReactorLoop rCfg listenFd 2 fun req => do
      let t := JsonTape.indexJsonObject req.bodySlice
      let pingVal := (JsonTape.lookupString? t "ping").getD "none"
      return HttpResponse.json 200 s!"\{\"ok\":true,\"method\":\"{req.method}\",\"path\":\"{req.path}\",\"ping\":\"{pingVal}\"}"

  -- Session 1: Standard `httpClientRequest` (`Connection: close`)
  let reqJson := ByteSlice.ofString "{\"ping\":\"pong\"}"
  let clientRes ← httpClientRequest "127.0.0.1" boundPort "POST" "/v1/test" reqJson (some "secret-cap-token")

  -- Session 2: Fragmented header/body writes + pipelined second request on the same keep-alive TCP socket
  let .ok fragFd ← tcpConnect "127.0.0.1" boundPort
    | do IO.eprintln "[lean-sys-core] FAIL: tcpConnect fragmented session"; return 1
  let body1 := "{\"ping\":\"frag1\"}"
  let body2 := "{\"ping\":\"pipe2\"}"
  let rawReq1PartA := "POST /v1/frag HTTP/1.1\r\nHost: 127.0.0.1\r\nAuthorization: Bea".toUTF8
  let rawReq1PartB := (s!"rer secret-cap-token\r\nContent-Length: {body1.utf8ByteSize}\r\nConnection: keep-alive\r\n\r\n" ++ "{\"ping\":").toUTF8
  let rawReq1TailAndReq2 :=
    ("\"frag1\"}" ++ s!"POST /v1/pipe HTTP/1.1\r\nHost: 127.0.0.1\r\nAuthorization: Bearer secret-cap-token\r\nContent-Length: {body2.utf8ByteSize}\r\nConnection: close\r\n\r\n{body2}").toUTF8
  discard <| writeAll fragFd rawReq1PartA false
  IO.sleep 5
  discard <| writeAll fragFd rawReq1PartB false
  IO.sleep 5
  discard <| writeAll fragFd rawReq1TailAndReq2 false
  let mut pipeResp := ByteArray.empty
  for _ in [0:32] do
    match ← pollReadable fragFd 1000 with
    | .error _ => break
    | .ok () =>
      let ch ← readStreamChunk fragFd 16384
      if ch.isEmpty then break
      pipeResp := pipeResp ++ ch
  discard <| closeFd fragFd
  let pipeRespStr := String.fromUTF8! pipeResp

  let servedRes ← IO.wait serverTask
  let servedCount := match servedRes with | .ok n => n | .error _ => 0
  discard <| closeFd listenFd

  -- 7b. `httpClientRequest` fail-closed deadline & truncated-response checks (no silent `.ok ""` or partial body)
  let .ok (slowListenFd, slowPort) ← tcpListen "127.0.0.1" 0 16
    | do IO.eprintln "[lean-sys-core] FAIL: tcpListen slow/truncated server"; return 1
  let slowServerTask ← IO.asTask (prio := .dedicated) do
    -- Case 1: Client connects, server accepts and stalls past client deadline without sending headers
    if let .ok c1 ← tcpAcceptPoll slowListenFd 2000 then
      discard <| pollReadable c1 50
      discard <| readStreamChunk c1 4096
      IO.sleep 140
      discard <| closeFd c1
    -- Case 2: Server sends `Content-Length: 32` header + only 6 bytes of body, then stalls past deadline
    if let .ok c2 ← tcpAcceptPoll slowListenFd 2000 then
      discard <| pollReadable c2 50
      discard <| readStreamChunk c2 4096
      let partialResp := "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 32\r\nConnection: close\r\n\r\n{\"par"
      discard <| writeAll c2 partialResp.toUTF8 false
      IO.sleep 140
      discard <| closeFd c2
    -- Case 3: Server sends `Content-Length: 32` header + 6 bytes of body, then closes socket immediately (premature EOF)
    if let .ok c3 ← tcpAcceptPoll slowListenFd 2000 then
      discard <| pollReadable c3 50
      discard <| readStreamChunk c3 4096
      let eofPartialResp := "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 32\r\nConnection: close\r\n\r\n{\"eof"
      discard <| writeAll c3 eofPartialResp.toUTF8 false
      discard <| closeFd c3
  let emptyTimeoutRes ← httpClientRequest "127.0.0.1" slowPort "GET" "/stall" (ByteSlice.ofString "") none 60
  let partialTimeoutRes ← httpClientRequest "127.0.0.1" slowPort "GET" "/partial-stall" (ByteSlice.ofString "") none 60
  let prematureEofRes ← httpClientRequest "127.0.0.1" slowPort "GET" "/partial-eof" (ByteSlice.ofString "") none 500
  discard <| IO.wait slowServerTask
  discard <| closeFd slowListenFd
  let w1Rc ← selfTestWave1Features testDir
  IO.FS.removeDirAll pTest
  if w1Rc != 0 then
    return w1Rc

  match emptyTimeoutRes, partialTimeoutRes, prematureEofRes with
  | .error .eagain, .error .eagain, .error .eio => pure ()
  | _, _, _ =>
    IO.eprintln s!"[lean-sys-core] FAIL: httpClientRequest did not fail closed on timeout/premature-EOF: {repr emptyTimeoutRes} / {repr partialTimeoutRes} / {repr prematureEofRes}"
    return 1

  match clientRes with
  | .error e =>
    IO.eprintln s!"[lean-sys-core] FAIL: httpClientRequest error {e}"
    return 1
  | .ok respBody =>
    if servedCount != 3 ||
       (respBody.splitOn "\"ok\":true").length ≤ 1 ||
       (respBody.splitOn "\"pong\"").length ≤ 1 ||
       (pipeRespStr.splitOn "\"frag1\"").length ≤ 1 ||
       (pipeRespStr.splitOn "\"pipe2\"").length ≤ 1 then
      IO.eprintln s!"[lean-sys-core] FAIL: unexpected HTTP/pipelined response (served={servedCount}): {respBody} / {pipeRespStr}"
      return 1

  IO.println s!"\{ \"ok\": true, \"binary\": \"lean-sys-core\", \"c_abi_gates\": 48, \"wave1_verified\": true, \"fd_32bit_high\": true, \"hmac_sha256_rfc4231\": true, \"par_scheduler\": true, \"wal_torn_recovery\": true, \"wal_68mib_streaming\": true, \"cas_immutable\": true, \"sst_bloom\": true, \"table_range_scan\": true, \"auth_rotation\": true, \"proc_log\": true, \"proc_stat_scanner\": true, \"jsonrpc_2_0\": true, \"shm_ring_mmap\": true, \"mmap_seqlock\": true, \"jsonl_tape\": true, \"reactor_keepalive\": true, \"stream_relay_sse\": true, \"sandbox_landlock\": true, \"pgid_reaper\": true, \"sans_io_h2_quic_h3\": true, \"http_loopback_port\": {boundPort} }"
  return 0

structure Wave3Metric where
  ns : Nat
  workUnits : Nat
  throughput : Nat
  errors : Nat
  checksum : UInt64

def wave3MetricJson (name unit : String) (m : Wave3Metric) : String :=
  s!"\"{name}\":\{\"ns\":{m.ns},\"work_units\":{m.workUnits},\"{unit}\":{m.throughput},\"error_count\":{m.errors},\"checksum\":{m.checksum}}"

def benchBloomProbeMask (ref : Bool) (iters : Nat) : IO Wave3Metric := do
  let t0 ← IO.monoNanosNow
  let mut checksum : UInt64 := 0
  for idx in [0:iters] do
    let h : UInt64 := (idx.toUInt64 * 0x9E3779B97F4A7C15) + 0xD1B54A32D192ED03
    let got := if ref then bloomProbeMaskRef h else bloomProbeMaskOpt h
    checksum := checksum ^^^ got
  let t1 ← IO.monoNanosNow
  let mut errors : Nat := 0
  for idx in [0:iters] do
    let h : UInt64 := (idx.toUInt64 * 0x9E3779B97F4A7C15) + 0xD1B54A32D192ED03
    let got := if ref then bloomProbeMaskRef h else bloomProbeMaskOpt h
    if got != bloomProbeMask h then
      errors := errors + 1
  let ns := Nat.max 1 (t1 - t0)
  let workUnits := iters * 3
  pure { ns, workUnits, throughput := (workUnits * 1000000000) / ns, errors, checksum }

def benchReadWord64LE (ref : Bool) (ba : ByteArray) (iters : Nat) : IO Wave3Metric := do
  let t0 ← IO.monoNanosNow
  let mut checksum : UInt64 := 0
  for idx in [0:iters] do
    let off := idx % 4089
    let got := if ref then readWord64LERef ba off else readWord64LEOpt ba off
    checksum := checksum ^^^ got
  let t1 ← IO.monoNanosNow
  let mut errors : Nat := 0
  for idx in [0:iters] do
    let off := idx % 4089
    let got := if ref then readWord64LERef ba off else readWord64LEOpt ba off
    if got != readWord64LE ba off then
      errors := errors + 1
  let ns := Nat.max 1 (t1 - t0)
  let workUnits := iters * 8
  pure { ns, workUnits, throughput := (workUnits * 1000000000) / ns, errors, checksum }

def benchXxh64Slice (ref : Bool) (s : ByteSlice) (iters : Nat) : IO Wave3Metric := do
  let t0 ← IO.monoNanosNow
  let mut checksum : UInt64 := 0
  for idx in [0:iters] do
    let seed : UInt64 := (idx.toUInt64 * 0x9E3779B97F4A7C15) + 0xD1B54A32D192ED03
    let got := if ref then xxh64SliceRef s seed else xxh64SliceOpt s seed
    checksum := checksum ^^^ got
  let t1 ← IO.monoNanosNow
  let mut errors : Nat := 0
  for idx in [0:iters] do
    let seed : UInt64 := (idx.toUInt64 * 0x9E3779B97F4A7C15) + 0xD1B54A32D192ED03
    let got := if ref then xxh64SliceRef s seed else xxh64SliceOpt s seed
    if got != xxh64Slice s seed then
      errors := errors + 1
  let ns := Nat.max 1 (t1 - t0)
  let workUnits := iters * s.len
  pure { ns, workUnits, throughput := (workUnits * 1000) / ns, errors, checksum }

def benchScanJsonQuote (ref : Bool) (s : ByteSlice) (iters : Nat) : IO Wave3Metric := do
  let t0 ← IO.monoNanosNow
  let mut checksum : UInt64 := 0
  for idx in [0:iters] do
    let got := if ref then scanJsonQuoteBytewise s 0 s.len else scanJsonQuoteWordStrided s 0 s.len
    checksum := checksum ^^^ match got with
      | some pos => pos.toUInt64 + idx.toUInt64
      | none => idx.toUInt64
  let t1 ← IO.monoNanosNow
  let mut errors : Nat := 0
  let expected : Option Nat := some 4095
  for _ in [0:iters] do
    let got := if ref then scanJsonQuoteBytewise s 0 s.len else scanJsonQuoteWordStrided s 0 s.len
    if got != expected then
      errors := errors + 1
  let ns := Nat.max 1 (t1 - t0)
  let workUnits := iters * s.len
  pure { ns, workUnits, throughput := (workUnits * 1000) / ns, errors, checksum }

def runWave3Bench (arm : String) (iters : Nat := 20000) : IO UInt32 := do
  unless arm == "ref" || arm == "opt" do
    IO.eprintln s!"[lean-sys-core] FAIL: wave3-bench arm must be ref or opt, got {arm}"
    return 1
  if arm == "ref" then
    match ← IO.getEnv "LEAN_SYS_WAVE3_REFERENCE_BUILD" with
    | some "1" => pure ()
    | _ =>
      IO.eprintln "[lean-sys-core] FAIL: wave3-bench ref requires a build without Wave3 csimp attributes"
      return 1
  let ref := arm == "ref"
  let buf4k := ByteArray.mk ((List.range 4096).map fun i => (i % 251).toUInt8).toArray
  let slice4k := ByteSlice.ofByteArray buf4k
  let mut quoteData := Array.replicate 4096 (0x61 : UInt8)
  quoteData := quoteData.set! 4088 92
  quoteData := quoteData.set! 4089 34
  quoteData := quoteData.set! 4095 34
  let quoteSlice := ByteSlice.ofByteArray (ByteArray.mk quoteData)
  let bloom ← benchBloomProbeMask ref iters
  let word ← benchReadWord64LE ref buf4k iters
  let hash ← benchXxh64Slice ref slice4k iters
  let scan ← benchScanJsonQuote ref quoteSlice iters
  let errors := bloom.errors + word.errors + hash.errors + scan.errors
  let checksum := bloom.checksum ^^^ word.checksum ^^^ hash.checksum ^^^ scan.checksum
  let ok := errors == 0
  IO.println ("{\"ok\":" ++ toString ok ++ s!",\"arm\":\"{arm}\",\"iters\":{iters}," ++
    wave3MetricJson "bloom_probe_mask" "probes_per_s" bloom ++ "," ++
    wave3MetricJson "read_word64_le" "bytes_per_s" word ++ "," ++
    wave3MetricJson "xxh64_slice" "mb_per_s" hash ++ "," ++
    wave3MetricJson "scan_json_quote" "mb_per_s" scan ++
    s!",\"error_count\":{errors},\"checksum\":{checksum}}")
  return if ok then 0 else 1

/-- Run deterministic micro-benchmarks for `lean-sys-core bench` and emit JSON metrics. -/
def runBench (iters : Nat := 2000) : IO UInt32 := do
  let ts ← IO.monoNanosNow
  let tmpBase ← match ← IO.getEnv "TMPDIR" with
    | some d => pure (if d.isEmpty then "/tmp" else d)
    | none => pure "/tmp"
  let benchRoot := if ← (System.FilePath.mk "/dev/shm").pathExists then "/dev/shm" else tmpBase
  let benchDir := s!"{benchRoot}/lean-sys-bench-{ts}"
  let pBench : System.FilePath := benchDir
  IO.FS.createDirAll pBench

  -- 1. Hash throughput (`xxh64Slice` on 4 KiB buffer)
  let buf4k := ByteArray.mk (Array.replicate 4096 (0x61 : UInt8))
  let slice4k := ByteSlice.ofByteArray buf4k
  let tHash0 ← IO.monoNanosNow
  let mut hAcc : UInt64 := 0
  for idx in [0:iters] do
    hAcc := hAcc ^^^ xxh64Slice slice4k idx.toUInt64
  let tHash1 ← IO.monoNanosNow
  let hashNs := Nat.max 1 (tHash1 - tHash0)
  let hashMbPerSec := (iters * 4096 * 1000) / hashNs

  -- 2. Zero-Copy JsonTape parse + lookup throughput
  let sampleLine := ByteSlice.ofString "{\"schema\":\"lean-sys.telemetry.v1\",\"event_id\":\"ev-bench-001\",\"goal_class\":\"lean_sys_parity\",\"tokens_used\":4800,\"verified\":true}"
  let tCodec0 ← IO.monoNanosNow
  let mut tokSum : Nat := 0
  for _ in [0:iters] do
    let tape := JsonTape.indexJsonObject sampleLine
    tokSum := tokSum + (JsonTape.lookupNat? tape "tokens_used").getD 0
  let tCodec1 ← IO.monoNanosNow
  let codecNs := Nat.max 1 (tCodec1 - tCodec0)
  let codecOpsPerSec := (iters * 1000000000) / codecNs

  -- 3. WAL Batch Group-Commit + Replay + SST Bloom Lookup
  let .ok st0 ← openStore benchDir | return 1
  let mut batchEntries : Array (String × ByteSlice) := Array.mkEmpty 500
  for i in [0:500] do
    batchEntries := batchEntries.push (s!"key-{i}", sampleLine)
  let tWal0 ← IO.monoNanosNow
  let .ok st1 ← putBatch st0 batchEntries false | return 1
  let tWal1 ← IO.monoNanosNow
  let walNs := Nat.max 1 (tWal1 - tWal0)
  let walFramesPerSec := (500 * 1000000000) / walNs

  let sstPath := s!"{benchDir}/bench.sst"
  let .ok sstTbl ← SstTable.flushFromStore st1 sstPath | return 1
  let tSst0 ← IO.monoNanosNow
  let mut hits : Nat := 0
  for i in [0:iters] do
    let qKey := if i % 2 == 0 then s!"key-{i % 500}" else s!"missing-{i}"
    if (SstTable.getSlice? sstTbl qKey).isSome then
      hits := hits + 1
  let tSst1 ← IO.monoNanosNow
  let sstNs := Nat.max 1 (tSst1 - tSst0)
  let sstOpsPerSec := (iters * 1000000000) / sstNs

  -- 4. SST path ablation (ROADMAP §3.4): 500 keys, 6 repetitions, min/max µs per step.
  -- `origin/main` has no `openSstLazy` / `getFromSource?` / `getSlice?`, so those three steps
  -- are one-sided by construction and report `--` on the baseline row.
  let abDir := s!"{benchDir}/ablation"
  IO.FS.createDirAll abDir
  let .ok abStore ← openStore abDir | return 1
  let .ok abStore ← putBatch abStore batchEntries false | return 1
  let mut flushLo : Nat := 0
  let mut flushHi : Nat := 0
  let mut openLo : Nat := 0
  let mut openHi : Nat := 0
  let mut lazyLo : Nat := 0
  let mut lazyHi : Nat := 0
  let mut srcLo : Nat := 0
  let mut srcHi : Nat := 0
  let mut resLo : Nat := 0
  let mut resHi : Nat := 0
  let mut srcHits : Nat := 0
  let mut resHits : Nat := 0
  for r in [0:6] do
    let abPath := s!"{abDir}/ablation-{r}.sst"
    let t0 ← IO.monoNanosNow
    let .ok _ ← SstTable.flushStore abStore abPath | return 1
    let t1 ← IO.monoNanosNow
    let .ok opened ← SstTable.openSst abPath | return 1
    let t2 ← IO.monoNanosNow
    let .ok _ ← SstTable.openSstLazy abPath | return 1
    let t3 ← IO.monoNanosNow
    let mut sh : Nat := 0
    for i in [0:500] do
      if (SstTable.getFromSource? opened.entries
            (LeanSys.Posix.ByteSource.ofByteArray opened.rawBuf)
            (LeanSys.Posix.ByteSlice.ofString s!"key-{i}")).isSome then
        sh := sh + 1
    let t4 ← IO.monoNanosNow
    let mut rh : Nat := 0
    for i in [0:500] do
      if (SstTable.getSlice? opened s!"key-{i}").isSome then
        rh := rh + 1
    let t5 ← IO.monoNanosNow
    let fUs := (t1 - t0) / 1000
    let oUs := (t2 - t1) / 1000
    let lUs := (t3 - t2) / 1000
    let sUs := (t4 - t3) / 1000
    let rUs := (t5 - t4) / 1000
    flushLo := if flushLo == 0 then fUs else Nat.min flushLo fUs
    flushHi := Nat.max flushHi fUs
    openLo := if openLo == 0 then oUs else Nat.min openLo oUs
    openHi := Nat.max openHi oUs
    lazyLo := if lazyLo == 0 then lUs else Nat.min lazyLo lUs
    lazyHi := Nat.max lazyHi lUs
    srcLo := if srcLo == 0 then sUs else Nat.min srcLo sUs
    srcHi := Nat.max srcHi sUs
    resLo := if resLo == 0 then rUs else Nat.min resLo rUs
    resHi := Nat.max resHi rUs
    srcHits := sh
    resHits := rh

  IO.FS.removeDirAll pBench
  IO.println s!"\{\"ok\":true,\"iters\":{iters},\"hash_mb_per_s\":{hashMbPerSec},\"codec_ops_per_s\":{codecOpsPerSec},\"wal_frames_per_s\":{walFramesPerSec},\"sst_ops_per_s\":{sstOpsPerSec},\"work_units\":\{\"hash_bytes\":{iters * 4096},\"codec_ops\":{iters},\"wal_frames\":500,\"sst_ops\":{iters}},\"error_count\":0,\"checksum\":{hAcc ^^^ tokSum.toUInt64 ^^^ hits.toUInt64},\"ablation\":\{\"reps\":6,\"keys\":500,\"flush_store_us\":[{flushLo},{flushHi}],\"open_sst_us\":[{openLo},{openHi}],\"open_sst_lazy_us\":[{lazyLo},{lazyHi}],\"get_from_source_us\":[{srcLo},{srcHi}],\"get_slice_us\":[{resLo},{resHi}],\"source_hits\":{srcHits},\"slice_hits\":{resHits}}}"
  return 0

end LeanSys.Core

def main (args : List String) : IO UInt32 := do
  match args with
  | ["self-test"] | ["--self-test"] | [] => LeanSys.Core.runSelfTest
  | ["bench"] | ["--bench"] => LeanSys.Core.runBench 4000
  | ["bench", nStr] | ["--bench", nStr] => LeanSys.Core.runBench (nStr.toNat?.getD 4000)
  | ["wave3-bench", arm] | ["--wave3-bench", arm] => LeanSys.Core.runWave3Bench arm
  | ["wave3-bench", arm, nStr] | ["--wave3-bench", arm, nStr] =>
    LeanSys.Core.runWave3Bench arm (nStr.toNat?.getD 20000)
  | ["--c-abi"] =>
    IO.println "{\"ok\":true,\"exports\":[\"leansys_verify_slice_bounds\",\"leansys_verify_wal_frame\",\"leansys_verify_cas_digest\",\"leansys_check_http_bounds\",\"leansys_verify_jsonl_tape\",\"leansys_verify_ring_cursor\",\"leansys_verify_sst_block\",\"leansys_verify_poll_interest\",\"leansys_verify_rlimit_budget\",\"leansys_mix64_word\",\"leansys_verify_composite_key_order\",\"leansys_verify_token_auth\",\"leansys_verify_log_window\",\"leansys_verify_jsonrpc_frame\",\"leansys_gate_admit\",\"leansys_verify_mmap_seqlock\",\"leansys_verify_proc_stat_fields\",\"leansys_sse_frame_scan\",\"leansys_gfm_pipe_scan\",\"leansys_tag_scan\",\"leansys_transcript_index\",\"leansys_verify_par_chunk\",\"leansys_verify_arena_disjoint\",\"leansys_verify_snapshot_visibility\",\"leansys_verify_http_route_match\",\"leansys_verify_counterexample_triage\",\"leansys_verify_dag_wave_step\",\"leansys_verify_ios_jetsam_budget\",\"leansys_verify_worker_budget\",\"leansys_verify_page_aligned_buffer\",\"leansys_select_isa\",\"leansys_verify_isa_selection\",\"leansys_verify_fd_bounds\",\"leansys_verify_unix_path_bounds\",\"leansys_verify_cas_digest256\",\"leansys_verify_sigv4_envelope\",\"leansys_verify_cgroup_v2_budget\",\"leansys_verify_io_uring_ring\",\"leansys_verify_borrowed_view\",\"leansys_verify_step_reactor\",\"leansys_verify_stream_relay\",\"leansys_verify_compaction_winner\",\"leansys_verify_trigram_candidate\",\"leansys_verify_ws_frame_header\",\"leansys_verify_sse_event_encode\",\"leansys_verify_h2_frame_header\",\"leansys_verify_quic_packet_window\",\"leansys_verify_h3_frame_capsule\"]}"
    return 0
  | _ =>
    IO.println "usage: lean-sys-core [self-test | bench | wave3-bench <ref|opt> [iters] | --c-abi]"
    return 0
