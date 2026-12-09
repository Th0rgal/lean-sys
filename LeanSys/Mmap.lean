/-
  LeanSys.Mmap: True `MAP_SHARED` (`mmap(2)`) Shared-Memory (`/dev/shm`) Circular Ring Buffer
  (`0 import Lean`, `0 sorryAx`)
  - 24-byte shared ring header (`magic = 0x4C524E47 "LRNG"`, `cap : UInt32`, `head : UInt64`, `tail : UInt64`)
  - `ShmRing.init` creates, `ftruncate`s (`24 + effCap`), and writes header via `MAP_SHARED` `mmap`
  - `ShmRing.open` attaches to an existing shared ring (`wr = 5` `O_RDWR`, no `O_TRUNC` / no `O_CREAT`)
    and validates `LRNG` magic, capacity, and cursor invariants without clobbering existing messages
  - Every `push` and `pop?` mutates the circular ring in place via `MAP_SHARED` `mmap` (`mmapReadShared` /
    `mmapWriteShared`), gated by `LeanSys.Spec.verifyRingCursor` (`leansys_verify_ring_cursor`) under `withDirLock`
-/
import LeanSys.Spec
import LeanSys.Posix
import LeanSys.Store
import Std.Sync.Mutex

namespace LeanSys.Mmap

open LeanSys.Spec
open LeanSys.Posix
open LeanSys.Store

/-- Canonical Shared-Memory Ring Magic `0x4C524E47` (`"LRNG"`). -/
@[inline] def ringMagic : UInt32 := 0x4C524E47

/-- Shared-memory circular ring handle backed by `MAP_SHARED` `mmap(2)` on `/dev/shm` (or tmpfs). -/
structure ShmRing where
  path     : String
  lockPath : String
  cap      : UInt32

namespace ShmRing

/-- Encode a 24-byte ring header (`magic`, `cap`, `head`, `tail`). -/
def encodeHeader (cap : UInt32) (head tail : UInt64) : ByteArray :=
  let b := ByteArray.emptyWithCapacity 24
  let b := pushUInt32LE b ringMagic
  let b := pushUInt32LE b cap
  let b := pushUInt64LE b head
  pushUInt64LE b tail

/-- Write `data` into the circular ring payload arena `[24 .. 24 + cap)` at monotonic cursor `cursor`,
    wrapping cleanly around `cap` via at most two `MAP_SHARED` `mmap` writes. -/
private def writeCircularShared (fd : Fd) (cap : Nat) (cursor : UInt64) (data : ByteArray) : IO (SysResult Unit) := do
  if data.isEmpty then
    return .ok ()
  match ← fstatSize fd with
  | .error e => return .error e
  | .ok fsz =>
    if cap.toUInt64.toNat != cap || verifySliceBounds 24 cap.toUInt64 fsz != 1 then
      return .error .einval
    let pos := (cursor.toNat) % cap
    let firstLen := Nat.min data.size (cap - pos)
    let firstChunk := if firstLen == data.size then data else data.extract 0 firstLen
    match ← mmapWriteShared fd (24 + pos) firstChunk with
    | .error e => return .error e
    | .ok _ =>
      if firstLen == data.size then
        return .ok ()
      let secondChunk := data.extract firstLen data.size
      match ← mmapWriteShared fd 24 secondChunk with
      | .error e => return .error e
      | .ok _ => return .ok ()

/-- Read `len` bytes from the circular ring payload arena `[24 .. 24 + cap)` at monotonic cursor `cursor`,
    wrapping cleanly around `cap` via at most two `MAP_SHARED` `mmap` reads. -/
private def readCircularShared (fd : Fd) (cap : Nat) (cursor : UInt64) (len : Nat) : IO (SysResult ByteArray) := do
  if len == 0 then
    return .ok ByteArray.empty
  match ← fstatSize fd with
  | .error e => return .error e
  | .ok fsz =>
    if cap.toUInt64.toNat != cap || verifySliceBounds 24 cap.toUInt64 fsz != 1 then
      return .error .einval
    let pos := (cursor.toNat) % cap
    let firstLen := Nat.min len (cap - pos)
    let firstChunk ← mmapReadShared fd (24 + pos) firstLen
    if firstChunk.size != firstLen then
      return .error .eio
    if firstLen == len then
      return .ok firstChunk
    let remLen := len - firstLen
    let secondChunk ← mmapReadShared fd 24 remLen
    if secondChunk.size != remLen then
      return .error .eio
    return .ok (firstChunk ++ secondChunk)

/-- Read and validate the 24-byte `MAP_SHARED` ring header from an already-open `fd`.
    Validates backing-file extent (`fsz >= 24` before mapping header, and `fsz >= 24 + cap` before payload)
    so empty or truncated backing files fail closed with `.error .einval` without raising `SIGBUS`. -/
private def readHeaderFd (fd : Fd) : IO (SysResult (UInt32 × UInt64 × UInt64)) := do
  match ← fstatSize fd with
  | .error e => pure (.error e)
  | .ok fsz =>
    if verifySliceBounds 0 24 fsz != 1 then
      pure (.error .einval)
    else
      let hdr ← mmapReadShared fd 0 24
      if hdr.size < 24 then
        pure (.error .eio)
      else
        let magic := readUInt32LE hdr 0
        let cap := readUInt32LE hdr 4
        let head := readUInt64LE hdr 8
        let tail := readUInt64LE hdr 16
        if magic != ringMagic || cap < 64 || verifySliceBounds 24 cap.toUInt64 fsz != 1 then
          pure (.error .einval)
        else if verifyRingCursor head tail cap.toUInt64 0 != 1 then
          pure (.error .einval)
        else
          pure (.ok (cap, head, tail))

/-- Read `(magic, cap, head, tail)` from `r.path` via `MAP_SHARED` `mmap(2)`. -/
def readHeader (r : ShmRing) : IO (SysResult (UInt32 × UInt64 × UInt64)) :=
  withFd r.path 0 readHeaderFd

/-- Initialize a fresh `ShmRing` at `path` with data capacity `cap` bytes (rounded up to `>= 64`):
    truncates/resizes backing file to `24 + effCap` via `ftruncate` and writes the `LRNG` header via `MAP_SHARED` `mmap`. -/
def init (path : String) (cap : UInt32 := 65536) : IO (SysResult ShmRing) := do
  let effCap : UInt32 := if cap < 64 then 64 else cap
  let lockPath := path ++ ".lock"
  let hdr := encodeHeader effCap 0 0
  withDirLock lockPath false fun _ => do
    match ← withFd path 4 (fun fd => do
      match ← ftruncateFd fd (24 + effCap.toNat) with
      | .error e => pure (.error e)
      | .ok () =>
        match ← mmapWriteShared fd 0 hdr with
        | .error e => pure (.error e)
        | .ok _ => pure (.ok ())) with
    | .error e => pure (.error e)
    | .ok () => pure (.ok { path := path, lockPath := lockPath, cap := effCap })

/-- Attach to an existing `ShmRing` at `path` without truncating or resetting unread messages (`wr = 5` `O_RDWR`).
    Validates `LRNG` magic, backing file size (`>= 24 + cap`), and `verifyRingCursor` invariant. -/
def «open» (path : String) : IO (SysResult ShmRing) := do
  let lockPath := path ++ ".lock"
  withDirLock lockPath false fun _ => do
    match ← withFd path 5 readHeaderFd with
    | .error e => pure (.error e)
    | .ok (cap, _, _) =>
      pure (.ok { path := path, lockPath := lockPath, cap := cap })

/-- Alias for `ShmRing.open` for callers avoiding French-quote identifiers. -/
@[inline]
def openExisting (path : String) : IO (SysResult ShmRing) :=
  «open» path

/-- Push a `ByteSlice` message into `ShmRing` via in-place `MAP_SHARED` `mmap` writes (no file truncation),
    gated by `leansys_verify_ring_cursor` under `withDirLock`. -/
def push (r : ShmRing) (msg : ByteSlice) : IO (SysResult Unit) := do
  let frameLen : UInt64 := (4 + msg.len).toUInt64
  withDirLock r.lockPath false fun _ => do
    withFd r.path 5 fun fd => do
      match ← readHeaderFd fd with
      | .error e => pure (.error e)
      | .ok (cap, head, tail) =>
        if verifyRingCursor head tail cap.toUInt64 frameLen != 1 then
          pure (.error .enospc)
        else
          let mut frame := ByteArray.emptyWithCapacity (4 + msg.len)
          frame := pushUInt32LE frame msg.len.toUInt32
          if msg.len > 0 then
            frame := msg.ba.copySlice msg.off frame 4 msg.len false
          match ← writeCircularShared fd cap.toNat head frame with
          | .error e => pure (.error e)
          | .ok () =>
            let newHead := head + frameLen
            match ← mmapWriteShared fd 0 (encodeHeader cap newHead tail) with
            | .error e => pure (.error e)
            | .ok _ => pure (.ok ())

/-- Pop the oldest message from `ShmRing` via `MAP_SHARED` `mmap` reads and in-place tail cursor update (`none` if empty). -/
def pop? (r : ShmRing) : IO (SysResult (Option ByteArray)) := do
  withDirLock r.lockPath false fun _ => do
    withFd r.path 5 fun fd => do
      match ← readHeaderFd fd with
      | .error e => pure (.error e)
      | .ok (cap, head, tail) =>
        if head == tail then
          pure (.ok none)
        else if verifyRingCursor head tail cap.toUInt64 0 != 1 then
          pure (.error .einval)
        else
          let unreadLen := (head - tail).toNat
          if unreadLen < 4 then
            pure (.error .eio)
          else
            match ← readCircularShared fd cap.toNat tail 4 with
            | .error e => pure (.error e)
            | .ok lenBytes =>
              let msgLen := (readUInt32LE lenBytes 0).toNat
              let frameLen := 4 + msgLen
              if frameLen > unreadLen then
                pure (.error .eio)
              else
                let newTail := tail + frameLen.toUInt64
                if verifyRingCursor head newTail cap.toUInt64 0 != 1 then
                  pure (.error .einval)
                else
                  match ← readCircularShared fd cap.toNat (tail + 4) msgLen with
                  | .error e => pure (.error e)
                  | .ok payload =>
                    match ← mmapWriteShared fd 0 (encodeHeader cap head newTail) with
                    | .error e => pure (.error e)
                    | .ok _ => pure (.ok (some payload))

/-- Pure frame plan shared by `withPopSlice`: the tail cursor after consuming the `4 + msgLen`
    frame that starts at `tail`, or `none` when the frame is not fully unread or the advanced
    cursor fails `leansys_verify_ring_cursor`. This is the only place `withPopSlice` decides
    whether a frame is consumed, so `popFrameTail?_eq` pins its tail handling. -/
def popFrameTail? (head tail cap : UInt64) (msgLen : Nat) : Option UInt64 :=
  if 4 + msgLen > (head - tail).toNat then none
  else if verifyRingCursor head (tail + (4 + msgLen).toUInt64) cap 0 = 1 then
    some (tail + (4 + msgLen).toUInt64)
  else none

/-- Pop one message and hand the payload bytes to `k` as `⟨buf, 0, len⟩`. The tail advances
    exactly like `pop?`, and a payload that wraps the ring is read through the same two-read
    `readCircularShared` path `pop?` uses, so `withPopSlice` can never report an empty ring
    while a frame is still unread.
    `ByteSlice` is `ByteArray`-backed, so the payload is one `mmapReadShared` copy of the frame
    bytes: a genuinely zero-copy ring pop needs `MmapRegion.withPayloadView` / `BorrowedSlice`
    and belongs to the Wave 2 C budget (Wave 1 adds `0` C LOC). -/
def withPopSlice {α : Type} (r : ShmRing) (k : ByteSlice → IO α) :
    IO (SysResult (Option α)) := do
  withDirLock r.lockPath false fun _ => do
    withFd r.path 5 fun fd => do
      match ← readHeaderFd fd with
      | .error e => pure (.error e)
      | .ok (cap, head, tail) =>
        if head == tail then
          pure (.ok none)
        else if verifyRingCursor head tail cap.toUInt64 0 != 1 then
          pure (.error .einval)
        else
          let unreadLen := (head - tail).toNat
          if unreadLen < 4 then
            pure (.error .eio)
          else
            match ← readCircularShared fd cap.toNat tail 4 with
            | .error e => pure (.error e)
            | .ok lenBytes =>
              let msgLen := (readUInt32LE lenBytes 0).toNat
              match popFrameTail? head tail cap.toUInt64 msgLen with
              | none => pure (.error .eio)
              | some newTail =>
                match ← readCircularShared fd cap.toNat (tail + 4) msgLen with
                | .error e => pure (.error e)
                | .ok payload =>
                  match ← mmapWriteShared fd 0 (encodeHeader cap head newTail) with
                  | .error e => pure (.error e)
                  | .ok _ =>
                    let v ← k { ba := payload, off := 0, len := payload.size }
                    pure (.ok (some v))

/-- `popFrameTail?` accepts exactly when the whole `4 + msgLen` frame is unread and the advanced
    cursor still passes `leansys_verify_ring_cursor`; the accepted cursor is always
    `tail + 4 + msgLen`. `withPopSlice` never advances the tail on any other path, and never
    reports `.ok none` for a non-empty ring. -/
theorem popFrameTail?_eq (head tail cap : UInt64) (msgLen : Nat) (n : UInt64) :
    popFrameTail? head tail cap msgLen = some n ↔
      4 + msgLen ≤ (head - tail).toNat ∧ n = tail + (4 + msgLen).toUInt64 ∧
        verifyRingCursor head n cap 0 = 1 := by
  unfold popFrameTail?
  by_cases hframe : 4 + msgLen > (head - tail).toNat
  · simp only [hframe, ↓reduceIte, reduceCtorEq, false_iff]
    omega
  · simp only [hframe, ↓reduceIte]
    by_cases hcur : verifyRingCursor head (tail + (4 + msgLen).toUInt64) cap 0 = 1
    · simp only [hcur, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h
        exact ⟨by omega, h.symm, by rw [← h]; exact hcur⟩
      · rintro ⟨_, h, _⟩
        exact h.symm
    · simp only [hcur, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨_, hn, hc⟩
      rw [hn] at hc
      exact hcur hc

/-- Validate a shared-memory seqlock snapshot read across process restarts via `leansys_verify_mmap_seqlock`. -/
@[inline]
def validateSeqlockSnapshot (schemaVersion expectedVersion : UInt32)
    (seqBefore seqAfter writerEpoch minEpoch payloadLen ringCap : UInt64) : Bool :=
  verifyMmapSeqlock mmapSeqlockMagic schemaVersion expectedVersion
    seqBefore seqAfter writerEpoch minEpoch payloadLen ringCap == 1

end ShmRing


/-! ## Persistent Zero-Syscall-Per-Message `MAP_SHARED` Seqlock Ring (`MmapArena`) & Linux `io_uring` -/

/-- Persistent `MAP_SHARED` SPSC ring & seqlock arena mapped once in memory (`0` `open`/`flock`/`munmap` per message).
    40-byte header layout:
    - `[0..4)`: `mmapSeqlockMagic` (`0x4C534D4D` `"LSMM"`)
    - `[4..8)`: `schemaVersion : UInt32` (`1`)
    - `[8..16)`: `seq : UInt64` (even when quiescent, odd during writer update)
    - `[16..24)`: `writerEpoch : UInt64`
    - `[24..32)`: `head : UInt64`
    - `[32..40)`: `tail : UInt64`
    - `[40..40+cap)`: circular payload ring -/
structure MmapArena where
  private mk ::
  path           : String
  private region : MmapRegion
  cap            : UInt32
  schemaVersion  : UInt32 := 1
  writerEpoch    : UInt64 := 1
  deriving Repr

namespace MmapArena

@[inline] def headerBytes : Nat := 40

private def encodeSeqlockHeader (ver : UInt32) (seq epoch head tail : UInt64) : ByteArray :=
  let b := ByteArray.emptyWithCapacity 40
  let b := pushUInt32LE b mmapSeqlockMagic
  let b := pushUInt32LE b ver
  let b := pushUInt64LE b seq
  let b := pushUInt64LE b epoch
  let b := pushUInt64LE b head
  pushUInt64LE b tail

@[inline]
private def readU32View (v : BorrowedSlice) (off : Nat) : UInt32 :=
  (v.getWord64LE off &&& 0xFFFFFFFF).toUInt32

/-- Create and map a persistent `MAP_SHARED` `MmapArena` of ring capacity `capBytes` (`>= 64`). -/
def create (path : String) (capBytes : UInt32 := 65536) (epoch : UInt64 := 1) : IO (SysResult MmapArena) := do
  let effCap : UInt32 := if capBytes < 64 then 64 else capBytes
  let totalBytes := headerBytes + effCap.toNat
  withFd path 4 fun fd => do
    match ← ftruncateFd fd totalBytes with
    | .error e => pure (.error e)
    | .ok () =>
      match ← mmapMapShared fd totalBytes 0 false with
      | .error e => pure (.error e)
      | .ok reg =>
        let hdr := encodeSeqlockHeader 1 0 epoch 0 0
        match ← mmapRegionWrite reg 0 hdr with
        | .error e =>
          discard <| mmapUnmap reg
          pure (.error e)
        | .ok _ =>
          pure (.ok { path := path, region := reg, cap := effCap, schemaVersion := 1, writerEpoch := epoch })

/-- Attach to an existing `MmapArena` file and map it persistently (`MAP_SHARED`) without truncating. -/
def attach (path : String) (minEpoch : UInt64 := 0) : IO (SysResult MmapArena) := do
  withFd path 5 fun fd => do
    match ← fstatSize fd with
    | .error e => pure (.error e)
    | .ok sz =>
      if sz.toNat < headerBytes + 64 then
        return .error .einval
      let capNat := sz.toNat - headerBytes
      match ← mmapMapShared fd sz.toNat 0 false with
      | .error e => pure (.error e)
      | .ok reg =>
        let .ok magic ← mmapAtomicLoadU32 reg 0 | do discard <| mmapUnmap reg; return .error .einval
        let .ok ver   ← mmapAtomicLoadU32 reg 4 | do discard <| mmapUnmap reg; return .error .einval
        let .ok seq1  ← mmapAtomicLoadU64 reg 8 | do discard <| mmapUnmap reg; return .error .einval
        let .ok epoch ← mmapAtomicLoadU64 reg 16 | do discard <| mmapUnmap reg; return .error .einval
        let .ok head  ← mmapAtomicLoadU64 reg 24 | do discard <| mmapUnmap reg; return .error .einval
        let .ok tail  ← mmapAtomicLoadU64 reg 32 | do discard <| mmapUnmap reg; return .error .einval
        let .ok seq2  ← mmapAtomicLoadU64 reg 8 | do discard <| mmapUnmap reg; return .error .einval
        if head < tail || magic != mmapSeqlockMagic ||
           verifyMmapSeqlock magic ver 1 seq1 seq2 epoch minEpoch (head - tail) capNat.toUInt64 != 1 then
          discard <| mmapUnmap reg
          return .error .einval
        pure (.ok { path := path, region := reg, cap := capNat.toUInt32, schemaVersion := ver, writerEpoch := epoch })

/-- Close and `munmap` the persistent `MmapArena`. -/
def close (arena : MmapArena) : IO (SysResult Unit) :=
  mmapUnmap arena.region

/-- Scoped zero-copy pure query over the payload region `[40, 40 + cap)` while `arena` remains mapped. -/
@[inline]
def withPayloadView {α : Type} [ViewSafeRet α] (arena : MmapArena) (k : BorrowedSlice → α) : IO (SysResult α) :=
  arena.region.withView headerBytes arena.cap.toNat k

private def writeRingBytes (reg : MmapRegion) (cap : Nat) (cursor : UInt64) (data : ByteArray) : IO (SysResult Unit) := do
  if data.isEmpty then return .ok ()
  let pos := cursor.toNat % cap
  let firstLen := Nat.min data.size (cap - pos)
  let firstChunk := if firstLen == data.size then data else data.extract 0 firstLen
  match ← mmapRegionWrite reg (headerBytes + pos) firstChunk with
  | .error e => return .error e
  | .ok _ =>
    if firstLen == data.size then return .ok ()
    let rest := data.extract firstLen data.size
    match ← mmapRegionWrite reg headerBytes rest with
    | .error e => return .error e
    | .ok _ => return .ok ()

private def readRingBytes (reg : MmapRegion) (cap : Nat) (cursor : UInt64) (len : Nat) : IO ByteArray := do
  if len == 0 then return ByteArray.empty
  let pos := cursor.toNat % cap
  let firstLen := Nat.min len (cap - pos)
  let c1 ← mmapRegionRead reg (headerBytes + pos) firstLen
  if firstLen == len then
    return c1
  let c2 ← mmapRegionRead reg headerBytes (len - firstLen)
  return c1 ++ c2

/-- Push a length-prefixed frame into the persistent `MmapArena` with zero syscalls (`__ATOMIC_ACQUIRE` loads +
    `__ATOMIC_RELEASE` seqlock/cursor stores gated by `leansys_verify_ring_cursor` and `leansys_verify_mmap_seqlock`). -/
def push (arena : MmapArena) (payload : ByteSlice) : IO (SysResult Bool) := do
  let .ok seq0 ← mmapAtomicLoadU64 arena.region 8  | return .error .einval
  let .ok head ← mmapAtomicLoadU64 arena.region 24 | return .error .einval
  let .ok tail ← mmapAtomicLoadU64 arena.region 32 | return .error .einval
  let frameLen : UInt64 := 4 + payload.len.toUInt64
  if (seq0 &&& 1) != 0 || verifyRingCursor head tail arena.cap.toUInt64 frameLen != 1 then
    return .ok false
  let oddSeq := seq0 + 1
  let .ok _ ← mmapRegionWrite arena.region 8 (pushUInt64LE ByteArray.empty oddSeq) | return .error .einval
  let lenBytes := pushUInt32LE ByteArray.empty payload.len.toUInt32
  let capNat := arena.cap.toNat
  match ← writeRingBytes arena.region capNat head lenBytes with
  | .error e => return .error e
  | .ok () =>
    match ← writeRingBytes arena.region capNat (head + 4) payload.toByteArray with
    | .error e => return .error e
    | .ok () =>
      let newHead := head + frameLen
      let evenSeq := seq0 + 2
      if verifyMmapSeqlock mmapSeqlockMagic arena.schemaVersion 1 evenSeq evenSeq
           arena.writerEpoch arena.writerEpoch (newHead - tail) arena.cap.toUInt64 != 1 then
        return .error .einval
      let .ok _ ← mmapRegionWrite arena.region 24 (pushUInt64LE ByteArray.empty newHead) | return .error .einval
      let .ok _ ← mmapRegionWrite arena.region 8 (pushUInt64LE ByteArray.empty evenSeq) | return .error .einval
      return .ok true

/-- Pop the next frame from the persistent `MmapArena` using effectful `__ATOMIC_ACQUIRE` seqlock validation
    (`leansys_verify_mmap_seqlock`) both before and *after* payload copy, before advancing `tail` with `__ATOMIC_RELEASE`. -/
def pop? (arena : MmapArena) (minEpoch : UInt64 := 0) : IO (SysResult (Option ByteArray)) := do
  let .ok magic     ← mmapAtomicLoadU32 arena.region 0  | return .error .einval
  let .ok ver       ← mmapAtomicLoadU32 arena.region 4  | return .error .einval
  let .ok seqBefore ← mmapAtomicLoadU64 arena.region 8  | return .error .einval
  let .ok epoch     ← mmapAtomicLoadU64 arena.region 16 | return .error .einval
  let .ok head      ← mmapAtomicLoadU64 arena.region 24 | return .error .einval
  let .ok tail      ← mmapAtomicLoadU64 arena.region 32 | return .error .einval
  if head < tail then return .error .einval
  if verifyMmapSeqlock magic ver 1 seqBefore seqBefore epoch minEpoch (head - tail) arena.cap.toUInt64 != 1 then
    return .error .eagain
  if head == tail then
    let .ok seqEmpty ← mmapAtomicLoadU64 arena.region 8 | return .error .einval
    if seqEmpty != seqBefore then return .error .eagain
    return .ok none
  let unread := (head - tail).toNat
  if unread < 4 then return .error .eio
  let capNat := arena.cap.toNat
  let lenBuf ← readRingBytes arena.region capNat tail 4
  if lenBuf.size < 4 then return .error .eio
  let msgLen := (readUInt32LE lenBuf 0).toNat
  let frameLen := 4 + msgLen
  if frameLen > unread then return .error .eio
  let newTail := tail + frameLen.toUInt64
  if verifyRingCursor head newTail arena.cap.toUInt64 0 != 1 then
    return .error .einval
  let body ← readRingBytes arena.region capNat (tail + 4) msgLen
  if body.size != msgLen then return .error .eio
  let .ok seqPost ← mmapAtomicLoadU64 arena.region 8 | return .error .einval
  if verifyMmapSeqlock magic ver 1 seqBefore seqPost epoch minEpoch (head - tail) arena.cap.toUInt64 != 1 then
    return .error .eagain
  let .ok _ ← mmapRegionWrite arena.region 32 (pushUInt64LE ByteArray.empty newTail) | return .error .einval
  return .ok (some body)

end MmapArena

/-! ## Linux `io_uring` Asynchronous SQ/CQ Shared-Memory Ring (`IoUring`) -/

/-- Linux `io_uring` completion queue event (`struct io_uring_cqe`: `user_data : UInt64`, `res : Int32`, `flags : UInt32`). -/
structure IoUringCqe where
  userData : UInt64
  res      : Int32
  flags    : UInt32
  deriving Repr, DecidableEq, Inhabited

/-- Opaque single-operation `IoUring` submission ticket carrying a ring-unique 64-bit internal kernel `sqe.user_data` ID
    plus the caller's logical `userData`, preventing caller `userData` collisions from retiring an in-flight DMA pin early. -/
structure IoUringTicket where
  private mk ::
  private internalId : UInt64
  userData           : UInt64
  deriving Repr, DecidableEq

private structure IoUringRuntimeState where
  nextInternalId : UInt64 := 1
  cqWaiterActive : Bool := false
  inFlightOps    : Array (UInt64 × UInt64) := #[]
  pendingCqes    : Array (UInt64 × IoUringCqe) := #[]

/-- Live Linux `io_uring` handle with `MAP_SHARED` SQ ring, CQ ring, SQE array mappings, and OS-mutex-synchronized ticket/CQE state. -/
structure IoUring where
  private mk ::
  private ringFd      : Fd
  private sqRing      : MmapRegion
  private cqRing      : MmapRegion
  private sqesRegion  : MmapRegion
  private state       : Std.Mutex IoUringRuntimeState
  private cqCond      : Std.Condvar
  sqEntries   : UInt32
  cqEntries   : UInt32
  sqOffHead   : Nat
  sqOffTail   : Nat
  sqOffMask   : Nat
  sqOffArray  : Nat
  cqOffHead   : Nat
  cqOffTail   : Nat
  cqOffMask   : Nat
  cqOffCqes   : Nat
  singleMmap  : Bool

namespace IoUring

@[inline] def opNop   : UInt8 := 0
@[inline] def opRead  : UInt8 := 22
@[inline] def opWrite : UInt8 := 23

/-- Set up a Linux `io_uring` instance of `entries` SQ slots (power of two `1..4096`), mapping SQ, CQ, and SQEs
    into persistent `MAP_SHARED` regions (`fails closed` with `.enosys` on macOS or kernels with `io_uring` disabled). -/
def setup (entries : UInt32 := 8) : IO (SysResult IoUring) := do
  match ← ioUringSetupRaw entries with
  | .error e => return .error e
  | .ok (rfd, p) =>
    let sqEnt := readUInt32LE p 0
    let cqEnt := readUInt32LE p 4
    let features := readUInt32LE p 20
    let sqHead := (readUInt32LE p 40).toNat
    let sqTail := (readUInt32LE p 44).toNat
    let sqMaskOff := (readUInt32LE p 48).toNat
    let sqArrOff  := (readUInt32LE p 64).toNat
    let cqHead := (readUInt32LE p 80).toNat
    let cqTail := (readUInt32LE p 84).toNat
    let cqMaskOff := (readUInt32LE p 88).toNat
    let cqCqesOff := (readUInt32LE p 100).toNat
    let singleMmap := (features &&& 1) != 0
    let sqRingSz := sqArrOff + sqEnt.toNat * 4
    let cqRingSz := cqCqesOff + cqEnt.toNat * 16
    let mapSz := if singleMmap then Nat.max sqRingSz cqRingSz else sqRingSz
    match ← mmapMapShared rfd mapSz 0 false with
    | .error e =>
      discard <| closeFd rfd
      return .error e
    | .ok sqReg =>
      let cqRegRes : SysResult MmapRegion ←
        if singleMmap then pure (.ok sqReg)
        else mmapMapShared rfd cqRingSz 0x8000000 false
      match cqRegRes with
      | .error e =>
        discard <| mmapUnmap sqReg
        discard <| closeFd rfd
        return .error e
      | .ok cqReg =>
        match ← mmapMapShared rfd (sqEnt.toNat * 64) 0x10000000 false with
        | .error e =>
          if !singleMmap then discard <| mmapUnmap cqReg
          discard <| mmapUnmap sqReg
          discard <| closeFd rfd
          return .error e
        | .ok sqesReg =>
          let rtMutex ← Std.Mutex.new ({} : IoUringRuntimeState)
          let rtCond ← Std.Condvar.new
          return .ok {
            ringFd := rfd
            sqRing := sqReg
            cqRing := cqReg
            sqesRegion := sqesReg
            state := rtMutex
            cqCond := rtCond
            sqEntries := sqEnt
            cqEntries := cqEnt
            sqOffHead := sqHead
            sqOffTail := sqTail
            sqOffMask := sqMaskOff
            sqOffArray := sqArrOff
            cqOffHead := cqHead
            cqOffTail := cqTail
            cqOffMask := cqMaskOff
            cqOffCqes := cqCqesOff
            singleMmap := singleMmap
          }

/-- Tear down `IoUring` mappings and close `ringFd` (fails closed with `.einval` if any SQE is still in-flight or any ring region is pinned). -/
def close (ring : IoUring) : IO (SysResult Unit) :=
  ring.state.atomically do
    let st ← get
    if !st.inFlightOps.isEmpty then
      return .error .einval
    match ← mmapUnmap ring.sqesRegion with
    | .error e => return .error e
    | .ok () =>
      if !ring.singleMmap then
        match ← mmapUnmap ring.cqRing with
        | .error e => return .error e
        | .ok () => pure ()
      match ← mmapUnmap ring.sqRing with
      | .error e => return .error e
      | .ok () => closeFd ring.ringFd

private def buildSqe64 (opcode : UInt8) (fd : Int32) (off addr : UInt64) (len : UInt32) (userData : UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 64
  b := b.push opcode
  b := b.push 0 -- flags
  b := b.push 0 -- ioprio lo
  b := b.push 0 -- ioprio hi
  b := pushUInt32LE b fd.toUInt32
  b := pushUInt64LE b off
  b := pushUInt64LE b addr
  b := pushUInt32LE b len
  b := pushUInt32LE b 0 -- rw_flags
  b := pushUInt64LE b userData
  while b.size < 64 do
    b := b.push 0
  return b

private inductive CqeWaitPlan where
  | found (cqe : IoUringCqe)
  | waitLeader
  | waitedFollower

/-- Drain an already-submitted completion matching `ticket.internalId` from `pendingCqes` or the kernel CQ ring (`toSubmit = 0`),
    restoring the caller's `userData` on the returned `IoUringCqe` and guaranteeing caller `userData` collisions can never cross-match
    nor lose wakeups when multiple threads wait concurrently on the same `IoUring` (leader-follower `cqWaiterActive` + `Std.Condvar`). -/
def waitSubmittedCqe (ring : IoUring) (ticket : IoUringTicket) : IO (SysResult IoUringCqe) := do
  let targetId := ticket.internalId
  let mut matchedCqe : Option IoUringCqe := none
  let mut fatalErr : Option Errno := none
  while matchedCqe.isNone && fatalErr.isNone do
    let stepAction : SysResult CqeWaitPlan ← ring.state.atomically do
      let st ← get
      match st.pendingCqes.findIdx? (fun entry => entry.1 == targetId) with
      | some idx =>
        let cqe := (st.pendingCqes[idx]!).2
        set { st with pendingCqes := st.pendingCqes.eraseIdx! idx }
        return Except.ok (.found cqe)
      | none =>
        if !st.inFlightOps.any (fun op => op.1 == targetId) then
          return Except.error Errno.einval
        if st.cqWaiterActive then
          ring.cqCond.wait ring.state.mutex
          return Except.ok .waitedFollower
        let .ok cqHead0 ← mmapAtomicLoadU32 ring.cqRing ring.cqOffHead | return Except.error Errno.einval
        let .ok cqTail  ← mmapAtomicLoadU32 ring.cqRing ring.cqOffTail | return Except.error Errno.einval
        let .ok cqMask  ← mmapAtomicLoadU32 ring.cqRing ring.cqOffMask | return Except.error Errno.einval
        if cqHead0 == cqTail then
          set { st with cqWaiterActive := true }
          return Except.ok .waitLeader
        let mut curHead := cqHead0
        let mut inFlight := st.inFlightOps
        let mut stash := st.pendingCqes
        let mut found : Option IoUringCqe := none
        let mut stashedAny := false
        let mut readFailed := false
        while curHead != cqTail && found.isNone do
          let cqeOff := ring.cqOffCqes + (curHead &&& cqMask).toNat * 16
          let cqeBytes ← mmapRegionRead ring.cqRing cqeOff 16
          if cqeBytes.size < 16 then
            readFailed := true
            break
          let rawId := readUInt64LE cqeBytes 0
          let callerUd ← match inFlight.findIdx? (fun op => op.1 == rawId) with
            | some oidx =>
              let ud := (inFlight[oidx]!).2
              inFlight := inFlight.eraseIdx! oidx
              pure ud
            | none => pure rawId
          let item : IoUringCqe := {
            userData := callerUd
            res := (readUInt32LE cqeBytes 8).toInt32
            flags := readUInt32LE cqeBytes 12
          }
          curHead := curHead + 1
          let _ ← mmapRegionWrite ring.cqRing ring.cqOffHead (pushUInt32LE ByteArray.empty curHead)
          if rawId == targetId then
            found := some item
          else
            stash := stash.push (rawId, item)
            stashedAny := true
        set { st with inFlightOps := inFlight, pendingCqes := stash }
        if stashedAny || curHead != cqTail then
          ring.cqCond.notifyAll
        if readFailed then
          return Except.error Errno.eio
        match found with
        | some cqe => return Except.ok (.found cqe)
        | none =>
          set { st with inFlightOps := inFlight, pendingCqes := stash, cqWaiterActive := true }
          return Except.ok .waitLeader
    match stepAction with
    | .error e => fatalErr := some e
    | .ok (.found cqe) => matchedCqe := some cqe
    | .ok .waitedFollower => pure ()
    | .ok .waitLeader =>
      let waitErr ← try
          match ← ioUringEnterRaw ring.ringFd 0 1 1 with
          | .error .eintr | .ok _ => pure none
          | .error e => pure (some e)
        finally
          ring.state.atomically do
            modify fun s => { s with cqWaiterActive := false }
            ring.cqCond.notifyAll
      if let some e := waitErr then
        fatalErr := some e
  match fatalErr, matchedCqe with
  | some e, _ => return .error e
  | none, some cqe => return .ok cqe
  | none, none => return .error .eagain

/-- Enqueue a single SQE (`NOP`, `READ`, or `WRITE`) with a unique 64-bit `internalId` under `ring.state` without calling `io_uring_enter`. -/
private def enqueueSqe (ring : IoUring) (opcode : UInt8) (targetFd : Int32)
    (fileOff bufAddr : UInt64) (bufLen : UInt32) (callerUserData : UInt64) : IO (SysResult IoUringTicket) :=
  ring.state.atomically do
    let st ← get
    if st.nextInternalId == 0 || st.nextInternalId == 0xFFFFFFFFFFFFFFFF then
      return .error .enospc
    let .ok head ← mmapAtomicLoadU32 ring.sqRing ring.sqOffHead | return .error .einval
    let .ok tail ← mmapAtomicLoadU32 ring.sqRing ring.sqOffTail | return .error .einval
    let .ok mask ← mmapAtomicLoadU32 ring.sqRing ring.sqOffMask | return .error .einval
    if verifyIoUringRing head tail ring.sqEntries mask 1 != 1 then
      return .error .eagain
    let internalId := st.nextInternalId
    let slotIdx := (tail &&& mask).toNat
    let sqeBytes := buildSqe64 opcode targetFd fileOff bufAddr bufLen internalId
    let .ok _ ← mmapRegionWrite ring.sqesRegion (slotIdx * 64) sqeBytes | return .error .eio
    let .ok _ ← mmapRegionWrite ring.sqRing (ring.sqOffArray + slotIdx * 4) (pushUInt32LE ByteArray.empty slotIdx.toUInt32) | return .error .eio
    let .ok _ ← mmapRegionWrite ring.sqRing ring.sqOffTail (pushUInt32LE ByteArray.empty (tail + 1)) | return .error .eio
    set {
      st with
      nextInternalId := internalId + 1
      inFlightOps := st.inFlightOps.push (internalId, callerUserData)
    }
    return .ok { internalId := internalId, userData := callerUserData }

/-- Submit a single SQE (`NOP`, `READ`, or `WRITE`) and wait for its exact `IoUringTicket` completion,
    returning `(SysResult IoUringCqe × canReleaseDmaPin)` where `canReleaseDmaPin == true` iff the SQE was never published
    to `sqOffTail` OR its exact kernel CQE has been harvested (preventing UAF if `io_uring_enter` fails mid-DMA).
    Note: `io_uring_enter` is invoked with `minComplete = 0` to publish SQEs first, and all blocking CQ waits go through
    the leader-follower `waitSubmittedCqe` loop so concurrent waiters can never steal a completion across a lock gap. -/
private def submitAndWaitOneRetain (ring : IoUring) (opcode : UInt8) (targetFd : Int32)
    (fileOff bufAddr : UInt64) (bufLen : UInt32) (userData : UInt64) : IO (SysResult IoUringCqe × Bool) := do
  match ← enqueueSqe ring opcode targetFd fileOff bufAddr bufLen userData with
  | .error e => return (.error e, true)
  | .ok ticket =>
    let subRes : SysResult Unit ← ring.state.atomically do
      let .ok sqHead ← mmapAtomicLoadU32 ring.sqRing ring.sqOffHead | return Except.error Errno.einval
      let .ok sqTail ← mmapAtomicLoadU32 ring.sqRing ring.sqOffTail | return Except.error Errno.einval
      let toSub := sqTail - sqHead
      if toSub > 0 then
        match ← ioUringEnterRaw ring.ringFd toSub 0 0 with
        | .error .eintr | .ok _ => pure ()
        | .error e => return Except.error e
      return Except.ok ()
    match subRes with
    | .error e => return (.error e, false)
    | .ok () =>
      match ← waitSubmittedCqe ring ticket with
      | .ok cqe => return (.ok cqe, true)
      | .error e => return (.error e, false)

/-- Enqueue an `IORING_OP_NOP` probe without waiting (`io_uring_enter` deferred to subsequent submit), returning an unforgeable `IoUringTicket`. -/
def enqueueNop (ring : IoUring) (userData : UInt64) : IO (SysResult IoUringTicket) :=
  enqueueSqe ring opNop (-1) 0 0 0 userData

/-- Submit an `IORING_OP_NOP` probe and verify round-trip `userData` completion. -/
def submitNop (ring : IoUring) (userData : UInt64 := 0xCAFEBABE) : IO (SysResult IoUringCqe) := do
  let (res, _) ← submitAndWaitOneRetain ring opNop (-1) 0 0 0 userData
  return res

/-- Submit an `IORING_OP_READ` into a live mapped `MmapRegion` slice `[regionOff, regionOff + len)` at `fileOff`,
    retaining the DMA pin until this exact `IoUringTicket` CQE completes. -/
def submitReadToRegion (ring : IoUring) (fd : Fd) (fileOff : UInt64)
    (dst : MmapRegion) (regionOff len : Nat) (userData : UInt64 := 1) : IO (SysResult IoUringCqe) :=
  dst.withPinnedAddrRetain true regionOff len fun targetAddr =>
    submitAndWaitOneRetain ring opRead fd.raw.toInt32 fileOff targetAddr len.toUInt32 userData

/-- Submit an `IORING_OP_WRITE` from a live mapped `MmapRegion` slice `[regionOff, regionOff + len)` to `fd` at `fileOff`,
    retaining the DMA pin until this exact `IoUringTicket` CQE completes. -/
def submitWriteFromRegion (ring : IoUring) (fd : Fd) (fileOff : UInt64)
    (src : MmapRegion) (regionOff len : Nat) (userData : UInt64 := 2) : IO (SysResult IoUringCqe) :=
  src.withPinnedAddrRetain false regionOff len fun srcAddr =>
    submitAndWaitOneRetain ring opWrite fd.raw.toInt32 fileOff srcAddr len.toUInt32 userData

end IoUring

end LeanSys.Mmap
