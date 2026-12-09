/-
  LeanSys.Posix: Zero-Copy POSIX FFI, Typed `Errno`/`SysResult`, and Resource Combinators
  (`0 import Lean`, `0 sorryAx`)
  - Borrowed FFI declarations (`@& String`, `@& ByteArray`, `@& Array String`)
  - Unboxed 64-bit `(rc, errno)` decoding into `SysResult α`
  - Resource-safe `Fd`, `DirLock`, and `ChildGroup` lifecycle combinators
-/
import LeanSys.Spec
import Std.Sync.Mutex

namespace LeanSys.Posix

/-- Typed POSIX `errno` classification decoded from the upper 32 bits of an error return word. -/
inductive Errno where
  | eperm       -- 1
  | enoent      -- 2
  | esrch       -- 3
  | eintr       -- 4
  | eio         -- 5
  | ebadf       -- 9
  | echild      -- 10
  | eagain      -- 11 (EAGAIN / EWOULDBLOCK)
  | eacces      -- 13
  | eexist      -- 17
  | exdev       -- 18
  | einval      -- 22
  | enospc      -- 28
  | epiped      -- 32 (EPIPE)
  | enosys      -- 38 / 78 (ENOSYS)
  | eopnotsupp  -- 95 / 45 (EOPNOTSUPP / ENOTSUP)
  | econnrefused -- 111 / 61
  | unknown (raw : UInt32)
  deriving Repr, DecidableEq

namespace Errno

/-- Decode a raw POSIX `errno` integer into a typed `Errno`. -/
@[inline]
def ofUInt32 (code : UInt32) : Errno :=
  match code.toNat with
  | 1   => .eperm
  | 2   => .enoent
  | 3   => .esrch
  | 4   => .eintr
  | 5   => .eio
  | 9   => .ebadf
  | 10  => .echild
  | 11  => .eagain
  | 13  => .eacces
  | 17  => .eexist
  | 18  => .exdev
  | 22  => .einval
  | 28  => .enospc
  | 32  => .epiped
  | 35  => .eagain      -- macOS / BSD EAGAIN / EWOULDBLOCK
  | 38  => .enosys
  | 45  => .eopnotsupp
  | 61  => .econnrefused
  | 78  => .enosys
  | 95  => .eopnotsupp
  | 102 => .eopnotsupp  -- macOS EOPNOTSUPP (sys/errno.h)
  | 111 => .econnrefused
  | _   => .unknown code

/-- Render a concise diagnostic label for `Errno`. -/
def toString : Errno → String
  | .eperm        => "EPERM"
  | .enoent       => "ENOENT"
  | .esrch        => "ESRCH"
  | .eintr        => "EINTR"
  | .eio          => "EIO"
  | .ebadf        => "EBADF"
  | .echild       => "ECHILD"
  | .eagain       => "EAGAIN"
  | .eacces       => "EACCES"
  | .eexist       => "EEXIST"
  | .exdev        => "EXDEV"
  | .einval       => "EINVAL"
  | .enospc       => "ENOSPC"
  | .epiped       => "EPIPE"
  | .enosys       => "ENOSYS"
  | .eopnotsupp   => "EOPNOTSUPP"
  | .econnrefused => "ECONNREFUSED"
  | .unknown c    => s!"ERRNO_{c}"

instance : ToString Errno := ⟨Errno.toString⟩

end Errno

/-- Typed system call result parameterized by `Errno`. -/
abbrev SysResult (α : Type) := Except Errno α

/-- Decode a packed 64-bit C-shim return word (`bit 63 = error`, `bits 62..32 = errno`, `bits 62..0 = value`). -/
@[inline]
def decodePackedWord (w : UInt64) : SysResult UInt64 :=
  if (w &&& (1 : UInt64) <<< 63) != 0 then
    let errRaw : UInt32 := ((w >>> 32) &&& (0x7FFFFFFF : UInt64)).toUInt32
    .error (Errno.ofUInt32 errRaw)
  else
    .ok (w &&& (0x7FFFFFFFFFFFFFFF : UInt64))

/-! ## Raw Borrowed C-Shim Externs (`c/lean_sys_shim.c`) -/

@[extern "leansys_open_flock"]
private opaque rawOpenFlock (path : @& String) (writable : UInt8) (exclusive : UInt8) (aux : UInt32) : IO UInt64

@[extern "leansys_fs_clone_or_link"]
private opaque rawFsCloneOrLink (src : @& String) (dst : @& String) (op : UInt8) : IO UInt64

@[extern "leansys_write_all"]
private opaque rawWriteAll (fd : UInt32) (ba : @& ByteArray) (off : USize) (len : USize) (mode : UInt8) : IO UInt64

@[extern "leansys_pread_ba"]
private opaque rawPreadBa (fd : UInt32) (off : UInt64) (maxLen : USize) : IO ByteArray

@[extern "leansys_spawn_group"]
private opaque rawSpawnGroup (cmd : @& String) (args : @& Array String) (roPath : @& String) (rwPath : @& String) (confine : UInt8) : IO UInt64

@[extern "leansys_kill_wait_group"]
private opaque rawKillWaitGroup (pid : UInt32) (sig : UInt32) (nohang : UInt8) : IO UInt64

@[extern "leansys_net_listen"]
private opaque rawNetListen (host : @& String) (port : UInt16) (backlog : UInt32) : IO UInt64

@[extern "leansys_net_accept_poll"]
private opaque rawNetAcceptPoll (listenFd : UInt32) (timeoutMs : UInt32) (pollOnly : UInt8) : IO UInt64

@[extern "leansys_ptr_read"]
private opaque rawPtrRead (ptr : USize) (cap : USize) (off : USize) (word64 : UInt8) : UInt64

@[extern "leansys_ptr_load_io"]
private opaque rawPtrLoadIO (ptr : USize) (cap : USize) (off : USize) (width : UInt8) : IO UInt64

/-! ## Zero-Copy ByteSlice over Borrowed `ByteArray` -/

/-- Validated zero-copy view `[off, off + len)` inside `ba : ByteArray`. -/
structure ByteSlice where
  ba  : ByteArray
  off : Nat
  len : Nat
  deriving Inhabited

namespace ByteSlice

/-- Construct a full-buffer `ByteSlice`. -/
@[inline]
def ofByteArray (ba : ByteArray) : ByteSlice :=
  { ba := ba, off := 0, len := ba.size }

/-- Construct a `ByteSlice` from a UTF-8 `String` without copying after UTF-8 view access. -/
@[inline]
def ofString (s : String) : ByteSlice :=
  ofByteArray s.toUTF8

/-- Verified sub-slice constructor gated by `LeanSys.Spec.verifySliceBounds` against both the parent
    view length `s.len` and the backing buffer extent `s.ba.size`, with lossless `UInt64` conversion checks. -/
@[inline]
def subSlice? (s : ByteSlice) (relOff subLen : Nat) : Option ByteSlice :=
  let absOff := s.off + relOff
  if relOff.toUInt64.toNat == relOff &&
     subLen.toUInt64.toNat == subLen &&
     s.len.toUInt64.toNat == s.len &&
     absOff.toUInt64.toNat == absOff &&
     s.ba.size.toUInt64.toNat == s.ba.size &&
     Spec.verifySliceBounds relOff.toUInt64 subLen.toUInt64 s.len.toUInt64 == 1 &&
     Spec.verifySliceBounds absOff.toUInt64 subLen.toUInt64 s.ba.size.toUInt64 == 1 then
    some { ba := s.ba, off := absOff, len := subLen }
  else
    none

/-- Total unchecked-free byte read relative to `s.off`. -/
@[inline]
def getByteD (s : ByteSlice) (idx : Nat) (fallback : UInt8 := 0) : UInt8 :=
  if idx < s.len && s.off + idx < s.ba.size then
    s.ba.get! (s.off + idx)
  else
    fallback

/-- Materialize a `ByteSlice` to a stand-alone `ByteArray` only when required by an API boundary. -/
def toByteArray (s : ByteSlice) : ByteArray :=
  if s.off == 0 && s.len == s.ba.size then
    s.ba
  else
    s.ba.extract s.off (s.off + s.len)

/-- Convert a `ByteSlice` to a UTF-8 `String` (lossless for valid UTF-8). -/
def toStringLossy (s : ByteSlice) : String :=
  String.fromUTF8! s.toByteArray

/-- Deterministic 64-bit FNV-1a hash over a `ByteSlice` without copying. -/
def fnv1a64 (s : ByteSlice) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  let limit := Nat.min (s.off + s.len) s.ba.size
  let mut i := s.off
  while i < limit do
    let b := s.ba.get! i
    h := (h ^^^ b.toUInt64) * 0x100000001b3
    i := i + 1
  return h

end ByteSlice

/-! ## Zero-Copy External Pointer View (`BorrowedSlice` / `RawByteView`) & `ByteSource` -/

/-- Validated external `(ptr, len)` view over live `mmap`, `io_uring`, or Rust `&[u8]` memory without `ByteArray` copying.
    Constructor and raw pointer field are `private`: safe Lean callers evaluate pure queries via `MmapRegion.withView`
    / `MmapArena.withPayloadView` (whose `ViewSafeRet` typeclass forbids returning `BorrowedSlice`/`ByteSource` handles
    and whose `pinCount` blocks concurrent `mmapUnmap`), while FFI callers must opt into `unsafe def unsafeFromRawParts?`. -/
structure BorrowedSlice where
  private mk ::
  private ptr : USize
  len : USize
  deriving DecidableEq

instance : Repr BorrowedSlice where
  reprPrec v _ := s!"BorrowedSlice(len={v.len})"

/-- Canonical alias for raw external `(ptr, len)` byte views across C-ABI boundaries. -/
abbrev RawByteView := BorrowedSlice

namespace BorrowedSlice

/-- Private module-internal validated constructor for `MmapRegion.withView`. -/
@[inline]
private def mkChecked? (ptr : USize) (len : USize) : Option BorrowedSlice :=
  if Spec.verifyBorrowedView ptr.toUInt64 len.toUInt64 0 len.toUInt64 == 1 then
    some { ptr := ptr, len := len }
  else
    none

/-- Kernel-enforced `unsafe` FFI constructor for an external `(ptr, len)` buffer whose liveness is guaranteed
    by the foreign caller, gated by `leansys_verify_borrowed_view` (`ptr != 0` and no 64-bit wraparound). -/
@[inline]
unsafe def unsafeFromRawParts? (ptr : USize) (len : USize) : Option BorrowedSlice :=
  mkChecked? ptr len

/-- Certified non-zero raw base address (read-only getter). -/
@[inline]
def rawAddr (v : BorrowedSlice) : USize :=
  v.ptr

/-- Sub-slice `[relOff, relOff + subLen)` gated by `leansys_verify_slice_bounds` and `leansys_verify_borrowed_view`. -/
@[inline]
def subView? (v : BorrowedSlice) (relOff subLen : Nat) : Option BorrowedSlice :=
  if relOff.toUSize.toNat == relOff && subLen.toUSize.toNat == subLen &&
     Spec.verifySliceBounds relOff.toUInt64 subLen.toUInt64 v.len.toUInt64 == 1 &&
     Spec.verifyBorrowedView v.ptr.toUInt64 v.len.toUInt64 relOff.toUInt64 subLen.toUInt64 == 1 then
    some { ptr := v.ptr + relOff.toUSize, len := subLen.toUSize }
  else
    none

/-- Bounds-checked single-byte load via `leansys_ptr_read` (returns `fallback` when out-of-bounds or null). -/
@[inline]
def getByteD (v : BorrowedSlice) (idx : Nat) (fallback : UInt8 := 0) : UInt8 :=
  if idx < v.len.toNat && Spec.verifyBorrowedView v.ptr.toUInt64 v.len.toUInt64 idx.toUInt64 1 == 1 then
    (rawPtrRead v.ptr v.len idx.toUSize 0).toUInt8
  else
    fallback

/-- Bounds-checked unaligned 64-bit little-endian load via `leansys_ptr_read`. -/
@[inline]
def getWord64LE (v : BorrowedSlice) (byteOff : Nat) : UInt64 :=
  if byteOff + 8 ≤ v.len.toNat && Spec.verifyBorrowedView v.ptr.toUInt64 v.len.toUInt64 byteOff.toUInt64 8 == 1 then
    rawPtrRead v.ptr v.len byteOff.toUSize 1
  else
    0

/-- Materialize into a `ByteArray` only when crossing an owning boundary. -/
def toByteArray (v : BorrowedSlice) : ByteArray := Id.run do
  let n := v.len.toNat
  let mut out := ByteArray.emptyWithCapacity n
  let mut i := 0
  while i < n do
    out := out.push (v.getByteD i)
    i := i + 1
  return out

/-- Decode a UTF-8 `BorrowedSlice` into a `String` at owning boundaries. -/
@[inline]
def toStringLossy (v : BorrowedSlice) : String :=
  String.fromUTF8! v.toByteArray

end BorrowedSlice

/-- Unified zero-copy byte-view abstraction over Lean `ByteSlice` and external `BorrowedSlice` pointers. -/
inductive ByteSource where
  | heap (slice : ByteSlice)
  | borrowed (view : BorrowedSlice)

instance : Inhabited ByteSource := ⟨.heap default⟩

namespace ByteSource

@[inline]
def ofByteSlice (s : ByteSlice) : ByteSource := .heap s

@[inline]
def ofByteArray (ba : ByteArray) : ByteSource := .heap (ByteSlice.ofByteArray ba)

@[inline]
def ofBorrowed (v : BorrowedSlice) : ByteSource := .borrowed v

@[inline]
def size (src : ByteSource) : Nat :=
  match src with
  | .heap s => s.len
  | .borrowed v => v.len.toNat

@[inline]
def getByteD (src : ByteSource) (idx : Nat) (fallback : UInt8 := 0) : UInt8 :=
  match src with
  | .heap s => s.getByteD idx fallback
  | .borrowed v => v.getByteD idx fallback

@[inline]
def subSource? (src : ByteSource) (relOff subLen : Nat) : Option ByteSource :=
  match src with
  | .heap s => (s.subSlice? relOff subLen).map .heap
  | .borrowed v => (v.subView? relOff subLen).map .borrowed

@[inline]
def toByteArray (src : ByteSource) : ByteArray :=
  match src with
  | .heap s => s.toByteArray
  | .borrowed v => v.toByteArray

@[inline]
def toStringLossy (src : ByteSource) : String :=
  match src with
  | .heap s => s.toStringLossy
  | .borrowed v => v.toStringLossy

end ByteSource

/-! ## Multi-span wire source (`ByteSource` spans borrow, `.bytes` owns only framing) -/

/-- One span of a gather-write. `.slice` aliases a `ByteSlice` window; `.bytes` owns a short header. -/
inductive WireSpan where
  | bytes (ba : ByteArray)
  | slice (s : ByteSlice)
  deriving Inhabited

namespace WireSpan

def toByteArray : WireSpan → ByteArray
  | .bytes ba => ba
  | .slice s => s.toByteArray

def isSlice : WireSpan → Bool
  | .slice _ => true
  | .bytes _ => false

end WireSpan

def flattenSpans (spans : Array WireSpan) : ByteArray :=
  spans.foldl (fun acc sp => acc ++ sp.toByteArray) ByteArray.empty

/-! ## Typed Resource Descriptors & Bracketed Lifecycle Combinators -/

/-- Linear file descriptor wrapper (`fd : UInt32`). -/
structure Fd where
  raw : UInt32
  deriving Repr, DecidableEq, Inhabited

/-- Exclusive advisory file lock handle (`flock(LOCK_EX)`). -/
structure DirLock where
  fd : Fd
  path : String
  deriving Repr

/-- Process-group child handle (`setpgid(pid, pid)`). -/
structure ChildGroup where
  pid : UInt32
  deriving Repr, DecidableEq

/-- Decode a non-error 64-bit descriptor word into `Fd`, enforcing lossless 32-bit preservation via `leansys_verify_fd_bounds`. -/
@[inline]
def decodeFdWord (v : UInt64) : SysResult Fd :=
  let fd32 := v.toUInt32
  if Spec.verifyFdBounds v fd32 == 1 then
    .ok ⟨fd32⟩
  else
    .error .einval

/-- Close a full 32-bit file descriptor (`wr = 3`, `aux = fd.raw` in `leansys_open_flock`, zero 16-bit truncation). -/
def closeFd (fd : Fd) : IO (SysResult Unit) := do
  let w ← rawOpenFlock "" 3 0 fd.raw
  match decodePackedWord w with
  | .ok _ => pure (.ok ())
  | .error e => pure (.error e)

/-- Open a file with `O_CLOEXEC` (`mode`: 0 = read-only, 1 = create+rw, 2 = create+append, 4 = create+trunc, 5 = existing rw without `O_CREAT`). -/
def openFd (path : String) (mode : UInt8 := 1) (exclusive : UInt8 := 0) (aux : UInt32 := 0) : IO (SysResult Fd) := do
  let w ← rawOpenFlock path mode exclusive aux
  match decodePackedWord w with
  | .ok v => pure (decodeFdWord v)
  | .error e => pure (.error e)

/-- Query the byte size of an open file descriptor via `fstat(2)` (`wr = 7` in `leansys_open_flock`). -/
def fstatSize (fd : Fd) : IO (SysResult UInt64) := do
  let w ← rawOpenFlock "" 7 0 fd.raw
  pure (decodePackedWord w)

/-- Duplicate `fd` to a descriptor `>= minBlocks64k * 65536` with `FD_CLOEXEC` (`F_DUPFD_CLOEXEC`, `wr = 8`). -/
def dupFdAbove64k (fd : Fd) (minBlocks64k : UInt8 := 1) : IO (SysResult Fd) := do
  let w ← rawOpenFlock "" 8 minBlocks64k fd.raw
  match decodePackedWord w with
  | .ok v => pure (decodeFdWord v)
  | .error e => pure (.error e)

/-- Probe the host Linux Landlock ABI version (`>= 1`), returning `.error .eopnotsupp` when Landlock is unavailable. -/
def probeLandlockAbi : IO (SysResult UInt32) := do
  let w ← rawOpenFlock "" 9 0 0
  match decodePackedWord w with
  | .ok v => pure (.ok v.toUInt32)
  | .error e => pure (.error e)

/-- Bracketed file-descriptor scope: guarantees `closeFd` runs even if `k` throws an IO exception.
    Pass `exclusive := 2` with a creating `mode` to add `O_EXCL` (fails with `.eexist` on any existing path, including symlinks). -/
def withFd (path : String) (mode : UInt8) (k : Fd → IO (SysResult α)) (exclusive : UInt8 := 0) : IO (SysResult α) := do
  match ← openFd path mode exclusive with
  | .error e => pure (.error e)
  | .ok fd =>
    try
      k fd
    finally
      discard <| closeFd fd

/-- Acquire an exclusive `flock` on `lockPath` and run `k` inside a guaranteed release bracket. -/
def withDirLock (lockPath : String) (nonblock : Bool := false) (k : DirLock → IO (SysResult α)) : IO (SysResult α) := do
  let nb : UInt32 := if nonblock then 1 else 0
  let w ← rawOpenFlock lockPath 1 1 nb
  match decodePackedWord w with
  | .error e => pure (.error e)
  | .ok v =>
    match decodeFdWord v with
    | .error e => pure (.error e)
    | .ok fd =>
      try
        k ⟨fd, lockPath⟩
      finally
        discard <| closeFd fd

/-- Resize an open file descriptor to `sizeBytes` via `ftruncate(2)` (`mode = 3` in `leansys_write_all`). -/
def ftruncateFd (fd : Fd) (sizeBytes : Nat) : IO (SysResult Unit) := do
  let w ← rawWriteAll fd.raw ByteArray.empty sizeBytes.toUSize 0 3
  match decodePackedWord w with
  | .ok _ => pure (.ok ())
  | .error e => pure (.error e)

/-- Write `ba` at byte offset `offset` into a `MAP_SHARED` `mmap(2)` mapping of `fd` (`mode = 2` in `leansys_write_all`). -/
def mmapWriteShared (fd : Fd) (offset : Nat) (ba : ByteArray) : IO (SysResult Nat) := do
  if offset.toUSize.toNat != offset || ba.size.toUSize.toNat != ba.size ||
     Spec.verifySliceBounds offset.toUInt64 ba.size.toUInt64 (~~~(0 : USize)).toUInt64 != 1 then
    return .error .einval
  let w ← rawWriteAll fd.raw ba offset.toUSize ba.size.toUSize 2
  match decodePackedWord w with
  | .ok n => pure (.ok n.toNat)
  | .error e => pure (.error e)

/-- Read `len` bytes starting at `offset` from a `MAP_SHARED` `mmap(2)` mapping of `fd` (`off | (2 << 62)` in `leansys_pread_ba`). -/
def mmapReadShared (fd : Fd) (offset : Nat) (len : Nat) : IO ByteArray := do
  if offset.toUSize.toNat != offset || len.toUSize.toNat != len ||
     Spec.verifySliceBounds offset.toUInt64 len.toUInt64 0x3FFFFFFFFFFFFFFF != 1 then
    return ByteArray.empty
  let taggedOff : UInt64 := ((2 : UInt64) <<< 62) ||| offset.toUInt64
  rawPreadBa fd.raw taggedOff len.toUSize

/-- Write an entire `ByteSlice` to `fd` (retrying on `EINTR` and optionally calling `fsync`). -/
def writeSliceAll (fd : Fd) (slice : ByteSlice) (doSync : Bool := false) : IO (SysResult Nat) := do
  if Spec.verifySliceBounds slice.off.toUInt64 slice.len.toUInt64 slice.ba.size.toUInt64 != 1 then
    return .error .einval
  let syncFlag : UInt8 := if doSync then 1 else 0
  let w ← rawWriteAll fd.raw slice.ba slice.off.toUSize slice.len.toUSize syncFlag
  match decodePackedWord w with
  | .ok n => pure (.ok n.toNat)
  | .error e => pure (.error e)

/-- Write an entire `ByteArray` to `fd`. -/
@[inline]
def writeAll (fd : Fd) (ba : ByteArray) (doSync : Bool := false) : IO (SysResult Nat) :=
  writeSliceAll fd (ByteSlice.ofByteArray ba) doSync

/-- Write as many bytes of `slice` as currently accepted by a non-blocking socket (`mode = 10` in `leansys_write_all`),
    returning `.ok bytesSent` (`>= 1`) if a prefix was written before `EAGAIN`, or `.error .eagain` if `0` bytes were sent. -/
def writeSlicePartial (fd : Fd) (slice : ByteSlice) : IO (SysResult Nat) := do
  if Spec.verifySliceBounds slice.off.toUInt64 slice.len.toUInt64 slice.ba.size.toUInt64 != 1 then
    return .error .einval
  if slice.len == 0 then
    return .ok 0
  let w ← rawWriteAll fd.raw slice.ba slice.off.toUSize slice.len.toUSize 10
  match decodePackedWord w with
  | .ok n => pure (.ok n.toNat)
  | .error e => pure (.error e)

/-- Positional `pread` into a freshly allocated `ByteArray` of up to `maxLen` bytes.
    Rejects offsets `>= 2^62` (`>= OFF_MAX` / internal tagged-offset space) so callers can never trigger tagged pointer or mmap reads. -/
@[inline]
def preadByteArray (fd : Fd) (offset : UInt64) (maxLen : Nat) : IO ByteArray := do
  if offset >= ((1 : UInt64) <<< 62) then
    return ByteArray.empty
  rawPreadBa fd.raw offset maxLen.toUSize

/-- Sequential `read` (for sockets or pipes, passing `offset = UInt64.MAX`). -/
@[inline]
def readStreamChunk (fd : Fd) (maxLen : Nat) : IO ByteArray :=
  rawPreadBa fd.raw 0xFFFFFFFFFFFFFFFF maxLen.toUSize

/-- Atomically rename `src` to `dst` (`rename(2)`). -/
def atomicRename (src dst : String) : IO (SysResult Unit) := do
  let w ← rawFsCloneOrLink src dst 1
  match decodePackedWord w with
  | .ok _ => pure (.ok ())
  | .error e => pure (.error e)

/-- Mark `path` read-only (`chmod(path, 0444)`, `op = 2` in `leansys_fs_clone_or_link`). -/
def chmodReadOnly (path : String) : IO (SysResult Unit) := do
  let w ← rawFsCloneOrLink path "" 2
  match decodePackedWord w with
  | .ok _ => pure (.ok ())
  | .error e => pure (.error e)

/-- Query the byte size of `path` via `stat(2)` (`op = 3` in `leansys_fs_clone_or_link`). -/
def statFileSize (path : String) : IO (SysResult UInt64) := do
  let w ← rawFsCloneOrLink path "" 3
  pure (decodePackedWord w)

/-- Apply Linux Landlock ruleset restricting the calling thread/process to read/exec `roPath` (plus `/usr`,`/lib`,`/bin`) and read/write `rwPath` (`op = 4`).
    Fails closed with `.error .eopnotsupp` when Landlock is unavailable on the host OS/kernel. -/
def applyLandlockSelf (roPath rwPath : String) : IO (SysResult Unit) := do
  let w ← rawFsCloneOrLink roPath rwPath 4
  match decodePackedWord w with
  | .ok _ => pure (.ok ())
  | .error e => pure (.error e)

/-- Hardlink `src` to `dst` (unlinking any existing `dst` first). -/
def hardLinkReplace (src dst : String) : IO (SysResult Unit) := do
  let w ← rawFsCloneOrLink src dst 0
  match decodePackedWord w with
  | .ok _ => pure (.ok ())
  | .error e => pure (.error e)

/-- Spawn an isolated process group (`setpgid(0, 0)`) executing `cmd` with `args`,
    optionally applying Linux Landlock path confinement (`roPath`, `rwPath`) in the child before `execve`. -/
def spawnProcessGroupWithLandlock (cmd : String) (args : Array String)
    (roPath : String := "") (rwPath : String := "") (confine : Bool := false) : IO (SysResult ChildGroup) := do
  let w ← rawSpawnGroup cmd args roPath rwPath (if confine then 1 else 0)
  match decodePackedWord w with
  | .ok pid => pure (.ok ⟨pid.toUInt32⟩)
  | .error e => pure (.error e)

/-- Spawn an isolated process group (`setpgid(0, 0)`) executing `cmd` with `args`. -/
def spawnProcessGroup (cmd : String) (args : Array String) : IO (SysResult ChildGroup) :=
  spawnProcessGroupWithLandlock cmd args "" "" false

/-- Synchronously poll or wait on a `ChildGroup` (`sig = 0` for status poll, `sig = 9`/`15` to kill `-pgid`).
    Returns `some exitCode` if the process exited, or `none` if still running (`WNOHANG`). -/
def waitOrKillGroup (cg : ChildGroup) (sig : UInt32 := 0) (nohang : Bool := false) : IO (SysResult (Option UInt32)) := do
  let nh : UInt8 := if nohang then 1 else 0
  let w ← rawKillWaitGroup cg.pid sig nh
  match decodePackedWord w with
  | .error e => pure (.error e)
  | .ok packed =>
    if packed == 0 then
      pure (.ok none)
    else
      pure (.ok (some (packed &&& 0xFFFF).toUInt32))

/-- Run a child process group with optional pre-`execve` Landlock confinement in a bracketed scope
    that guarantees `SIGKILL` (`-pgid`) and `waitpid` reaper on exit. -/
def withChildGroupWithLandlock (cmd : String) (args : Array String)
    (roPath : String) (rwPath : String) (confine : Bool)
    (k : ChildGroup → IO (SysResult α)) : IO (SysResult α) := do
  match ← spawnProcessGroupWithLandlock cmd args roPath rwPath confine with
  | .error e => pure (.error e)
  | .ok cg =>
    try
      k cg
    finally
      discard <| waitOrKillGroup cg 9 false

/-- Run a child process group in a bracketed scope that guarantees `SIGKILL` (`-pgid`) and `waitpid` reaper on exit. -/
def withChildGroup (cmd : String) (args : Array String) (k : ChildGroup → IO (SysResult α)) : IO (SysResult α) :=
  withChildGroupWithLandlock cmd args "" "" false k

/-- Bind and listen on `host:port` (`port = 0` selects an ephemeral port). Returns `(listenFd, boundPort)`. -/
def tcpListen (host : String) (port : UInt16) (backlog : UInt32 := 64) : IO (SysResult (Fd × UInt16)) := do
  let w ← rawNetListen host port (if backlog == 0 then 16 else backlog)
  match decodePackedWord w with
  | .error e => pure (.error e)
  | .ok packed =>
    let rawFd64 := packed &&& 0xFFFFFFFF
    match decodeFdWord rawFd64 with
    | .error e => pure (.error e)
    | .ok fd =>
      let boundPort : UInt16 := ((packed >>> 32) &&& 0xFFFF).toUInt16
      pure (.ok (fd, boundPort))

/-- Connect a TCP client socket to `host:port` (`backlog = 0` mode in `leansys_net_listen`). -/
def tcpConnect (host : String) (port : UInt16) : IO (SysResult Fd) := do
  let w ← rawNetListen host port 0
  match decodePackedWord w with
  | .error e => pure (.error e)
  | .ok fdWord => pure (decodeFdWord fdWord)

/-- Poll `listenFd` for up to `timeoutMs` and accept one `SOCK_CLOEXEC` client connection. -/
def tcpAcceptPoll (listenFd : Fd) (timeoutMs : UInt32 := 1000) : IO (SysResult Fd) := do
  let w ← rawNetAcceptPoll listenFd.raw timeoutMs 0
  match decodePackedWord w with
  | .error e => pure (.error e)
  | .ok clientWord => pure (decodeFdWord clientWord)

/-- Poll an existing connected socket/pipe `fd` for `POLLIN` readability up to `timeoutMs` (`pollOnly = 1`),
    returning `.ok ()` when readable or `.error .eagain` on timeout. -/
def pollReadable (fd : Fd) (timeoutMs : UInt32 := 2000) : IO (SysResult Unit) := do
  let w ← rawNetAcceptPoll fd.raw timeoutMs 1
  match decodePackedWord w with
  | .error e => pure (.error e)
  | .ok _ => pure (.ok ())

/-- Toggle `O_NONBLOCK` on an open descriptor via `fcntl(F_GETFL / F_SETFL)` (`wr = 10` in `leansys_open_flock`). -/
def setNonBlocking (fd : Fd) (enable : Bool := true) : IO (SysResult Unit) := do
  let w ← rawOpenFlock "" 10 (if enable then 1 else 0) fd.raw
  match decodePackedWord w with
  | .ok _ => pure (.ok ())
  | .error e => pure (.error e)

/-- Unlink `path` (`unlink(2)`, `op = 6` in `leansys_fs_clone_or_link`). -/
def unlinkFile (path : String) : IO (SysResult Unit) := do
  let w ← rawFsCloneOrLink path "" 6
  match decodePackedWord w with
  | .ok _ => pure (.ok ())
  | .error e => pure (.error e)

/-- Copy-on-Write filesystem reflink (`ioctl(FICLONE)` on Linux, `clonefile(2)` on macOS; `op = 5`).
    Creates an independent writable `0644` destination without mutating the `0444` CAS blob's inode mode.
    Returns `.error .eopnotsupp` or `.error .exdev` when the underlying filesystem does not support CoW reflinks. -/
def reflinkFile (src dst : String) : IO (SysResult Unit) := do
  let w ← rawFsCloneOrLink src dst 5
  match decodePackedWord w with
  | .ok _ => pure (.ok ())
  | .error e => pure (.error e)

/-- Closed value-only return type universe (`Type`, NOT an open typeclass) for `MmapRegion.withView` / `MmapArena.withPayloadView`.
    Because `ViewSafeTy` is a closed inductive GADTs family (with zero constructors for `BorrowedSlice`, `ByteSource`,
    `BorrowedJsonTape`, `BorrowedRpcRequest`, `BorrowedHttpRequest`, or function closures `α → β`), NO external module
    can ever construct `ViewSafeTy BorrowedSlice` via notation, `instance`, `constructor`, or any safe Lean tactic! -/
inductive ViewSafeTy : Type → Type 1 where
  | unit      : ViewSafeTy Unit
  | bool      : ViewSafeTy Bool
  | nat       : ViewSafeTy Nat
  | int       : ViewSafeTy Int
  | uint8     : ViewSafeTy UInt8
  | uint16    : ViewSafeTy UInt16
  | uint32    : ViewSafeTy UInt32
  | uint64    : ViewSafeTy UInt64
  | usize     : ViewSafeTy USize
  | int32     : ViewSafeTy Int32
  | int64     : ViewSafeTy Int64
  | string    : ViewSafeTy String
  | byteArray : ViewSafeTy ByteArray
  | byteSlice : ViewSafeTy ByteSlice
  | errno     : ViewSafeTy Errno
  | option    : ViewSafeTy α → ViewSafeTy (Option α)
  | prod      : ViewSafeTy α → ViewSafeTy β → ViewSafeTy (α × β)
  | except    : ViewSafeTy ε → ViewSafeTy α → ViewSafeTy (Except ε α)
  | array     : ViewSafeTy α → ViewSafeTy (Array α)
  | list      : ViewSafeTy α → ViewSafeTy (List α)

/-- Convenience synthesis class backed by a closed `ViewSafeTy α` GADT witness: even if an external module writes
    `instance : ViewSafeRet BorrowedSlice := ...`, it MUST supply a `ViewSafeTy BorrowedSlice`, which is uninhabited (`Empty`)! -/
class ViewSafeRet (α : Type) : Type 1 where
  ty : ViewSafeTy α

instance : ViewSafeRet Unit := ⟨.unit⟩
instance : ViewSafeRet Bool := ⟨.bool⟩
instance : ViewSafeRet Nat := ⟨.nat⟩
instance : ViewSafeRet Int := ⟨.int⟩
instance : ViewSafeRet UInt8 := ⟨.uint8⟩
instance : ViewSafeRet UInt16 := ⟨.uint16⟩
instance : ViewSafeRet UInt32 := ⟨.uint32⟩
instance : ViewSafeRet UInt64 := ⟨.uint64⟩
instance : ViewSafeRet USize := ⟨.usize⟩
instance : ViewSafeRet Int32 := ⟨.int32⟩
instance : ViewSafeRet Int64 := ⟨.int64⟩
instance : ViewSafeRet String := ⟨.string⟩
instance : ViewSafeRet ByteArray := ⟨.byteArray⟩
instance : ViewSafeRet ByteSlice := ⟨.byteSlice⟩
instance : ViewSafeRet Errno := ⟨.errno⟩
instance [h : ViewSafeRet α] : ViewSafeRet (Option α) := ⟨.option h.ty⟩
instance [ha : ViewSafeRet α] [hb : ViewSafeRet β] : ViewSafeRet (α × β) := ⟨.prod ha.ty hb.ty⟩
instance [he : ViewSafeRet ε] [ha : ViewSafeRet α] : ViewSafeRet (Except ε α) := ⟨.except he.ty ha.ty⟩
instance [h : ViewSafeRet α] : ViewSafeRet (Array α) := ⟨.array h.ty⟩
instance [h : ViewSafeRet α] : ViewSafeRet (List α) := ⟨.list h.ty⟩

/-- Persistent `MAP_SHARED` arena handle (`baseAddr`, `lenBytes`) with `private` constructor & OS-mutex-synchronized
    `(closed, pins)` state (`Std.Mutex (Bool × Nat)`): external callers cannot forge addresses, enlarge `lenBytes`,
    clear `readOnly`, decrement `pins`, or race multi-threaded `mmapUnmap` against active pins. -/
structure MmapRegion where
  private mk ::
  private baseAddr : USize
  private lenBytes : USize
  private readOnly : Bool
  private state    : Std.Mutex (Bool × Nat)

namespace MmapRegion

@[inline] def byteLength (r : MmapRegion) : USize := r.lenBytes
@[inline] def isReadOnly (r : MmapRegion) : Bool := r.readOnly
@[inline] def isClosed (r : MmapRegion) : IO Bool := r.state.atomically do pure (← get).1

/-- Private OS-mutex pin helper (`pins > 0` blocks `mmapUnmap` across all `IO.asTask` threads while DMA or `withView` is active). -/
private def acquirePin (r : MmapRegion) : IO (SysResult USize) :=
  r.state.atomically do
    let (closed, pins) ← get
    if closed then
      return .error .einval
    set (false, pins + 1)
    return .ok r.baseAddr

/-- Private OS-mutex unpin helper paired exclusively with `acquirePin` inside `try ... finally`. -/
private def releasePin (r : MmapRegion) : IO Unit :=
  r.state.atomically do
    let (closed, pins) ← get
    set (closed, pins - 1)

/-- Scoped DMA pin over `[relOff, relOff + subLen)` of a live `MmapRegion`: validates bounds via `leansys_verify_borrowed_view`,
    holds an atomic pin throughout `k`, and takes a continuation returning `(SysResult α × Bool)` where the second boolean
    is `true` iff it is safe to release the pin now (`false` leaks the pin on abnormal kernel DMA wait failure to prevent `munmap` UAF). -/
def withPinnedAddrRetain {α : Type} (r : MmapRegion) (needWritable : Bool) (relOff subLen : Nat)
    (k : UInt64 → IO (SysResult α × Bool)) : IO (SysResult α) := do
  if needWritable && r.readOnly then
    return .error .einval
  match ← r.acquirePin with
  | .error e => return .error e
  | .ok base =>
    if Spec.verifyBorrowedView base.toUInt64 r.lenBytes.toUInt64 relOff.toUInt64 subLen.toUInt64 != 1 then
      r.releasePin
      return .error .einval
    let releaseRef ← IO.mkRef false
    try
      let (res, canRelease) ← k (base.toUInt64 + relOff.toUInt64)
      releaseRef.set canRelease
      return res
    finally
      if ← releaseRef.get then
        r.releasePin

/-- Scoped DMA pin over `[relOff, relOff + subLen)` of a live `MmapRegion`: validates bounds via `leansys_verify_borrowed_view`,
    holds an atomic pin throughout `k` so concurrent `mmapUnmap` fails closed, and never exposes manual `releasePin`. -/
def withPinnedAddr {α : Type} (r : MmapRegion) (needWritable : Bool) (relOff subLen : Nat)
    (k : UInt64 → IO (SysResult α)) : IO (SysResult α) :=
  r.withPinnedAddrRetain needWritable relOff subLen fun addr => do
    let res ← k addr
    return (res, true)

end MmapRegion

instance : Repr MmapRegion where
  reprPrec r _ := s!"MmapRegion(len={r.lenBytes}, ro={r.readOnly})"

/-- Create a persistent `MAP_SHARED` mapping of `fd` at `fileOffset` of size `lenBytes` (`mode = 4` in `leansys_write_all`). -/
def mmapMapShared (fd : Fd) (lenBytes : Nat) (fileOffset : Nat := 0) (readOnly : Bool := false) : IO (SysResult MmapRegion) := do
  if lenBytes == 0 || lenBytes.toUSize.toNat != lenBytes || fileOffset.toUSize.toNat != fileOffset || fd.raw >= 0x80000000 then
    return .error .einval
  let taggedFd : UInt32 := if readOnly then fd.raw ||| (0x80000000 : UInt32) else fd.raw
  let w ← rawWriteAll taggedFd ByteArray.empty fileOffset.toUSize lenBytes.toUSize 4
  match decodePackedWord w with
  | .error e => pure (.error e)
  | .ok addr =>
    if Spec.verifyBorrowedView addr lenBytes.toUInt64 0 lenBytes.toUInt64 == 1 then
      let st ← Std.Mutex.new (false, (0 : Nat))
      pure (.ok { baseAddr := addr.toUSize, lenBytes := lenBytes.toUSize, readOnly := readOnly, state := st })
    else
      let _ ← rawWriteAll 0 ByteArray.empty addr.toUSize lenBytes.toUSize 5
      pure (.error .einval)

/-- Unmap a persistent `MmapRegion` via `munmap(2)` (`mode = 5` in `leansys_write_all`),
    atomically checking `pins == 0` under OS mutex `reg.state` so active `withView`, `withPinnedAddr`, or
    `mmapRegion*` calls on any thread can never race against `munmap(2)`. -/
def mmapUnmap (reg : MmapRegion) : IO (SysResult Unit) := do
  let action ← reg.state.atomically do
    let (closed, pins) ← get
    if closed then
      return (0 : UInt8)
    if pins != 0 || reg.baseAddr == 0 || reg.lenBytes == 0 then
      return (1 : UInt8)
    set (true, 0)
    return (2 : UInt8)
  if action == 0 then
    return .ok ()
  if action == 1 then
    return .error .einval
  let w ← rawWriteAll 0 ByteArray.empty reg.baseAddr reg.lenBytes 5
  match decodePackedWord w with
  | .ok _ => pure (.ok ())
  | .error e => pure (.error e)

/-- Scoped zero-copy pure query over `[relOff, relOff + subLen)` of a live `MmapRegion`.
    Atomically pins `reg` during `k` (blocking concurrent `mmapUnmap`), takes a pure `BorrowedSlice → α` function
    so `BorrowedSlice` can never be stashed in an `IO.Ref`, and restricts `α` via private `[ViewSafeRet α]` so
    neither `BorrowedSlice`/`ByteSource` nor closures can escape the scope. -/
def MmapRegion.withView {α : Type} [ViewSafeRet α] (reg : MmapRegion) (relOff : Nat := 0) (subLen : Nat := reg.byteLength.toNat)
    (k : BorrowedSlice → α) : IO (SysResult α) := do
  match ← reg.acquirePin with
  | .error e => return .error e
  | .ok base =>
    try
      let some full := BorrowedSlice.mkChecked? base reg.lenBytes
        | return .error .einval
      let some sub := full.subView? relOff subLen
        | return .error .einval
      return .ok (k sub)
    finally
      reg.releasePin

/-- Effectful `__ATOMIC_ACQUIRE` 32-bit aligned load at `relOff` inside a live `MmapRegion`. -/
def mmapAtomicLoadU32 (reg : MmapRegion) (relOff : Nat) : IO (SysResult UInt32) := do
  if (relOff % 4) != 0 then
    return .error .einval
  match ← reg.acquirePin with
  | .error e => return .error e
  | .ok base =>
    try
      if Spec.verifyBorrowedView base.toUInt64 reg.lenBytes.toUInt64 relOff.toUInt64 4 != 1 then
        return .error .einval
      let v ← rawPtrLoadIO base reg.lenBytes relOff.toUSize 4
      return .ok v.toUInt32
    finally
      reg.releasePin

/-- Effectful `__ATOMIC_ACQUIRE` 64-bit aligned load at `relOff` inside a live `MmapRegion`. -/
def mmapAtomicLoadU64 (reg : MmapRegion) (relOff : Nat) : IO (SysResult UInt64) := do
  if (relOff % 8) != 0 then
    return .error .einval
  match ← reg.acquirePin with
  | .error e => return .error e
  | .ok base =>
    try
      if Spec.verifyBorrowedView base.toUInt64 reg.lenBytes.toUInt64 relOff.toUInt64 8 != 1 then
        return .error .einval
      let v ← rawPtrLoadIO base reg.lenBytes relOff.toUSize 8
      return .ok v
    finally
      reg.releasePin

/-- Write `ba` into `[relOff, relOff + ba.size)` of a writable live `MmapRegion` with `__ATOMIC_RELEASE` store/fence (`mode = 8`). -/
def mmapRegionWrite (reg : MmapRegion) (relOff : Nat) (ba : ByteArray) : IO (SysResult Nat) := do
  if reg.readOnly || relOff >= 0x100000000 then
    return .error .einval
  match ← reg.acquirePin with
  | .error e => return .error e
  | .ok base =>
    try
      if Spec.verifyBorrowedView base.toUInt64 reg.lenBytes.toUInt64 relOff.toUInt64 ba.size.toUInt64 != 1 then
        return .error .einval
      let w ← rawWriteAll relOff.toUInt32 ba base ba.size.toUSize 8
      match decodePackedWord w with
      | .ok n => pure (.ok n.toNat)
      | .error e => pure (.error e)
    finally
      reg.releasePin

/-- Read `len` bytes from `[relOff, relOff + len)` of a live `MmapRegion` with `__ATOMIC_ACQUIRE` fence (`tg = 1` in `leansys_pread_ba`). -/
def mmapRegionRead (reg : MmapRegion) (relOff : Nat) (len : Nat) : IO ByteArray := do
  if relOff >= 0x100000000 then
    return ByteArray.empty
  match ← reg.acquirePin with
  | .error _ => return ByteArray.empty
  | .ok base =>
    try
      let base64 := base.toUInt64
      if base64 >= (1 : UInt64) <<< 62 ||
         Spec.verifyBorrowedView base64 reg.lenBytes.toUInt64 relOff.toUInt64 len.toUInt64 != 1 then
        return ByteArray.empty
      let tagged : UInt64 := ((1 : UInt64) <<< 62) ||| base64
      rawPreadBa relOff.toUInt32 tagged len.toUSize
    finally
      reg.releasePin

/-- Linux `io_uring_setup(entries, paramsBuf)` (`mode = 6` in `leansys_write_all`).
    `paramsBuf` must be a 120-byte zeroed `ByteArray`; on success returns `(ringFd, populatedParamsBuf)`. -/
def ioUringSetupRaw (entries : UInt32) : IO (SysResult (Fd × ByteArray)) := do
  if entries == 0 || entries > 4096 || (entries &&& (entries - 1)) != 0 then
    return .error .einval
  let mut params := ByteArray.emptyWithCapacity 120
  for _ in [0:120] do
    params := params.push 0
  let w ← rawWriteAll entries params 0 120 6
  match decodePackedWord w with
  | .error e => pure (.error e)
  | .ok fdWord =>
    match decodeFdWord fdWord with
    | .error e => pure (.error e)
    | .ok fd => pure (.ok (fd, params))

/-- Linux `io_uring_enter(ringFd, toSubmit, minComplete, flags)` (`mode = 7` in `leansys_write_all`). -/
def ioUringEnterRaw (ringFd : Fd) (toSubmit minComplete : UInt32) (flags : UInt16 := 1) : IO (SysResult UInt32) := do
  if ringFd.raw >= 0x10000 then
    return .error .einval
  let packedFdFlags : UInt32 := (ringFd.raw &&& (0xFFFF : UInt32)) ||| (flags.toUInt32 <<< 16)
  let w ← rawWriteAll packedFdFlags ByteArray.empty toSubmit.toUSize minComplete.toUSize 7
  match decodePackedWord w with
  | .error e => pure (.error e)
  | .ok submitted => pure (.ok submitted.toUInt32)

/-- Multi-FD readiness multiplexer (`poll(2)`, `mode = 9` in `leansys_write_all`) over up to 62 descriptors.
    Packs 4-byte LE `fd` words + 64-bit `pollOutMask` (`off`), letting the C shim populate host-native `POLLIN`/`POLLOUT`
    fields without endianness assumptions, and returns ready indices or `.ok #[]` on timeout (`EAGAIN`). -/
def pollFdSet (fds : Array Fd) (timeoutMs : UInt32 := 50) (pollOutMask : UInt64 := 0) : IO (SysResult (Array Nat)) := do
  if fds.size == 0 then
    return .ok #[]
  if fds.size > 62 || Spec.verifyPollInterest fds.size.toUInt32 62 0 1 0 (timeoutMs + 1) != 1 then
    return .error .einval
  let mut buf := ByteArray.emptyWithCapacity (fds.size * 4)
  for idx in [0:fds.size] do
    let raw := (fds[idx]!).raw
    buf := buf.push (raw &&& 0xFF).toUInt8
    buf := buf.push ((raw >>> 8) &&& 0xFF).toUInt8
    buf := buf.push ((raw >>> 16) &&& 0xFF).toUInt8
    buf := buf.push ((raw >>> 24) &&& 0xFF).toUInt8
  let w ← rawWriteAll timeoutMs buf pollOutMask.toUSize fds.size.toUSize 9
  match decodePackedWord w with
  | .error .eagain => pure (.ok #[])
  | .error e => pure (.error e)
  | .ok mask =>
    let mut ready : Array Nat := #[]
    for idx in [0:fds.size] do
      if ((mask >>> idx.toUInt64) &&& 1) == 1 then
        ready := ready.push idx
    pure (.ok ready)

/-- Validate an absolute `AF_UNIX` path via `leansys_verify_unix_path_bounds`. -/
@[inline]
def checkUnixPath (socketPath : String) : Bool := Id.run do
  let utf8 := socketPath.toUTF8
  let startsSlash := utf8.size > 0 && utf8.get! 0 == 47
  let mut noNull : UInt8 := 1
  for i in [0:utf8.size] do
    if utf8.get! i == 0 then
      noNull := 0
  return startsSlash && Spec.verifyUnixPathBounds utf8.size.toUInt64 noNull == 1

/-- Bind and listen on an `AF_UNIX` `SOCK_STREAM | SOCK_CLOEXEC` domain socket (`port = 0` in `leansys_net_listen`). -/
def unixListen (socketPath : String) (backlog : UInt32 := 64) : IO (SysResult Fd) := do
  if !checkUnixPath socketPath then
    return .error .einval
  let w ← rawNetListen socketPath 0 (if backlog == 0 then 16 else backlog)
  match decodePackedWord w with
  | .error e => pure (.error e)
  | .ok packed => pure (decodeFdWord (packed &&& 0xFFFFFFFF))

/-- Connect an `AF_UNIX` `SOCK_STREAM | SOCK_CLOEXEC` client socket (`port = 0, backlog = 0` in `leansys_net_listen`). -/
def unixConnect (socketPath : String) : IO (SysResult Fd) := do
  if !checkUnixPath socketPath then
    return .error .einval
  let w ← rawNetListen socketPath 0 0
  match decodePackedWord w with
  | .error e => pure (.error e)
  | .ok fdWord => pure (decodeFdWord fdWord)

/-- Spawn an isolated process group (`setpgid(0, 0)`) atomically placing the child into `cgroupProcsPath` (`cgroup v2`
    `cgroup.procs`) and optionally applying Landlock (`roPath`, `rwPath`) in the child BEFORE `execve`.
    If `cgroupProcsPath` cannot be opened or written, the child fails closed with exit status `126`. -/
def spawnProcessGroupWithCgroupAndLandlock (cmd : String) (args : Array String)
    (cgroupProcsPath : String := "") (roPath : String := "") (rwPath : String := "")
    (confineLandlock : Bool := false) : IO (SysResult ChildGroup) := do
  let hasCg := !cgroupProcsPath.isEmpty
  let fullArgs := if hasCg then #[cgroupProcsPath] ++ args else args
  let flags : UInt8 := (if confineLandlock then 1 else 0) ||| (if hasCg then 2 else 0)
  let w ← rawSpawnGroup cmd fullArgs roPath rwPath flags
  match decodePackedWord w with
  | .ok pid => pure (.ok ⟨pid.toUInt32⟩)
  | .error e => pure (.error e)

/-! ## Wave 2b — `AF_UNIX` peer-credential auth gate -/

/-- Peer credential triple. `uid`/`gid` are portable; `pid?` is `none` on Darwin `LOCAL_PEERCRED`
    (which yields only `{ uid, gid }`) and `some pid` on Linux `SO_PEERCRED` or Darwin `LOCAL_PEERPID`. -/
structure PeerCred where
  uid  : UInt32
  gid  : UInt32
  pid? : Option UInt32

/-- **Bit-63-safe uid word.** A `UInt32` lives in bits 31–0; bit 63 stays 0, so
    `decodePackedWord` never treats a uid (including Darwin `nobody = 4294967294`) as an error. -/
def packUid32 (u : UInt32) : UInt64 := u.toUInt64

/-- **Sorry-free:** every `UInt32` uid `0..0xFFFFFFFF` clears bit 63, so it roundtrips
    through `decodePackedWord` as `.ok`. -/
theorem packUid32_no_error_collision (u : UInt32) : (u.toUInt64 &&& ((1 : UInt64) <<< (63 : UInt64))) = 0 := by
  refine UInt64.toNat_inj.mp ?_
  rw [UInt64.toNat_and, UInt64.toNat_shiftLeft]
  simp
  apply Nat.eq_of_testBit_eq
  intro i
  have hmask : (2 ^ 63).testBit i = decide (63 = i) := Nat.testBit_two_pow (n := 63) (m := i)
  rw [Nat.testBit_and, hmask, Nat.zero_testBit]
  by_cases h : 63 = i
  · subst h
    simp
    exact Nat.testBit_lt_two_pow (Nat.lt_trans (UInt32.toNat_lt u) (by decide : 2 ^ 32 < 2 ^ 63))
  · simp [h]

/-! ### Pinned v2 C leaf FFI surface (`bit 63` = error flag, one `UInt32` payload in bits 31–0) -/

@[extern "leansys_unix_peercred_uid"]
opaque c_unixPeercredUid (fd : UInt32) : IO UInt64

@[extern "leansys_unix_peercred_pid"]
opaque c_unixPeercredPid (fd : UInt32) : IO UInt64

@[extern "leansys_mux_create"]
opaque c_muxCreate (cap : UInt32) : IO UInt64

@[extern "leansys_mux_ctl"]
opaque c_muxCtl (mfd whatFd op : UInt32) (events : UInt64) : IO UInt64

@[extern "leansys_mux_wait"]
opaque c_muxWait (mfd : UInt32) (out : ByteArray) (maxEv : UInt32) (timeoutMs : UInt32) : IO UInt64

@[extern "leansys_unix_socketpair"]
opaque c_unixSocketpair (typ : UInt32) : IO UInt64

@[extern "leansys_shutdown"]
opaque c_shutdown (fd how : UInt32) : IO UInt64

@[extern "leansys_pipe_cloexec"]
opaque c_pipeCloexec : IO UInt64

/-- Bit 32 of a pid word: `1` means the low 32 bits are `some pid`, `0` means `none`. -/
def pidBit32 (w : UInt64) : Bool := (w &&& ((1 : UInt64) <<< (32 : UInt64))) != 0

/-- Read peer credentials for a connected `AF_UNIX` fd via the two bit-63-safe leaves.
    `decodePackedWord` turns bit 63 into `SysResult`. The uid word carries one `UInt32` in
    bits 31–0. The pid word uses bit 32 as the `Option` tag. `gid` is not on this surface
    (the gate keys only on `uid`). -/
def peerCred (fd : Fd) : IO (SysResult PeerCred) := do
  match decodePackedWord (← c_unixPeercredUid fd.raw) with
  | .error e => pure (.error e)
  | .ok uw =>
    match decodePackedWord (← c_unixPeercredPid fd.raw) with
    | .error e => pure (.error e)
    | .ok pw =>
      let pid? := if pidBit32 pw then some pw.toUInt32 else none
      pure (.ok { uid := uw.toUInt32, gid := 0, pid? := pid? })

/-- Auth gate: accept only if the peer uid matches the expected uid (**fail-closed** on read error). -/
def peerUidAllowed (cred : SysResult PeerCred) (expectedUid : UInt32) : Bool :=
  match cred with
  | .ok c => c.uid == expectedUid
  | .error _ => false

/-- **Frozen target obligation (Wave 2b) — single `↔` uid gate.** Acceptance holds exactly when the
    result is `.ok c` and `c.uid` equals the expected uid (fail-closed on `.error`). -/
theorem uidGate_iff (cred : SysResult PeerCred) (u : UInt32) :
    peerUidAllowed cred u = true ↔ ∃ c, cred = .ok c ∧ c.uid = u := by
  cases cred with
  | error e => simp [peerUidAllowed]
  | ok c => simp [peerUidAllowed, beq_iff_eq]

end LeanSys.Posix
