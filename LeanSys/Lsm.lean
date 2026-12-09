/-
  LeanSys.Lsm: Sorted-String Table (SST) & 64-Bit Bloom Filter Storage Engine
  (`0 import Lean`, `0 sorryAx`)
  - Flushes `LeanSys.Store.Handle` live keys into an immutable sorted SST file (`state.sst`)
  - 24-byte SST footer: `magic : UInt32 := 0x4C535354 ("LSST")`, `numEntries : UInt32`,
    `indexOff : UInt64`, `bloomMask : UInt64`
  - Every `openSst` and `sstGet?` is gated by `LeanSys.Spec.verifySstBlock` (`leansys_verify_sst_block`)
  - O(1) Bloom negative filter + O(log N) binary search over sorted key slices
-/
import LeanSys.Spec
import LeanSys.Posix
import LeanSys.Hash
import LeanSys.Store

namespace LeanSys.Lsm

open LeanSys.Spec
open LeanSys.Posix
open LeanSys.Hash
open LeanSys.Store

/-- Indexed entry inside an immutable SST image (`keyOff`/`keyLen` locate the key bytes in `rawBuf`). -/
structure SstIndexEntry where
  key    : String
  keyOff : Nat
  keyLen : Nat
  valOff : Nat
  valLen : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Opened SST table with verified footer, 64-bit Bloom filter mask, and sorted directory. -/
structure SstTable where
  path      : String
  rawBuf    : ByteArray
  bloomMask : UInt64
  entries   : Array SstIndexEntry
  deriving Inhabited

/-- Memcmp order on byte lists: first differing byte, then the shorter list. -/
def listBytesLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true
    else if y < x then false
    else listBytesLt xs ys

/-- Three-way memcmp. Proofs only; compiled code uses `baCmpGo`. -/
def listCmp : List UInt8 → List UInt8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x < y then .lt else if y < x then .gt else listCmp xs ys

/-- Zero-allocation memcmp. `termination_by a.size - i`. -/
def baCmpGo (a b : ByteArray) (i : Nat) : Ordering :=
  if ha : i < a.size then
    if hb : i < b.size then
      if a[i] < b[i] then .lt else if b[i] < a[i] then .gt else baCmpGo a b (i + 1)
    else .gt
  else if i < b.size then .lt else .eq
termination_by a.size - i

/-- Byte-order (memcmp) less-than on UTF-8 keys. The kernel list order and the
    zero-allocation scan are the same function (`keyBytesLt_eq_fast`). -/
def keyBytesLt (a b : ByteArray) : Bool :=
  baCmpGo a b 0 == .lt

/-- Compare `a` with the clamped window `b[bStart, bStart + bLen)`. No `List`, no `extract`. -/
def baSliceCmpGo (a b : ByteArray) (bStart bLen i : Nat) (_hb : bStart + bLen ≤ b.size) : Ordering :=
  if ha : i < a.size then
    if hi : i < bLen then
      if a[i] < b[bStart + i] then .lt
      else if b[bStart + i] < a[i] then .gt
      else baSliceCmpGo a b bStart bLen (i + 1) _hb
    else .gt
  else if i < bLen then .lt else .eq
termination_by a.size - i

namespace SstTable

/-- Flush all live `(key, value)` pairs from `Store.Handle` into an immutable sorted SST file at `sstPath`.
    Single pre-sized buffer, byte-order sort, footer gated by `verifySstBlock`. -/
def flushStore (st : Store.Handle) (sstPath : String) : IO (SysResult SstTable) := do
  let pairs := (st.kv.fold (fun acc k v => acc.push (k, k.toUTF8, v)) (Array.mkEmpty st.kv.size)).qsort
    (fun a b => keyBytesLt a.2.1 b.2.1)
  let mut cap := 24
  for (_, kb, v) in pairs do
    cap := cap + 12 + kb.size + v.size
  let mut buf := ByteArray.emptyWithCapacity cap
  let mut bloom : UInt64 := 0
  for (k, _, v) in pairs do
    bloom := bloomInsert bloom (xxh64String k)
    buf := v.copySlice 0 buf buf.size v.size false
  let indexOff := buf.size
  let mut entries : Array SstIndexEntry := Array.mkEmpty pairs.size
  let mut vOff := 0
  for (k, kb, v) in pairs do
    buf := pushUInt32LE buf kb.size.toUInt32
    buf := pushUInt32LE buf vOff.toUInt32
    buf := pushUInt32LE buf v.size.toUInt32
    let kOff := buf.size
    buf := kb.copySlice 0 buf buf.size kb.size false
    entries := entries.push { key := k, keyOff := kOff, keyLen := kb.size, valOff := vOff, valLen := v.size }
    vOff := vOff + v.size
  let footerOff := buf.size.toUInt64
  buf := pushUInt32LE buf sstMagic
  buf := pushUInt32LE buf entries.size.toUInt32
  buf := pushUInt64LE buf indexOff.toUInt64
  buf := pushUInt64LE buf bloom
  if verifySstBlock sstMagic entries.size.toUInt32 indexOff.toUInt64 footerOff buf.size.toUInt64 bloom != 1 then
    return .error .einval
  let tmpPath := sstPath ++ ".tmp"
  match ← withFd tmpPath 4 (fun fd => writeAll fd buf true) with
  | .error e => pure (.error e)
  | .ok _ =>
    match ← atomicRename tmpPath sstPath with
    | .error e => pure (.error e)
    | .ok () => pure (.ok { path := sstPath, rawBuf := buf, bloomMask := bloom, entries := entries })

/-- Backwards-compatible name for `flushStore`. -/
@[inline]
def flushFromStore (st : Store.Handle) (sstPath : String) : IO (SysResult SstTable) :=
  flushStore st sstPath

/-- Open and verify an SST file from disk, gated by `leansys_verify_sst_block`. -/
def openSst (sstPath : String) : IO (SysResult SstTable) := do
  match ← withFd sstPath 0 (fun fd => do
    let buf ← preadByteArray fd 0 67108864
    pure (.ok buf)) with
  | .error e => pure (.error e)
  | .ok buf =>
    if buf.size < 24 then
      return .error .eio
    let footerOff := buf.size - 24
    let magic := readUInt32LE buf footerOff
    let numEntries := readUInt32LE buf (footerOff + 4)
    let indexOff := readUInt64LE buf (footerOff + 8)
    let bloom := readUInt64LE buf (footerOff + 16)
    if verifySstBlock magic numEntries indexOff footerOff.toUInt64 buf.size.toUInt64 bloom != 1 then
      return .error .einval
    let mut entries : Array SstIndexEntry := Array.mkEmpty numEntries.toNat
    let mut p := indexOff.toNat
    for _ in [0:numEntries.toNat] do
      if p + 12 > footerOff then
        return .error .eio
      let kLen := (readUInt32LE buf p).toNat
      let vOff := (readUInt32LE buf (p + 4)).toNat
      let vLen := (readUInt32LE buf (p + 8)).toNat
      if p + 12 + kLen > footerOff || vOff + vLen > indexOff.toNat then
        return .error .eio
      match String.fromUTF8? (buf.extract (p + 12) (p + 12 + kLen)) with
      | none => return .error .eio
      | some kStr =>
        if h : entries.size > 0 then
          let prev := entries[entries.size - 1]
          let prevStop := Nat.min (prev.keyOff + prev.keyLen) buf.size
          let prevStart := Nat.min prev.keyOff prevStop
          if baSliceCmpGo kStr.toUTF8 buf prevStart (prevStop - prevStart) 0
              (by rw [Nat.add_sub_cancel' (Nat.min_le_right _ _)]; exact Nat.min_le_right _ _) != .gt then
            return .error .eio
        entries := entries.push { key := kStr, keyOff := p + 12, keyLen := kLen, valOff := vOff, valLen := vLen }
      p := p + 12 + kLen
    return .ok { path := sstPath, rawBuf := buf, bloomMask := bloom, entries := entries }

/-- Query a key: 64-bit Bloom filter in O(1), then O(log N) binary search.
    Comparisons use the native `String` equality / order (`lean_string_dec_eq` / `lean_string_dec_lt`,
    UTF-8 byte order), which `openSst` has checked agrees with the on-disk `keyBytesLt` order. -/
def get? (tbl : SstTable) (key : String) : Option ByteSlice := Id.run do
  if !bloomContains tbl.bloomMask (xxh64String key) then
    return none
  let es := tbl.entries
  let mut lo : Nat := 0
  let mut hi : Nat := es.size
  while lo < hi do
    let mid := (lo + hi) >>> 1
    let e := es[mid]!
    if e.key == key then
      return if e.valOff + e.valLen ≤ tbl.rawBuf.size then
        some { ba := tbl.rawBuf, off := e.valOff, len := e.valLen } else none
    else if e.key < key then lo := mid + 1
    else hi := mid
  return none

/-- Compatibility alias for `get?`. -/
@[inline]
def getSlice? (tbl : SstTable) (key : String) : Option ByteSlice :=
  get? tbl key

/-- Lookup a UTF-8 string value by `key` in `SstTable`. -/
@[inline]
def getString? (tbl : SstTable) (key : String) : Option String :=
  (get? tbl key).map ByteSlice.toStringLossy

/-- One directory record, or `none` when the frame, UTF-8, or strict-`<` check fails. -/
def parseSstRecord? (buf : ByteArray) (baseOff p : Nat) (prev : Option String) :
    Option (SstIndexEntry × Nat × String) :=
  if p + 12 > buf.size then none
  else
    let kLen := (LeanSys.Store.readUInt32LE buf p).toNat
    let vOff := (LeanSys.Store.readUInt32LE buf (p + 4)).toNat
    let vLen := (LeanSys.Store.readUInt32LE buf (p + 8)).toNat
    if p + 12 + kLen > buf.size then none
    else
      match String.fromUTF8? (buf.extract (p + 12) (p + 12 + kLen)) with
      | none => none
      | some kStr =>
        match prev with
        | some pk =>
          if keyBytesLt pk.toUTF8 kStr.toUTF8 then
            some ({ key := kStr, keyOff := baseOff + p + 12,
                     keyLen := kLen, valOff := vOff, valLen := vLen },
                   p + 12 + kLen, kStr)
          else none
        | none =>
          some ({ key := kStr, keyOff := baseOff + p + 12,
                   keyLen := kLen, valOff := vOff, valLen := vLen },
                 p + 12 + kLen, kStr)

/-- Decode `fuel` directory records starting at byte `p`, rejecting unsorted or duplicate keys. -/
def parseSstDirectoryFrom? (buf : ByteArray) (baseOff : Nat) :
    Nat → Nat → Option String → Array SstIndexEntry → Option (Array SstIndexEntry)
  | 0, _, _, entries => some entries
  | fuel + 1, p, prev, entries =>
    match parseSstRecord? buf baseOff p prev with
    | none => none
    | some (e, p', kStr) =>
      parseSstDirectoryFrom? buf baseOff fuel p' (some kStr) (entries.push e)

/-- Pure directory parser: decode `numEntries` `(kLen, vOff, vLen, key)` records from a resident
    index buffer, with key offsets rebased to `baseOff` (= `indexOff`). Returns `none` on every
    framing/UTF-8 failure **and** whenever a key is not *strictly* `<` its predecessor. -/
def parseSstDirectory? (buf : ByteArray) (baseOff numEntries : Nat) : Option (Array SstIndexEntry) :=
  parseSstDirectoryFrom? buf baseOff numEntries 0 none #[]

/-- Directory entries are strictly increasing under `String` order, the frozen §3.2
    contract. `stringLt_iff_keyBytesLt` shows this is the order `keyBytesLt` checks. -/
def SstSorted (entries : Array SstIndexEntry) : Prop :=
  ∀ (i j : Nat) (hi : i < entries.size) (hj : j < entries.size),
    i < j → entries[i].key < entries[j].key

/-- Bytes of a borrowed slice, used only by the kernel proofs. -/
def sliceBytes (k : LeanSys.Posix.ByteSlice) : List UInt8 :=
  k.toByteArray.data.toList

private def sliceStop (k : LeanSys.Posix.ByteSlice) : Nat := Nat.min (k.off + k.len) k.ba.size

private def sliceStart (k : LeanSys.Posix.ByteSlice) : Nat := Nat.min k.off (sliceStop k)

private def sliceEff (k : LeanSys.Posix.ByteSlice) : Nat := sliceStop k - sliceStart k

/-- Zero-allocation compare of a directory key against a borrowed slice. -/
def compareEntryKeySlice (e : SstIndexEntry) (k : LeanSys.Posix.ByteSlice) : Ordering :=
  baSliceCmpGo e.key.toUTF8 k.ba (sliceStart k) (sliceEff k) 0 (by
    have hle : sliceStart k ≤ sliceStop k := Nat.min_le_right _ _
    rw [sliceEff, Nat.add_sub_cancel' hle]
    exact Nat.min_le_right _ _)

/-- Reference binary search directly over a borrowed `ByteSlice` key (returns matching index). -/
def bsearchDirFrom (entries : Array SstIndexEntry) (k : LeanSys.Posix.ByteSlice)
    (lo hi : Nat) : Option Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if hmid : mid < entries.size then
      let ord := compareEntryKeySlice entries[mid] k
      if hEq : ord == .eq then some mid
      else
        if hLt : ord == .lt then bsearchDirFrom entries k (mid + 1) hi
        else bsearchDirFrom entries k lo mid
    else none
  else none
termination_by hi - lo
decreasing_by all_goals omega

def bsearchDir (entries : Array SstIndexEntry) (k : LeanSys.Posix.ByteSlice) : Option Nat :=
  bsearchDirFrom entries k 0 entries.size

private def bsearchFuel (entries : Array SstIndexEntry) (k : LeanSys.Posix.ByteSlice)
    (fuel lo hi : Nat) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if h : lo < hi then
      let mid := (lo + hi) / 2
      if hmid : mid < entries.size then
        let ord := compareEntryKeySlice entries[mid] k
        match ord == .eq, ord == .lt with
        | true, _ => some mid
        | false, true => bsearchFuel entries k fuel (mid + 1) hi
        | false, false => bsearchFuel entries k fuel lo mid
      else none
    else none

/-- Borrowed lookup: `bsearchDir` on a `ByteSlice` key, then a `ByteSource` value span. -/
def getFromSource? (dir : Array SstIndexEntry) (src : LeanSys.Posix.ByteSource)
    (key : LeanSys.Posix.ByteSlice) : Option LeanSys.Posix.ByteSource :=
  (bsearchDir dir key).bind fun idx =>
    (dir[idx]?).bind fun e => src.subSource? e.valOff e.valLen

/-- Every directory entry's value span lies in bounds of `src`. -/
def SstEntriesInBounds (dir : Array SstIndexEntry) (src : LeanSys.Posix.ByteSource) : Prop :=
  ∀ (i : Nat) (hi : i < dir.size), (src.subSource? dir[i].valOff dir[i].valLen).isSome = true

/-- Open an SST file in true index-only lazy mode (`rawBuf := ByteArray.empty`, `0 B` resident value RAM).
    Reads ONLY the 24-byte footer and the `[indexOff, footerOff)` directory slice via positional `preadByteArray`
    (never calling `openSst` or reading `[0, indexOff)` value pages into memory), gated by `verifySstBlock`
    and `verifyIosJetsamBudget`. -/
def openSstLazy (sstPath : String) : IO (SysResult SstTable) := do
  let fileLenOpt : Option Nat ← try
    let m ← (System.FilePath.mk sstPath).metadata
    pure (some m.byteSize.toNat)
  catch _ =>
    pure none
  let some fileLen := fileLenOpt | return .error .enoent
  if fileLen < 24 then
    return .error .eio
  let footerOff := fileLen - 24
  withFd sstPath 0 fun fd => do
    let footerBuf ← preadByteArray fd footerOff.toUInt64 24
    if footerBuf.size != 24 then
      return .error .eio
    let magic := readUInt32LE footerBuf 0
    let numEntries := readUInt32LE footerBuf 4
    let indexOff := readUInt64LE footerBuf 8
    let bloom := readUInt64LE footerBuf 16
    if verifySstBlock magic numEntries indexOff footerOff.toUInt64 fileLen.toUInt64 bloom != 1 then
      return .error .einval
    let idxLen := footerOff - indexOff.toNat
    let alignedIdxAlloc : UInt64 := (((idxLen + 24 + 16383) / 16384) * 16384).toUInt64
    if verifyIosJetsamBudget 0 alignedIdxAlloc 268435456 16383 0 != 1 then
      return .error .enospc
    let idxBuf ← preadByteArray fd indexOff idxLen
    if idxBuf.size != idxLen then
      return .error .eio
    let some entries := parseSstDirectory? idxBuf indexOff.toNat numEntries.toNat
      | return .error .eio
    let mut bad := false
    for e in entries do
      if e.valOff + e.valLen > indexOff.toNat then
        bad := true
    if bad then
      return .error .eio
    return .ok { path := sstPath, rawBuf := ByteArray.empty, bloomMask := bloom, entries := entries }

/-- Load an SST entry's value bytes from resident `rawBuf` when available, or via `preadByteArray`
    when the `SstTable` was opened with `openSstLazy` (`rawBuf.isEmpty`). Fails closed with `.eio`
    on short/corrupted reads so compaction and lazy search never silently drop keys. -/
def readEntryValue (tbl : SstTable) (e : SstIndexEntry) : IO (SysResult ByteArray) := do
  if !tbl.rawBuf.isEmpty then
    if verifySliceBounds e.valOff.toUInt64 e.valLen.toUInt64 tbl.rawBuf.size.toUInt64 == 1 then
      return .ok (tbl.rawBuf.extract e.valOff (e.valOff + e.valLen))
    else
      return .error .eio
  else if e.valLen == 0 then
    if tbl.path.isEmpty then return .error .einval
    else return .ok ByteArray.empty
  else
    if tbl.path.isEmpty then
      return .error .einval
    match ← withFd tbl.path 0 (fun fd => do
      let b ← preadByteArray fd e.valOff.toUInt64 e.valLen
      if verifySliceBounds 0 e.valLen.toUInt64 b.size.toUInt64 == 1 &&
         verifySliceBounds 0 b.size.toUInt64 e.valLen.toUInt64 == 1 then
        pure (.ok b)
      else
        pure (.error .eio)) with
    | .ok b => return .ok b
    | .error err => return .error err

/-- Lookup a value by `key` in `SstTable` on resident or lazy (`openSstLazy`) handles, distinguishing
    clean key absence (`.ok none`) from short/corrupt disk read failures (`.error .eio`). -/
def getLazyResult (tbl : SstTable) (key : String) : IO (SysResult (Option ByteArray)) := do
  if !bloomContains tbl.bloomMask (xxh64String key) then
    return .ok none
  let es := tbl.entries
  let mut lo : Nat := 0
  let mut hi : Nat := es.size
  let mut found? : Option SstIndexEntry := none
  while lo < hi do
    let mid := (lo + hi) >>> 1
    let e := es[mid]!
    if e.key == key then
      found? := some e
      lo := hi
    else if e.key < key then lo := mid + 1
    else hi := mid
  match found? with
  | none => return .ok none
  | some e =>
    match ← readEntryValue tbl e with
    | .ok b => return .ok (some b)
    | .error err => return .error err

/-- Lookup a value by `key` in `SstTable`, using in-memory `rawBuf` when resident or lazy `preadByteArray`
    when opened via `openSstLazy`. -/
def getLazyIO? (tbl : SstTable) (key : String) : IO (Option ByteArray) := do
  match ← getLazyResult tbl key with
  | .ok v? => return v?
  | .error _ => return none

/-- Atomically flush `st` into a sorted SST file at `sstPath` and compact the WAL,
    returning the compacted `(Store.Handle × SstTable)` pair. -/
def flushAndCompactStore (st : Store.Handle) (sstPath : String) : IO (SysResult (Store.Handle × SstTable)) := do
  match ← flushStore st sstPath with
  | .error e => pure (.error e)
  | .ok tbl =>
    match ← Store.compact st with
    | .error e => pure (.error e)
    | .ok stCompacted => pure (.ok (stCompacted, tbl))

/-- Explicit 5-byte LSM tombstone sentinel (`0xFF 0x00 'D' 'E' 'L'`), matching `LeanSys.Table.tombstoneMarker`. -/
@[inline]
private def isSstTombstoneBytes (ba : ByteArray) (off len : Nat) : Bool :=
  len == 5 && verifySliceBounds off.toUInt64 5 ba.size.toUInt64 == 1 &&
  ba.get! off == 0xFF &&
  ba.get! (off + 1) == 0x00 &&
  ba.get! (off + 2) == 0x44 &&
  ba.get! (off + 3) == 0x45 &&
  ba.get! (off + 4) == 0x4C

/-- Maximum SST file size (`64 MiB`), matching `openSst`'s bounded resident read cap
    and ensuring 32-bit `kLen`/`vOff`/`vLen`/`numEntries` directory fields never wrap. -/
def maxSstFileBytes : Nat := 67108864

/-- Write a pre-sorted, deduplicated array of `(key, keyUtf8, valBytes)` entries into an immutable SST file at `outPath`,
    gated by `maxSstFileBytes`, `leansys_verify_sst_block`, and atomic `rename`. -/
def writeSortedPairs (pairs : Array (String × ByteArray × ByteArray)) (outPath : String) : IO (SysResult SstTable) := do
  if verifySliceBounds 0 pairs.size.toUInt64 0xFFFFFFFF != 1 then
    return .error .enospc
  let mut cap := 24
  for (_, kb, v) in pairs do
    if verifySliceBounds 0 kb.size.toUInt64 maxSstFileBytes.toUInt64 != 1 ||
       verifySliceBounds 0 v.size.toUInt64 maxSstFileBytes.toUInt64 != 1 ||
       verifySliceBounds cap.toUInt64 (12 + kb.size + v.size).toUInt64 maxSstFileBytes.toUInt64 != 1 then
      return .error .enospc
    cap := cap + 12 + kb.size + v.size
  let mut buf := ByteArray.emptyWithCapacity cap
  let mut bloom : UInt64 := 0
  for (k, _, v) in pairs do
    bloom := bloomInsert bloom (xxh64String k)
    buf := v.copySlice 0 buf buf.size v.size false
  let indexOff := buf.size
  let mut entries : Array SstIndexEntry := Array.mkEmpty pairs.size
  let mut vOff := 0
  for (k, kb, v) in pairs do
    buf := pushUInt32LE buf kb.size.toUInt32
    buf := pushUInt32LE buf vOff.toUInt32
    buf := pushUInt32LE buf v.size.toUInt32
    let kOff := buf.size
    buf := kb.copySlice 0 buf buf.size kb.size false
    entries := entries.push { key := k, keyOff := kOff, keyLen := kb.size, valOff := vOff, valLen := v.size }
    vOff := vOff + v.size
  let footerOff := buf.size.toUInt64
  buf := pushUInt32LE buf sstMagic
  buf := pushUInt32LE buf entries.size.toUInt32
  buf := pushUInt64LE buf indexOff.toUInt64
  buf := pushUInt64LE buf bloom
  if verifySstBlock sstMagic entries.size.toUInt32 indexOff.toUInt64 footerOff buf.size.toUInt64 bloom != 1 then
    return .error .einval
  let tmpPath := outPath ++ ".tmp"
  match ← withFd tmpPath 4 (fun fd => writeAll fd buf true) with
  | .error e => pure (.error e)
  | .ok _ =>
    match ← atomicRename tmpPath outPath with
    | .error e => pure (.error e)
    | .ok () => pure (.ok { path := outPath, rawBuf := buf, bloomMask := bloom, entries := entries })

/-- Two-way sorted SST compaction (`older` + `newer` → `outPath`) gated by `LeanSys.Spec.verifyCompactionWinner`:
    - Linear `O(|older| + |newer|)` merge scan over already-sorted SST directories.
    - When both tables contain `key`, `newer` strictly wins (never resurrecting `older` when `newer` is a tombstone!).
    - When `dropTombstones := true` (bottom-most level compaction), winning tombstones are dropped cleanly. -/
def mergeTables (older newer : SstTable) (outPath : String) (dropTombstones : Bool := false) :
    IO (SysResult SstTable) := do
  let esOld := older.entries
  let esNew := newer.entries
  let mut merged : Array (String × ByteArray × ByteArray) := Array.mkEmpty (esOld.size + esNew.size)
  let mut i : Nat := 0
  let mut j : Nat := 0
  let dropFlag : UInt8 := if dropTombstones then 1 else 0
  while i < esOld.size || j < esNew.size do
    if i < esOld.size && j < esNew.size then
      let eo := esOld[i]!
      let en := esNew[j]!
      if eo.key == en.key then
        let .ok vo ← readEntryValue older eo | return .error .eio
        let .ok vn ← readEntryValue newer en | return .error .eio
        let oTomb : UInt8 := if isSstTombstoneBytes vo 0 vo.size then 1 else 0
        let nTomb : UInt8 := if isSstTombstoneBytes vn 0 vn.size then 1 else 0
        let win := verifyCompactionWinner 1 nTomb 1 oTomb dropFlag
        if win == 2 then
          merged := merged.push (en.key, en.key.toUTF8, vn)
        i := i + 1
        j := j + 1
      else if keyBytesLt eo.key.toUTF8 en.key.toUTF8 then
        let .ok vo ← readEntryValue older eo | return .error .eio
        let oTomb : UInt8 := if isSstTombstoneBytes vo 0 vo.size then 1 else 0
        if verifyCompactionWinner 0 0 1 oTomb dropFlag == 1 then
          merged := merged.push (eo.key, eo.key.toUTF8, vo)
        i := i + 1
      else
        let .ok vn ← readEntryValue newer en | return .error .eio
        let nTomb : UInt8 := if isSstTombstoneBytes vn 0 vn.size then 1 else 0
        if verifyCompactionWinner 1 nTomb 0 0 dropFlag == 2 then
          merged := merged.push (en.key, en.key.toUTF8, vn)
        j := j + 1
    else if i < esOld.size then
      let eo := esOld[i]!
      let .ok vo ← readEntryValue older eo | return .error .eio
      let oTomb : UInt8 := if isSstTombstoneBytes vo 0 vo.size then 1 else 0
      if verifyCompactionWinner 0 0 1 oTomb dropFlag == 1 then
        merged := merged.push (eo.key, eo.key.toUTF8, vo)
      i := i + 1
    else
      let en := esNew[j]!
      let .ok vn ← readEntryValue newer en | return .error .eio
      let nTomb : UInt8 := if isSstTombstoneBytes vn 0 vn.size then 1 else 0
      if verifyCompactionWinner 1 nTomb 0 0 dropFlag == 2 then
        merged := merged.push (en.key, en.key.toUTF8, vn)
      j := j + 1
  writeSortedPairs merged outPath

/-- Multi-level SST compaction (`tablesOldestToNewest` → `outPath`):
    folds `mergeTables` from oldest to newest, applying `dropTombstones` only on the final pass
    so intermediate merges never lose tombstones that must still mask older generations! -/
def compactLevels (tablesOldestToNewest : Array SstTable) (outPath : String)
    (dropTombstones : Bool := true) : IO (SysResult SstTable) := do
  if tablesOldestToNewest.isEmpty then
    writeSortedPairs #[] outPath
  else if tablesOldestToNewest.size == 1 then
    let only := tablesOldestToNewest[0]!
    if !dropTombstones && only.path == outPath then
      return .ok only
    let emptyTbl : SstTable := { path := "", rawBuf := ByteArray.empty, bloomMask := 0, entries := #[] }
    mergeTables emptyTbl only outPath dropTombstones
  else
    let mut acc := tablesOldestToNewest[0]!
    let lastIdx := tablesOldestToNewest.size - 1
    for k in [1:tablesOldestToNewest.size] do
      let isFinal := k == lastIdx
      let stepPath := if isFinal then outPath else s!"{outPath}.merge.{k}"
      let stepDrop := if isFinal then dropTombstones else false
      match ← mergeTables acc tablesOldestToNewest[k]! stepPath stepDrop with
      | .error e => return .error e
      | .ok nextTbl =>
        if k > 1 then
          discard <| unlinkFile s!"{outPath}.merge.{k - 1}"
        acc := nextTbl
    if tablesOldestToNewest.size > 2 then
      discard <| unlinkFile s!"{outPath}.merge.{lastIdx - 1}"
    return .ok acc

end SstTable

open SstTable

/-! ## Wave 1 kernel proofs (`parseSstDirectory?_sorted`, `bsearchDir_sound_complete`,
    `getFromSource?_sound_sorted`). Sortedness is the byte order `keyBytesLt` checks at parse time. -/

private theorem uint8_eq_of_not_lt {x y : UInt8} (hxy : ¬ x < y) (hyx : ¬ y < x) : x = y := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.lt_iff_toNat_lt] at hxy hyx
  exact Nat.le_antisymm (Nat.le_of_not_lt hyx) (Nat.le_of_not_lt hxy)

private theorem listBytesLt_irrefl : ∀ xs : List UInt8, listBytesLt xs xs = false
  | [] => rfl
  | x :: xs => by
    have hnn : ¬ x < x := fun h => Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp h)
    simp only [listBytesLt, show (x < x) = False from eq_false hnn, listBytesLt_irrefl xs, ite_false]

private theorem listBytesLt_asymm : ∀ {xs ys : List UInt8},
    listBytesLt xs ys = true → listBytesLt ys xs = false
  | [], [] => by simp [listBytesLt]
  | [], _ :: _ => by simp [listBytesLt]
  | _ :: _, [] => by simp [listBytesLt]
  | x :: xs, y :: ys => by
    intro h
    simp only [listBytesLt] at h ⊢
    by_cases hxy : x < y
    · have hyx : ¬ y < x := fun h' =>
        Nat.lt_asymm (UInt8.lt_iff_toNat_lt.mp hxy) (UInt8.lt_iff_toNat_lt.mp h')
      simp [hxy, hyx]
    · simp only [hxy, ite_false] at h
      by_cases hyx : y < x
      · simp [hyx] at h
      · have heq : x = y := uint8_eq_of_not_lt hxy hyx
        subst heq
        have hnn : ¬ x < x := fun hlt => Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hlt)
        simp only [show (x < x) = False from eq_false hnn, ite_false] at h ⊢
        exact listBytesLt_asymm h

private theorem listBytesLt_trans : ∀ {xs ys zs : List UInt8},
    listBytesLt xs ys = true → listBytesLt ys zs = true → listBytesLt xs zs = true
  | [], [], _ => by simp [listBytesLt]
  | [], _ :: _, [] => by simp [listBytesLt]
  | [], _ :: _, _ :: _ => by simp [listBytesLt]
  | _ :: _, [], _ => by simp [listBytesLt]
  | x :: xs, y :: ys, [] => by
    intro _ hnil
    simp [listBytesLt] at hnil
  | x :: xs, y :: ys, z :: zs => by
    intro hab hbc
    by_cases hxy : x < y
    · by_cases hyz : y < z
      · have hxz : x < z := UInt8.lt_iff_toNat_lt.mpr
          (Nat.lt_trans (UInt8.lt_iff_toNat_lt.mp hxy) (UInt8.lt_iff_toNat_lt.mp hyz))
        simp [listBytesLt, hxz]
      · have hbcTail : listBytesLt (y :: ys) (z :: zs) = true := hbc
        simp only [listBytesLt, hyz, ite_false] at hbcTail
        by_cases hzy : z < y
        · simp [hzy] at hbcTail
        · have heq : y = z := uint8_eq_of_not_lt hyz hzy
          subst heq
          simp [listBytesLt, hxy]
    · have habTail : listBytesLt (x :: xs) (y :: ys) = true := hab
      simp only [listBytesLt, hxy, ite_false] at habTail
      by_cases hyx : y < x
      · simp [hyx] at habTail
      · have heq : x = y := uint8_eq_of_not_lt hxy hyx
        have hab' : listBytesLt xs ys = true := by
          simpa [heq, show ¬ y < y from Nat.lt_irrefl _] using habTail
        cases hbcEq : decide (y < z) with
        | true =>
          have hyz : y < z := by simpa using hbcEq
          simpa [listBytesLt, heq, hyz] using True.intro
        | false =>
          have hyz : ¬ y < z := by simpa using hbcEq
          have hbcTail : listBytesLt (y :: ys) (z :: zs) = true := hbc
          simp only [listBytesLt, hyz, ite_false] at hbcTail
          by_cases hzy : z < y
          · simp [hzy] at hbcTail
          · have heqz : y = z := uint8_eq_of_not_lt hyz hzy
            have hbc' : listBytesLt ys zs = true := by
              simpa [heqz, show ¬ z < z from Nat.lt_irrefl _] using hbcTail
            have ih := listBytesLt_trans hab' hbc'
            simp [listBytesLt, heq, heqz, show ¬ z < z from Nat.lt_irrefl _, ih]

private theorem listBytesLt_eq_of_not_lt : ∀ {xs ys : List UInt8},
    listBytesLt xs ys = false → listBytesLt ys xs = false → xs = ys
  | [], [] => fun _ _ => rfl
  | [], _ :: _ => by simp [listBytesLt]
  | _ :: _, [] => by simp [listBytesLt]
  | x :: xs, y :: ys => by
    intro hxy hyx
    simp only [listBytesLt] at hxy hyx
    by_cases hlt : x < y
    · simp [hlt] at hxy
    · simp only [hlt, ite_false] at hxy
      by_cases hgt : y < x
      · simp [hgt] at hyx
      · have heq : x = y := uint8_eq_of_not_lt hlt hgt
        rw [heq] at hxy hyx ⊢
        simp [show ¬ y < y from Nat.lt_irrefl _] at hxy hyx
        exact congrArg (y :: ·) (listBytesLt_eq_of_not_lt hxy hyx)

private theorem byteArray_eq_of_data_toList {a b : ByteArray}
    (h : a.data.toList = b.data.toList) : a = b := by
  apply ByteArray.ext
  exact Array.ext' h

private theorem listBytesLt_iff_lt : ∀ xs ys : List UInt8,
    listBytesLt xs ys = true ↔ xs < ys
  | [], [] => by simp [listBytesLt]
  | [], _ :: _ => by simp [listBytesLt]
  | _ :: _, [] => by simp [listBytesLt]
  | x :: xs, y :: ys => by
    simp only [listBytesLt, List.cons_lt_cons_iff]
    by_cases hxy : x < y
    · simp [hxy]
    · by_cases hyx : y < x
      · have hne : x ≠ y := fun h => Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp (h ▸ hyx))
        simp [hxy, hyx, hne]
      · have heq : x = y := uint8_eq_of_not_lt hxy hyx
        subst heq
        simp [show ¬ x < x from fun h => Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp h),
          listBytesLt_iff_lt xs ys]

private theorem listCmp_eq_ord : ∀ xs ys : List UInt8,
    listCmp xs ys = (if listBytesLt xs ys then .lt else if listBytesLt ys xs then .gt else .eq)
  | [], [] => by simp [listCmp, listBytesLt]
  | [], _ :: _ => by simp [listCmp, listBytesLt]
  | _ :: _, [] => by simp [listCmp, listBytesLt]
  | x :: xs, y :: ys => by
    simp only [listCmp, listBytesLt]
    by_cases hxy : x < y
    · simp [hxy]
    · by_cases hyx : y < x
      · simp [hxy, hyx]
      · have heq : x = y := uint8_eq_of_not_lt hxy hyx
        subst heq
        simp [show ¬ x < x from fun h => Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp h),
          listCmp_eq_ord xs ys]

private theorem ba_get (a : ByteArray) (i : Nat) (hi : i < a.size) :
    a.data.toList[i]'(by simpa [Array.length_toList, ByteArray.size_data] using hi) = a[i] := by
  simp [ByteArray.getElem_eq_getElem_data, Array.getElem_toList]

private theorem drop_step (a : ByteArray) (i : Nat) (hi : i < a.size) :
    a.data.toList.drop i = a[i] :: a.data.toList.drop (i + 1) := by
  have hlen : i < a.data.toList.length := by simpa [Array.length_toList, ByteArray.size_data] using hi
  rw [List.drop_eq_getElem_cons hlen, ba_get a i hi]

private theorem drop_done (a : ByteArray) (i : Nat) (hi : ¬ i < a.size) :
    a.data.toList.drop i = [] := by
  apply List.drop_eq_nil_of_le
  simpa [Array.length_toList, ByteArray.size_data] using Nat.le_of_not_gt hi

private theorem listCmp_cons_lt {x y : UInt8} {xs ys : List UInt8} (h : x < y) :
    listCmp (x :: xs) (y :: ys) = .lt := by
  simp [listCmp, h]

private theorem listCmp_cons_gt {x y : UInt8} {xs ys : List UInt8} (hlt : ¬ x < y) (hgt : y < x) :
    listCmp (x :: xs) (y :: ys) = .gt := by
  simp [listCmp, hlt, hgt]

private theorem listCmp_cons_eq {x : UInt8} {xs ys : List UInt8} :
    listCmp (x :: xs) (x :: ys) = listCmp xs ys := by
  simp [listCmp, show ¬ x < x from fun h => Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp h)]

private theorem baCmpGo_eq_listCmp (a b : ByteArray) (i : Nat) :
    baCmpGo a b i = listCmp (a.data.toList.drop i) (b.data.toList.drop i) := by
  rw [baCmpGo.eq_def]
  by_cases ha : i < a.size
  · rw [dite_eq_left ha]
    by_cases hb : i < b.size
    · rw [dite_eq_left hb, drop_step a i ha, drop_step b i hb]
      by_cases hxy : a[i] < b[i]
      · rw [ite_eq_left hxy, listCmp_cons_lt hxy]
      · rw [ite_eq_right hxy]
        by_cases hyx : b[i] < a[i]
        · rw [ite_eq_left hyx, listCmp_cons_gt hxy hyx]
        · have heq : a[i] = b[i] := uint8_eq_of_not_lt hxy hyx
          rw [ite_eq_right hyx, heq, listCmp_cons_eq, baCmpGo_eq_listCmp a b (i + 1)]
    · rw [dite_eq_right hb, drop_step a i ha, drop_done b i hb, listCmp]
  · rw [dite_eq_right ha]
    by_cases hb : i < b.size
    · rw [ite_eq_left hb, drop_done a i ha, drop_step b i hb, listCmp]
    · rw [ite_eq_right hb, drop_done a i ha, drop_done b i hb, listCmp]
termination_by a.size - i

theorem keyBytesLt_eq_fast (a b : ByteArray) :
    keyBytesLt a b = listBytesLt a.data.toList b.data.toList := by
  rw [keyBytesLt, baCmpGo_eq_listCmp, List.drop_zero, List.drop_zero, listCmp_eq_ord]
  cases hlt : listBytesLt a.data.toList b.data.toList <;>
    cases hgt : listBytesLt b.data.toList a.data.toList <;> simp [hlt, hgt]

theorem stringLt_iff_keyBytesLt (s t : String) :
    s < t ↔ keyBytesLt s.toUTF8 t.toUTF8 = true := by
  rw [← String.toByteArray_lt_toByteArray_iff, ← ByteArray.data_lt_data, ← Array.lt_toList,
    ← listBytesLt_iff_lt]
  simp [keyBytesLt_eq_fast]

private theorem keyBytesLt_irrefl (a : ByteArray) : keyBytesLt a a = false := by
  rw [keyBytesLt_eq_fast]
  exact listBytesLt_irrefl _

private theorem keyBytesLt_trans (a b c : ByteArray)
    (hab : keyBytesLt a b = true) (hbc : keyBytesLt b c = true) : keyBytesLt a c = true := by
  rw [keyBytesLt_eq_fast] at hab hbc ⊢
  exact listBytesLt_trans hab hbc

private theorem keyBytesLt_eq_of_not_lt (a b : ByteArray)
    (hab : keyBytesLt a b = false) (hba : keyBytesLt b a = false) : a = b :=
  byteArray_eq_of_data_toList (listBytesLt_eq_of_not_lt (by simpa [keyBytesLt_eq_fast] using hab)
    (by simpa [keyBytesLt_eq_fast] using hba))

private theorem slice_start_le (k : LeanSys.Posix.ByteSlice) :
    sliceStart k ≤ sliceStop k :=
  Nat.min_le_right _ _

private theorem slice_ba_size (k : LeanSys.Posix.ByteSlice) :
    k.toByteArray.size = sliceEff k := by
  unfold LeanSys.Posix.ByteSlice.toByteArray sliceEff sliceStart sliceStop
  by_cases hfull : (k.off == 0 && k.len == k.ba.size) = true
  · rw [ite_eq_left hfull]
    have h0 : k.off = 0 := by
      have : (k.off == 0) = true := Bool.and_eq_true_iff.mp hfull |>.1
      exact beq_iff_eq.mp this
    have hlen : k.len = k.ba.size := by
      have : (k.len == k.ba.size) = true := Bool.and_eq_true_iff.mp hfull |>.2
      exact beq_iff_eq.mp this
    rw [h0, hlen]; simp
  · rw [ite_eq_right hfull, ByteArray.size_extract]
    by_cases hoff : k.off ≤ k.ba.size
    · have hstop : k.off ≤ Nat.min (k.off + k.len) k.ba.size :=
        Nat.le_min.mpr ⟨Nat.le_add_right _ _, hoff⟩
      simp [Nat.min_eq_left hstop]
    · have hge : k.ba.size ≤ k.off := Nat.le_of_not_ge hoff
      have hstop : Nat.min (k.off + k.len) k.ba.size = k.ba.size :=
        Nat.min_eq_right (Nat.le_trans hge (Nat.le_add_right _ _))
      simp [hstop, Nat.min_eq_right hge, Nat.sub_self]
      omega

private theorem slice_idx (k : LeanSys.Posix.ByteSlice) (i : Nat) (hi : i < sliceEff k) :
    sliceStart k + i < k.ba.size := by
  rw [sliceEff, sliceStart, sliceStop] at hi
  rw [sliceStart, sliceStop]
  have hstop : Nat.min (k.off + k.len) k.ba.size ≤ k.ba.size := Nat.min_le_right _ _
  exact Nat.lt_of_lt_of_le (by omega) hstop

private theorem slice_ba_get (k : LeanSys.Posix.ByteSlice) (i : Nat) (hi : i < sliceEff k) :
    k.toByteArray[i]'(by rw [slice_ba_size]; exact hi) =
      k.ba[sliceStart k + i]'(slice_idx k i hi) := by
  cases hfull : (k.off == 0 && k.len == k.ba.size)
  · have hsz : i < (k.ba.extract k.off (k.off + k.len)).size := by
      have : k.toByteArray = k.ba.extract k.off (k.off + k.len) := by
        simp [LeanSys.Posix.ByteSlice.toByteArray, hfull]
      rw [← this, slice_ba_size]; exact hi
    have hstart : sliceStart k = k.off := by
      simp only [sliceStart, sliceStop]
      by_cases hle : k.off ≤ Nat.min (k.off + k.len) k.ba.size
      · exact Nat.min_eq_left hle
      · have hge : Nat.min (k.off + k.len) k.ba.size ≤ k.off := Nat.le_of_not_ge hle
        simp only [sliceEff, sliceStart, sliceStop, Nat.min_eq_right hge, Nat.sub_self] at hi
        exact absurd hi (Nat.not_lt_zero i)
    simp only [LeanSys.Posix.ByteSlice.toByteArray, hfull, Bool.false_eq_true, ↓reduceIte,
      ByteArray.getElem_extract, hstart]
  · have h0 : k.off = 0 := by
      have : (k.off == 0) = true := Bool.and_eq_true_iff.mp hfull |>.1
      exact beq_iff_eq.mp this
    have hlen : k.len = k.ba.size := by
      have : (k.len == k.ba.size) = true := Bool.and_eq_true_iff.mp hfull |>.2
      exact beq_iff_eq.mp this
    have hstart : sliceStart k = 0 := by unfold sliceStart sliceStop; rw [h0, hlen]; simp
    simp only [LeanSys.Posix.ByteSlice.toByteArray, hfull, ↓reduceIte, hstart, Nat.zero_add]

private theorem baSlice_eq_baCmp (a : ByteArray) (k : LeanSys.Posix.ByteSlice) (i : Nat)
    (hb : sliceStart k + sliceEff k ≤ k.ba.size) :
    baSliceCmpGo a k.ba (sliceStart k) (sliceEff k) i hb = baCmpGo a k.toByteArray i := by
  unfold baSliceCmpGo baCmpGo
  by_cases ha : i < a.size
  · by_cases hi : i < sliceEff k
    · have hkb : i < k.toByteArray.size := by rw [slice_ba_size]; exact hi
      simp only [ha, hi, hkb, ↓reduceDIte]
      by_cases hxy : a[i] < k.ba[sliceStart k + i]
      · simp [hxy, slice_ba_get k i hi]
      · by_cases hyx : k.ba[sliceStart k + i] < a[i]
        · simp [hxy, hyx, slice_ba_get k i hi]
        · have heq : a[i] = k.ba[sliceStart k + i] := uint8_eq_of_not_lt hxy hyx
          simpa [hxy, hyx, heq, slice_ba_get k i hi] using baSlice_eq_baCmp a k (i + 1) hb
    · have hkb : ¬ i < k.toByteArray.size := by rw [slice_ba_size]; exact hi
      simp [ha, hi, hkb]
  · by_cases hi : i < sliceEff k
    · have hkb : i < k.toByteArray.size := by rw [slice_ba_size]; exact hi
      simp [ha, hi, hkb]
    · have hkb : ¬ i < k.toByteArray.size := by rw [slice_ba_size]; exact hi
      simp [ha, hi, hkb]
termination_by a.size - i

private theorem compareEntry_list (e : SstIndexEntry) (k : LeanSys.Posix.ByteSlice) :
    compareEntryKeySlice e k =
      listCmp e.key.toUTF8.data.toList k.toByteArray.data.toList := by
  rw [compareEntryKeySlice, baSlice_eq_baCmp, baCmpGo_eq_listCmp, List.drop_zero, List.drop_zero]

private theorem record_key (buf : ByteArray) (baseOff p : Nat) (prev : Option String)
    (e : SstIndexEntry) (p' : Nat) (k : String)
    (h : parseSstRecord? buf baseOff p prev = some (e, p', k)) :
    e.key = k ∧
      match prev with
      | some pk => keyBytesLt pk.toUTF8 k.toUTF8 = true
      | none => True := by
  unfold parseSstRecord? at h
  by_cases h1 : p + 12 > buf.size
  · simp [h1] at h
  · simp only [h1, ite_false] at h
    by_cases h2 : p + 12 + (LeanSys.Store.readUInt32LE buf p).toNat > buf.size
    · simp [h2] at h
    · simp only [h2, ite_false] at h
      cases hutf : String.fromUTF8? (buf.extract (p + 12)
          (p + 12 + (LeanSys.Store.readUInt32LE buf p).toNat)) with
      | none => simp [hutf] at h
      | some kStr =>
        simp only [hutf] at h
        cases prev with
        | none =>
          simp at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨rfl, trivial⟩
        | some pk =>
          by_cases hlt : keyBytesLt pk.toUTF8 kStr.toUTF8 = true
          · simp only [hlt, ite_true] at h
            cases h
            exact ⟨rfl, hlt⟩
          · have : (keyBytesLt pk.toUTF8 kStr.toUTF8 = true) = False := eq_false hlt
            simp only [this, ite_false] at h
            cases h

private theorem sorted_empty : SstSorted (#[] : Array SstIndexEntry) := by
  intro i j hi hj
  simp at hi

private theorem sorted_push (acc : Array SstIndexEntry) (e : SstIndexEntry)
    (hs : SstSorted acc)
    (hbelow : ∀ i (hi : i < acc.size), keyBytesLt acc[i].key.toUTF8 e.key.toUTF8 = true) :
    SstSorted (acc.push e) := by
  intro i j hi hj hij
  have hsz : (acc.push e).size = acc.size + 1 := by rw [Array.size_push]
  by_cases hj' : j < acc.size
  · have hi' : i < acc.size := Nat.lt_trans hij hj'
    have hlt := hs i j hi' hj' hij
    have hiP : i < (acc.push e).size := by omega
    have hjP : j < (acc.push e).size := by omega
    have hie : (acc.push e)[i] = acc[i] := by rw [Array.getElem_push hiP]; simp [hi']
    have hje : (acc.push e)[j] = acc[j] := by rw [Array.getElem_push hjP]; simp [hj']
    simpa [hie, hje, String.toUTF8] using hlt
  · have hjEq : j = acc.size := by
      have : j < acc.size + 1 := by simpa [hsz] using hj
      omega
    have hi' : i < acc.size := by omega
    have hiP : i < (acc.push e).size := by omega
    have hie : (acc.push e)[i] = acc[i] := by rw [Array.getElem_push hiP]; simp [hi']
    have hje : (acc.push e)[j] = e := by
      have : j = acc.size := hjEq
      subst this
      exact Array.getElem_push_eq
    simp [hie, hje]
    exact (stringLt_iff_keyBytesLt _ _).mpr (hbelow i hi')

private theorem from_sorted (buf : ByteArray) (baseOff : Nat) :
    ∀ fuel p (prev : Option String) (acc : Array SstIndexEntry),
      SstSorted acc →
      (match prev with
       | some pk =>
         ∃ (hpos : acc.size > 0),
           (acc[acc.size - 1]'(Nat.pred_lt (Nat.pos_iff_ne_zero.mp hpos))).key = pk ∧
           ∀ i (hi : i < acc.size - 1), keyBytesLt acc[i].key.toUTF8 pk.toUTF8 = true
       | none => acc.size = 0) →
      ∀ out, parseSstDirectoryFrom? buf baseOff fuel p prev acc = some out → SstSorted out := by
  intro fuel
  induction fuel with
  | zero =>
    intro p prev acc hs _ out h
    simp [parseSstDirectoryFrom?] at h
    cases h
    exact hs
  | succ fuel ih =>
    intro p prev acc hs hpre out h
    simp [parseSstDirectoryFrom?] at h
    cases hrec : parseSstRecord? buf baseOff p prev with
    | none => simp [hrec] at h
    | some trip =>
      obtain ⟨e, p', k⟩ := trip
      simp [hrec] at h
      have hk := record_key buf baseOff p prev e p' k hrec
      have hbelow : ∀ i (hi : i < acc.size), keyBytesLt acc[i].key.toUTF8 e.key.toUTF8 = true := by
        intro i hi
        cases prev with
        | none =>
          have : acc.size = 0 := hpre
          omega
        | some pk =>
          obtain ⟨hpos, hlast, hrest⟩ := hpre
          have hek : e.key = k := hk.1
          have hpk : keyBytesLt pk.toUTF8 e.key.toUTF8 = true := by simpa [hek] using hk.2
          by_cases hi' : i = acc.size - 1
          · subst hi'
            have hlast' : acc[acc.size - 1].key = pk := by simpa using hlast
            simp only [hlast']
            exact hpk
          · have hi'' : i < acc.size - 1 := by
              have : i ≤ acc.size - 1 := Nat.le_pred_of_lt hi
              omega
            exact keyBytesLt_trans _ _ _ (hrest i hi'') hpk
      have hs' : SstSorted (acc.push e) := sorted_push acc e hs (by
        intro i hi
        simpa [hk.1] using hbelow i hi)
      exact ih p' (some k) (acc.push e) hs' (by
        have hsz : (acc.push e).size = acc.size + 1 := by rw [Array.size_push]
        refine ⟨by rw [hsz]; exact Nat.succ_pos _, ?last, ?rest⟩
        · have hlast : (acc.push e).size - 1 = acc.size := by omega
          simp only [hlast, Array.getElem_push_eq, hk.1]
        · intro i hi
          have hi' : i < acc.size := by omega
          have hiP : i < (acc.push e).size := by omega
          have hie : (acc.push e)[i] = acc[i] := by rw [Array.getElem_push hiP]; simp [hi']
          simpa [hie, hk.1] using hbelow i hi') out h

theorem parseSstDirectory?_sorted (buf : ByteArray) (baseOff numEntries : Nat)
    (entries : Array SstIndexEntry)
    (h : parseSstDirectory? buf baseOff numEntries = some entries) :
    SstSorted entries := by
  unfold parseSstDirectory? at h
  exact from_sorted buf baseOff numEntries 0 none #[] sorted_empty (by simp) entries h

private def keyOf (e : SstIndexEntry) : List UInt8 := e.key.toUTF8.data.toList

private theorem compare_eq_iff (e : SstIndexEntry) (k : LeanSys.Posix.ByteSlice) :
    compareEntryKeySlice e k = .eq ↔ keyOf e = sliceBytes k := by
  rw [compareEntry_list, listCmp_eq_ord]
  simp only [keyOf, sliceBytes]
  cases hlt : listBytesLt e.key.toUTF8.data.toList k.toByteArray.data.toList
  · cases hgt : listBytesLt k.toByteArray.data.toList e.key.toUTF8.data.toList
    · have hlists := listBytesLt_eq_of_not_lt hlt hgt
      apply Iff.intro
      · intro _; exact hlists
      · intro _; rfl
    · simp [hlt, hgt]
      intro h
      have hgt' := h ▸ hgt
      simp [listBytesLt_irrefl] at hgt'
  · simp [hlt]
    intro h
    have hlt' := h ▸ hlt
    simp [listBytesLt_irrefl] at hlt'

private theorem compare_lt_iff (e : SstIndexEntry) (k : LeanSys.Posix.ByteSlice) :
    compareEntryKeySlice e k = .lt ↔ listBytesLt (keyOf e) (sliceBytes k) = true := by
  rw [compareEntry_list, listCmp_eq_ord]
  simp only [keyOf, sliceBytes]
  cases hlt : listBytesLt e.key.toUTF8.data.toList k.toByteArray.data.toList
  · cases hgt : listBytesLt k.toByteArray.data.toList e.key.toUTF8.data.toList <;> simp [hlt, hgt]
  · simp [hlt]

private theorem compare_gt_iff (e : SstIndexEntry) (k : LeanSys.Posix.ByteSlice) :
    compareEntryKeySlice e k = .gt ↔ listBytesLt (sliceBytes k) (keyOf e) = true := by
  rw [compareEntry_list, listCmp_eq_ord]
  simp only [keyOf, sliceBytes]
  cases hlt : listBytesLt e.key.toUTF8.data.toList k.toByteArray.data.toList
  · cases hgt : listBytesLt k.toByteArray.data.toList e.key.toUTF8.data.toList <;> simp [hlt, hgt]
  · have hgt : listBytesLt k.toByteArray.data.toList e.key.toUTF8.data.toList = false :=
      listBytesLt_asymm hlt
    simp only [hlt, hgt, ite_false, ite_true]
    exact Iff.intro (fun h => Ordering.noConfusion h) (fun h => absurd h (by simp [hgt]))

private theorem sorted_key (entries : Array SstIndexEntry) (hs : SstSorted entries)
    {i j : Nat} (hi : i < entries.size) (hj : j < entries.size) (hij : i < j) :
    listBytesLt (keyOf entries[i]) (keyOf entries[j]) = true := by
  have hlt : entries[i].key < entries[j].key := hs i j hi hj hij
  have hbytes : keyBytesLt entries[i].key.toUTF8 entries[j].key.toUTF8 = true :=
    (stringLt_iff_keyBytesLt _ _).mp hlt
  simpa [keyBytesLt_eq_fast, keyOf] using hbytes

private theorem bsearch_inv (entries : Array SstIndexEntry) (k : LeanSys.Posix.ByteSlice)
    (hs : SstSorted entries) :
    ∀ fuel lo hi, hi - lo ≤ fuel → lo ≤ hi → hi ≤ entries.size →
      (∀ (idx : Nat) (hidx : idx < entries.size), keyOf (entries[idx]'hidx) = sliceBytes k → lo ≤ idx ∧ idx < hi) →
      ((bsearchDirFrom entries k lo hi).isSome = true ↔
        ∃ (idx : Nat) (hidx : idx < entries.size), keyOf (entries[idx]'hidx) = sliceBytes k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hfuel hlo hhi hwin
    have : hi = lo := by omega
    subst this
    unfold bsearchDirFrom
    simp
    intro idx hidx heq
    have ⟨hloI, hhiI⟩ := hwin idx hidx heq
    omega
  | succ fuel ih =>
    intro lo hi hfuel hlo hhi hwin
    unfold bsearchDirFrom
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      have hmidSz : (lo + hi) / 2 < entries.size := by omega
      simp only [hmidSz, ↓reduceDIte]
      by_cases heqc : (compareEntryKeySlice entries[(lo + hi) / 2] k == .eq) = true
      · have heqO : compareEntryKeySlice entries[(lo + hi) / 2] k = .eq := by simpa using heqc
        simp [heqc]
        exact ⟨(lo + hi) / 2, hmidSz, (compare_eq_iff _ _).mp heqO⟩
      · have heqF : (compareEntryKeySlice entries[(lo + hi) / 2] k == .eq) = false := eq_false_of_ne_true heqc
        simp only [heqF, Bool.false_eq_true, ↓reduceIte]
        by_cases hltc : (compareEntryKeySlice entries[(lo + hi) / 2] k == .lt) = true
        · simp [hltc]
          apply ih ((lo + hi) / 2 + 1) hi (by omega) (by omega) hhi
          intro idx hidx heq
          have ⟨hloI, hhiI⟩ := hwin idx hidx heq
          refine ⟨?_, hhiI⟩
          rcases Nat.lt_trichotomy idx ((lo + hi) / 2) with hidxLt | hidxEq | hidxGt
          · have hord := sorted_key entries hs hidx hmidSz hidxLt
            have hnot : listBytesLt (keyOf entries[(lo + hi) / 2]) (sliceBytes k) = false :=
              listBytesLt_asymm (by simpa [heq] using hord)
            have hltO : compareEntryKeySlice entries[(lo + hi) / 2] k = .lt := by simpa using hltc
            exact absurd ((compare_lt_iff _ _).mp hltO) (by simp [hnot])
          · have hltO : compareEntryKeySlice entries[(lo + hi) / 2] k = .lt := by simpa using hltc
            have hbad : listBytesLt (keyOf entries[(lo + hi) / 2]) (sliceBytes k) = true :=
              (compare_lt_iff _ _).mp hltO
            have hkeys : keyOf entries[(lo + hi) / 2] = keyOf entries[idx] := by
              simp [hidxEq]
            have hbad' : listBytesLt (sliceBytes k) (sliceBytes k) = true := by
              simpa [hkeys, heq] using hbad
            exact absurd hbad' (by simpa using listBytesLt_irrefl (sliceBytes k))
          · exact Nat.succ_le_of_lt hidxGt
        · simp [hltc]
          apply ih lo ((lo + hi) / 2) (by omega) (by omega) (by omega)
          intro idx hidx heq
          have ⟨hloI, hhiI⟩ := hwin idx hidx heq
          refine ⟨hloI, ?_⟩
          rcases Nat.lt_trichotomy idx ((lo + hi) / 2) with hok | hEq | hGt
          · exact hok
          · have hmidEq : idx = (lo + hi) / 2 := hEq
            have hgtc : compareEntryKeySlice entries[(lo + hi) / 2] k = .gt := by
              cases hc : compareEntryKeySlice entries[(lo + hi) / 2] k with
              | eq => exact absurd hc (by simpa using heqc)
              | lt => exact absurd hc (by simpa using hltc)
              | gt => rfl
            have hbad : listBytesLt (sliceBytes k) (keyOf entries[(lo + hi) / 2]) = true :=
              (compare_gt_iff _ _).mp hgtc
            have hkeys : keyOf entries[(lo + hi) / 2] = keyOf entries[idx] := by
              simp [hmidEq]
            have hbad' : listBytesLt (sliceBytes k) (sliceBytes k) = true := by
              simpa [hkeys, heq] using hbad
            exact absurd hbad' (by simpa using listBytesLt_irrefl (sliceBytes k))
          · have hmidLt : (lo + hi) / 2 < idx := hGt
            have hgtc : compareEntryKeySlice entries[(lo + hi) / 2] k = .gt := by
              cases hc : compareEntryKeySlice entries[(lo + hi) / 2] k with
              | eq => exact absurd hc (by simpa using heqc)
              | lt => exact absurd hc (by simpa using hltc)
              | gt => rfl
            have hord := sorted_key entries hs hmidSz hidx hmidLt
            have hnot : listBytesLt (sliceBytes k) (keyOf entries[(lo + hi) / 2]) = false :=
              listBytesLt_asymm (by simpa [heq] using hord)
            exact absurd ((compare_gt_iff _ _).mp hgtc) (by simp [hnot])
    · simp only [hlt, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro ⟨idx, hidx, heq⟩
        have ⟨hloI, hhiI⟩ := hwin idx hidx heq
        omega

theorem bsearchDir_sound_complete (entries : Array SstIndexEntry) (k : LeanSys.Posix.ByteSlice)
    (hs : SstSorted entries) :
    (bsearchDir entries k).isSome = true ↔
      ∃ (idx : Nat) (hidx : idx < entries.size), compareEntryKeySlice entries[idx] k = .eq := by
  unfold bsearchDir
  have h := bsearch_inv entries k hs entries.size 0 entries.size (by omega) (Nat.zero_le _) (Nat.le_refl _)
    (fun idx hidx _ => ⟨Nat.zero_le _, hidx⟩)
  constructor
  · intro hs'
    obtain ⟨idx, hidx, heq⟩ := h.mp hs'
    exact ⟨idx, hidx, (compare_eq_iff _ _).mpr heq⟩
  · intro ⟨idx, hidx, heq⟩
    exact h.mpr ⟨idx, hidx, (compare_eq_iff _ _).mp heq⟩

private theorem bsearch_unique (dir : Array SstIndexEntry) (key : LeanSys.Posix.ByteSlice)
    (hs : SstSorted dir) {a b : Nat} (ha : a < dir.size) (hb : b < dir.size)
    (hae : compareEntryKeySlice dir[a] key = .eq) (hbe : compareEntryKeySlice dir[b] key = .eq) :
    a = b := by
  have ha' : keyOf dir[a] = sliceBytes key := (compare_eq_iff _ _).mp hae
  have hb' : keyOf dir[b] = sliceBytes key := (compare_eq_iff _ _).mp hbe
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd (by simpa [ha', hb'] using sorted_key dir hs ha hb hab)
      (by simpa using listBytesLt_irrefl (sliceBytes key))
  · exact hab
  · exact absurd (by simpa [ha', hb'] using sorted_key dir hs hb ha hab)
      (by simpa using listBytesLt_irrefl (sliceBytes key))

private theorem bsearchFuel_eq (entries : Array SstIndexEntry) (k : LeanSys.Posix.ByteSlice) :
    ∀ fuel lo hi, hi - lo ≤ fuel → bsearchFuel entries k fuel lo hi = bsearchDirFrom entries k lo hi := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hfuel
    have : hi ≤ lo := by omega
    simp [bsearchFuel, bsearchDirFrom, show ¬ lo < hi by omega]
  | succ fuel ih =>
    intro lo hi hfuel
    unfold bsearchFuel bsearchDirFrom
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      by_cases hmid : (lo + hi) / 2 < entries.size
      · simp only [hmid, ↓reduceDIte]
        by_cases heqc : compareEntryKeySlice entries[(lo + hi) / 2] k == .eq
        · simp [heqc]
        · simp only [heqc, ↓reduceIte]
          by_cases hltc : compareEntryKeySlice entries[(lo + hi) / 2] k == .lt
          · simp [hltc, ih ((lo + hi) / 2 + 1) hi (by omega)]
          · simp [hltc, ih lo ((lo + hi) / 2) (by omega)]
      · simp [hmid]
    · simp [hlt]

private theorem bsearchFuel_hit (entries : Array SstIndexEntry) (k : LeanSys.Posix.ByteSlice)
    (hs : SstSorted entries) (idx : Nat) (hidx : idx < entries.size)
    (heq : keyOf entries[idx] = sliceBytes k) :
    ∀ fuel lo hi, hi - lo ≤ fuel → lo ≤ idx → idx < hi → hi ≤ entries.size →
      bsearchFuel entries k fuel lo hi = some idx := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hfuel hlo hhiI hhi
    omega
  | succ fuel ih =>
    intro lo hi hfuel hlo hhiI hhi
    unfold bsearchFuel
    have hlt : lo < hi := Nat.lt_of_le_of_lt hlo hhiI
    simp only [hlt, ↓reduceDIte]
    have hmid : (lo + hi) / 2 < entries.size := by omega
    simp only [hmid, ↓reduceDIte]
    generalize heqB : (compareEntryKeySlice entries[(lo + hi) / 2] k == .eq) = isEq
    generalize hltB : (compareEntryKeySlice entries[(lo + hi) / 2] k == .lt) = isLt
    revert heqB hltB
    cases isEq <;> cases isLt <;> intro heqB hltB <;> dsimp only
    case false.false =>
      have hidxLt : idx < (lo + hi) / 2 := by
        rcases Nat.lt_or_ge idx ((lo + hi) / 2) with hok | hle
        · exact hok
        have hle : (lo + hi) / 2 ≤ idx := hle
        have hgtc : compareEntryKeySlice entries[(lo + hi) / 2] k = .gt := by
          cases hc : compareEntryKeySlice entries[(lo + hi) / 2] k with
          | eq => exact absurd hc (by simpa using heqB)
          | lt => exact absurd hc (by simpa using hltB)
          | gt => rfl
        rcases Nat.eq_or_lt_of_le hle with rfl | hltI
        · exact absurd hgtc (by simp [(compare_eq_iff _ _).mpr heq])
        · have hord := sorted_key entries hs hmid hidx hltI
          have hnot : listBytesLt (sliceBytes k) (keyOf entries[(lo + hi) / 2]) = false :=
            listBytesLt_asymm (by simpa [heq] using hord)
          exact absurd ((compare_gt_iff _ _).mp hgtc) (by simp [hnot])
      exact ih lo ((lo + hi) / 2) (by omega) hlo hidxLt (by omega)
    case false.true =>
      have hidxGt : (lo + hi) / 2 + 1 ≤ idx := by
        rcases Nat.lt_or_ge idx ((lo + hi) / 2 + 1) with hsmall | hok
        · have hle : idx ≤ (lo + hi) / 2 := by omega
          have hltO : compareEntryKeySlice entries[(lo + hi) / 2] k = .lt := by simpa using hltB
          rcases Nat.eq_or_lt_of_le hle with rfl | hltI
          · exact absurd hltO (by simp [(compare_eq_iff _ _).mpr heq])
          · have hord := sorted_key entries hs hidx hmid hltI
            have hnot : listBytesLt (keyOf entries[(lo + hi) / 2]) (sliceBytes k) = false :=
              listBytesLt_asymm (by simpa [heq] using hord)
            exact absurd ((compare_lt_iff _ _).mp hltO) (by simp [hnot])
        · exact hok
      exact ih ((lo + hi) / 2 + 1) hi (by omega) hidxGt hhiI hhi
    case true.false =>
      have heqO : compareEntryKeySlice entries[(lo + hi) / 2] k = .eq := by simpa using heqB
      have hmidEq : (lo + hi) / 2 = idx :=
        bsearch_unique entries k hs hmid hidx heqO ((compare_eq_iff _ _).mpr heq)
      exact congrArg Option.some hmidEq
    case true.true =>
      have heqO : compareEntryKeySlice entries[(lo + hi) / 2] k = .eq := by simpa using heqB
      have hmidEq : (lo + hi) / 2 = idx :=
        bsearch_unique entries k hs hmid hidx heqO ((compare_eq_iff _ _).mpr heq)
      exact congrArg Option.some hmidEq

theorem getFromSource?_sound_sorted (dir : Array SstIndexEntry) (src : LeanSys.Posix.ByteSource)
    (key : LeanSys.Posix.ByteSlice) (val : LeanSys.Posix.ByteSource)
    (hs : SstSorted dir) (_hb : SstEntriesInBounds dir src) :
    getFromSource? dir src key = some val ↔
      ∃ (idx : Nat) (hidx : idx < dir.size),
        compareEntryKeySlice dir[idx] key = .eq ∧
        src.subSource? dir[idx].valOff dir[idx].valLen = some val := by
  unfold getFromSource?
  constructor
  · intro h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨idx, hbs, e, he, hv⟩ := h
    have hidx : idx < dir.size := by
      cases hdir : dir[idx]? with
      | none => simp [hdir] at he
      | some e' => exact (Array.getElem?_eq_some_iff.mp hdir).1
    have hget : dir[idx]? = some dir[idx] := Array.getElem?_eq_getElem hidx
    simp only [hget] at he
    cases he
    have hsome : (bsearchDir dir key).isSome = true := by simp [hbs]
    obtain ⟨j, hj, hc⟩ := (bsearchDir_sound_complete dir key hs).mp hsome
    have hhit : bsearchDir dir key = some j := by
      have hkey : keyOf dir[j] = sliceBytes key := (compare_eq_iff _ _).mp hc
      have hfuel := bsearchFuel_hit dir key hs j hj hkey dir.size 0 dir.size (by omega) (Nat.zero_le _) hj (Nat.le_refl _)
      have heqF := bsearchFuel_eq dir key dir.size 0 dir.size (by omega)
      simpa [bsearchDir, heqF] using hfuel
    have : idx = j := Option.some.inj (hbs.symm.trans hhit)
    subst this
    exact ⟨idx, hidx, hc, hv⟩
  · intro ⟨idx, hidx, heq, hv⟩
    have hkey : keyOf dir[idx] = sliceBytes key := (compare_eq_iff _ _).mp heq
    have hfound : bsearchDir dir key = some idx := by
      have hfuel := bsearchFuel_hit dir key hs idx hidx hkey dir.size 0 dir.size (by omega) (Nat.zero_le _) hidx (Nat.le_refl _)
      have heqF := bsearchFuel_eq dir key dir.size 0 dir.size (by omega)
      simpa [bsearchDir, heqF] using hfuel
    simp [hfound, Array.getElem?_eq_getElem hidx, hv]

/-- Explicit Wave 1 SST lookup specification predicate (Spec Card 6.1). -/
def SstLookupSpec (lookup : Array SstIndexEntry → LeanSys.Posix.ByteSlice → Option Nat) : Prop :=
  ∀ (entries : Array SstIndexEntry) (k : LeanSys.Posix.ByteSlice),
    SstSorted entries →
    ((lookup entries k).isSome = true ↔
      ∃ (idx : Nat) (hidx : idx < entries.size), compareEntryKeySlice entries[idx] k = .eq)

/-- Concrete mutant 1: unsorted directory (the `:215` `<`-check deleted) violates `SstSorted`. -/
def unsortedDirMutant : Array SstIndexEntry :=
  #[{ key := "b", keyOff := 0, keyLen := 1, valOff := 0, valLen := 1 },
    { key := "a", keyOff := 1, keyLen := 1, valOff := 1, valLen := 1 }]

theorem unsortedDirMutant_refuted : ¬ SstSorted unsortedDirMutant := by
  intro h
  have hlt := h 0 1 (by decide) (by decide) (by decide)
  simp [unsortedDirMutant] at hlt

/-- Duplicate-key predicate with explicit array-index bounds. -/
def HasDuplicateKey (entries : Array SstIndexEntry) : Prop :=
  ∃ (i j : Nat) (hi : i < entries.size) (hj : j < entries.size),
    i < j ∧ entries[i].key == entries[j].key

/-- Concrete mutant 2: duplicate-key directory satisfies `HasDuplicateKey` and violates `SstSorted`. -/
def duplicateKeyMutant : Array SstIndexEntry :=
  #[{ key := "a", keyOff := 0, keyLen := 1, valOff := 0, valLen := 1 },
    { key := "a", keyOff := 1, keyLen := 1, valOff := 1, valLen := 1 }]

theorem duplicateKeyMutant_refuted :
    HasDuplicateKey duplicateKeyMutant ∧ ¬ SstSorted duplicateKeyMutant := by
  constructor
  · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩
  · intro h
    have hlt := h 0 1 (by decide) (by decide) (by decide)
    simp [duplicateKeyMutant] at hlt

/-- Concrete mutant 3: misses the empty key of a one-entry directory, and otherwise searches. -/
def sstLookupMutant (entries : Array SstIndexEntry) (k : LeanSys.Posix.ByteSlice) : Option Nat :=
  if k.len = 0 ∧ entries.size = 1 ∧ entries[0]!.key = "" then none else bsearchDir entries k

theorem compareEntryKeySlice_empty :
    compareEntryKeySlice { key := "", keyOff := 0, keyLen := 0, valOff := 0, valLen := 0 }
        (LeanSys.Posix.ByteSlice.ofByteArray ByteArray.empty) = .eq := by
  unfold compareEntryKeySlice baSliceCmpGo
  simp [sliceStart, sliceStop, sliceEff, LeanSys.Posix.ByteSlice.ofByteArray,
    LeanSys.Posix.ByteSlice.toByteArray]

theorem sstSorted_singleton (e : SstIndexEntry) : SstSorted #[e] := by
  intro i j hi hj hij
  simp at hi hj
  omega

theorem sstLookupMutant_refuted : ¬ SstLookupSpec sstLookupMutant := by
  intro hspec
  let e0 : SstIndexEntry := { key := "", keyOff := 0, keyLen := 0, valOff := 0, valLen := 0 }
  let dir : Array SstIndexEntry := #[e0]
  let k := LeanSys.Posix.ByteSlice.ofByteArray ByteArray.empty
  have hiff := hspec dir k (sstSorted_singleton e0)
  have hmem : ∃ idx, ∃ _hidx : idx < dir.size, compareEntryKeySlice dir[idx] k = .eq :=
    ⟨0, by decide, by simpa [dir, e0] using compareEntryKeySlice_empty⟩
  have hsome : (sstLookupMutant dir k).isSome = true := hiff.mpr hmem
  have hlen : k.len = 0 := by simp [k, LeanSys.Posix.ByteSlice.ofByteArray]
  have hsz : dir.size = 1 := by simp [dir]
  have hentry : dir[0]'(by simp [dir]) = e0 := by simp [dir, e0]
  have hkey : (dir[0]'(by simp [dir])).key = "" := by rw [hentry]
  simp [sstLookupMutant, hlen, hsz, hkey] at hsome

end LeanSys.Lsm
