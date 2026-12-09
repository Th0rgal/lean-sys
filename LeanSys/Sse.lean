/-
  LeanSys.Sse: W3C Server-Sent Events (SSE) Encoder & Stateful Multi-Chunk Event Accumulator
  (`0 import Lean`, `0 sorryAx`)
  - Serializes `event:` / `id:` / `retry:` / multi-line `data:` SSE frames gated by `LeanSys.Spec.verifySseEventEncode`
    (strictly rejecting CR/LF header injection in `event` / `id` fields)
  - Provides stateful `SseEventStream` incremental parser over arbitrary TCP/HTTP chunk boundaries:
    - W3C SSE §9.2.5 / §9.2.6 line endings (`\r\n`, `\n`, and standalone `\r`, including cross-chunk `\r` + `\n`)
    - Initial UTF-8 BOM (`0xEF 0xBB 0xBF`) stripping on the first chunk
    - Lossy UTF-8 replacement (`U+FFFD`) on invalid byte sequences instead of dropping field lines
    - Strict `retry:` digits-only parsing (after stripping at most one leading space) and persistent `lastRetryMs?`
    - Bounded pending event memory (`carry + pendingBytes <= maxCarryCap`) across chunks
-/
import LeanSys.Spec
import LeanSys.Posix
import LeanSys.Codec

namespace LeanSys.Sse

open LeanSys.Spec
open LeanSys.Posix

/-- Decoded W3C Server-Sent Event message. -/
structure SseEvent where
  event   : String := "message"
  id?     : Option String := none
  retryMs?: Option Nat := none
  data    : String
  deriving Repr, DecidableEq, Inhabited

/-- `true` iff `s` contains no `\r` (`13`) or `\n` (`10`) bytes (preventing SSE field-injection). -/
def hasNoCrLf (s : String) : Bool := Id.run do
  let b := s.toUTF8
  for i in [0:b.size] do
    let c := b.get! i
    if c == 10 || c == 13 then return false
  return true

/-- Format a keepalive comment frame (`: keepalive\n\n`). -/
def formatSseKeepalive (comment : String := "keepalive") : ByteArray :=
  if hasNoCrLf comment then
    s!": {comment}\n\n".toUTF8
  else
    ": keepalive\n\n".toUTF8

/-- Encode an `SseEvent` into wire `ByteArray`, splitting multi-line `data` across `data: ...` lines
    and gating header CR/LF absence and total byte budget via `LeanSys.Spec.verifySseEventEncode`. -/
def formatSseEvent? (ev : SseEvent) (maxChunkBytes : Nat := 4194304) : Option ByteArray := Id.run do
  let evClean := hasNoCrLf ev.event
  let idClean := match ev.id? with | none => true | some idStr => hasNoCrLf idStr
  let noCrLfFlag : UInt8 := if evClean && idClean then 1 else 0
  let normalizedData := (ev.data.replace "\r\n" "\n").replace "\r" "\n"
  let rawLines := normalizedData.splitOn "\n"
  let lines := if rawLines.isEmpty then [""] else rawLines
  let mut out := ""
  if !ev.event.isEmpty && ev.event != "message" then
    out := out ++ s!"event: {ev.event}\n"
  if let some idStr := ev.id? then
    out := out ++ s!"id: {idStr}\n"
  if let some rMs := ev.retryMs? then
    out := out ++ s!"retry: {rMs}\n"
  for ln in lines do
    out := out ++ s!"data: {ln}\n"
  out := out ++ "\n"
  let wire := out.toUTF8
  if verifySseEventEncode noCrLfFlag lines.length.toUInt32 wire.size.toUInt64 maxChunkBytes.toUInt64 == 1 then
    return some wire
  else
    return none

/-- Decode `ba` as UTF-8 per Unicode §3.9 D93b / WHATWG UTF-8 decoder (maximal valid subpart replacement
    with `U+FFFD` `0xEF 0xBF 0xBD`). -/
def decodeUtf8Lossy (ba : ByteArray) : String :=
  match String.fromUTF8? ba with
  | some s => s
  | none => Id.run do
    let cap := ba.size.toUInt64
    let mut out := ByteArray.emptyWithCapacity (ba.size * 3)
    let mut i : Nat := 0
    while verifySliceBounds i.toUInt64 1 cap == 1 do
      let b0 := ba.get! i
      if b0 < 0x80 then
        out := out.push b0
        i := i + 1
      else if 0xC2 ≤ b0 && b0 ≤ 0xDF then
        if verifySliceBounds i.toUInt64 2 cap == 1 && ((ba.get! (i + 1)) &&& 0xC0) == 0x80 then
          out := out.push b0 |>.push (ba.get! (i + 1))
          i := i + 2
        else
          out := out.push 0xEF |>.push 0xBF |>.push 0xBD
          i := i + 1
      else if 0xE0 ≤ b0 && b0 ≤ 0xEF then
        let validB1 :=
          verifySliceBounds i.toUInt64 2 cap == 1 &&
          let b1 := ba.get! (i + 1)
          (b1 &&& 0xC0) == 0x80 && !(b0 == 0xE0 && b1 < 0xA0) && !(b0 == 0xED && b1 ≥ 0xA0)
        if !validB1 then
          out := out.push 0xEF |>.push 0xBF |>.push 0xBD
          i := i + 1
        else if verifySliceBounds i.toUInt64 3 cap == 1 && ((ba.get! (i + 2)) &&& 0xC0) == 0x80 then
          out := out.push b0 |>.push (ba.get! (i + 1)) |>.push (ba.get! (i + 2))
          i := i + 3
        else
          -- Maximal valid prefix of length 2 (`b0`, `b1`) replaced by a single U+FFFD
          out := out.push 0xEF |>.push 0xBF |>.push 0xBD
          i := i + 2
      else if 0xF0 ≤ b0 && b0 ≤ 0xF4 then
        let validB1 :=
          verifySliceBounds i.toUInt64 2 cap == 1 &&
          let b1 := ba.get! (i + 1)
          (b1 &&& 0xC0) == 0x80 && !(b0 == 0xF0 && b1 < 0x90) && !(b0 == 0xF4 && b1 ≥ 0x90)
        if !validB1 then
          out := out.push 0xEF |>.push 0xBF |>.push 0xBD
          i := i + 1
        else if !(verifySliceBounds i.toUInt64 3 cap == 1 && ((ba.get! (i + 2)) &&& 0xC0) == 0x80) then
          -- Maximal valid prefix of length 2 (`b0`, `b1`)
          out := out.push 0xEF |>.push 0xBF |>.push 0xBD
          i := i + 2
        else if verifySliceBounds i.toUInt64 4 cap == 1 && ((ba.get! (i + 3)) &&& 0xC0) == 0x80 then
          out := out.push b0 |>.push (ba.get! (i + 1)) |>.push (ba.get! (i + 2)) |>.push (ba.get! (i + 3))
          i := i + 4
        else
          -- Maximal valid prefix of length 3 (`b0`, `b1`, `b2`)
          out := out.push 0xEF |>.push 0xBF |>.push 0xBD
          i := i + 3
      else
        out := out.push 0xEF |>.push 0xBF |>.push 0xBD
        i := i + 1
    return String.fromUTF8? out |>.getD ""

/-- Stateful incremental W3C SSE stream parser handling arbitrary chunk splits and multi-line `data:` concatenation. -/
structure SseEventStream where
  carry        : ByteArray := ByteArray.empty
  curEvent     : String := ""
  lastEventId  : Option String := none
  lastRetryMs? : Option Nat := none
  dataLines    : Array String := #[]
  pendingBytes : Nat := 0
  sawFirstByte : Bool := false
  skipNextLf   : Bool := false
  maxCarryCap  : Nat := 4194304

namespace SseEventStream

def init (maxCarryCap : Nat := 4194304) : SseEventStream :=
  { maxCarryCap := maxCarryCap }

/-- W3C SSE §9.2.6 `retry`: digits `0..9` ONLY (no extra leading/trailing whitespace). -/
private def parseDigitsOnlyNat? (s : String) : Option Nat := Id.run do
  let b := s.toUTF8
  if b.isEmpty then return none
  let mut acc : Nat := 0
  for i in [0:b.size] do
    let c := b.get! i
    if 48 ≤ c && c ≤ 57 then
      acc := acc * 10 + (c - 48).toNat
    else
      return none
  return some acc

/-- Feed a raw `ByteSlice` chunk into `st`, returning `(updatedState, dispatchedEvents)` or `none` if buffer cap is exceeded. -/
def pushChunk? (st : SseEventStream) (chunk : ByteSlice) : Option (SseEventStream × Array SseEvent) := Id.run do
  let chunkBytes := chunk.toByteArray
  -- Guard against giant single chunks (`chunk` > 2x cap + carry) while allowing chunks that finish a pending event and start the next!
  if verifySliceBounds st.carry.size.toUInt64 chunkBytes.size.toUInt64 (st.maxCarryCap * 2 + 64).toUInt64 != 1 then
    return none
  let rawBuf := if st.carry.isEmpty then chunkBytes else st.carry ++ chunkBytes
  if rawBuf.isEmpty then
    return some (st, #[])
  let mut startIdx : Nat := 0
  let mut skipLf := st.skipNextLf
  if skipLf then
    skipLf := false
    if rawBuf.get! 0 == 10 then
      startIdx := 1
  let mut sawFirst := st.sawFirstByte
  if !sawFirst then
    if verifySliceBounds startIdx.toUInt64 3 rawBuf.size.toUInt64 != 1 then
      -- Could still be a partial UTF-8 BOM (`0xEF` or `0xEF 0xBB`) at stream start
      if verifySliceBounds startIdx.toUInt64 1 rawBuf.size.toUInt64 == 1 then
        let b0 := rawBuf.get! startIdx
        if b0 == 0xEF && (verifySliceBounds startIdx.toUInt64 2 rawBuf.size.toUInt64 != 1 || rawBuf.get! (startIdx + 1) == 0xBB) then
          return some ({ st with carry := rawBuf.extract startIdx rawBuf.size, skipNextLf := false }, #[])
      sawFirst := true
    else
      sawFirst := true
      if rawBuf.get! startIdx == 0xEF && rawBuf.get! (startIdx + 1) == 0xBB && rawBuf.get! (startIdx + 2) == 0xBF then
        startIdx := startIdx + 3
  let mut curEv := st.curEvent
  let mut lastId := st.lastEventId
  let mut lastRetry := st.lastRetryMs?
  let mut dLines := st.dataLines
  let mut pendBytes := st.pendingBytes
  let mut emitted : Array SseEvent := #[]
  let mut lineStart : Nat := startIdx
  let mut i : Nat := startIdx
  while verifySliceBounds i.toUInt64 1 rawBuf.size.toUInt64 == 1 do
    let b := rawBuf.get! i
    if b == 10 || b == 13 then -- '\n' or '\r'
      let lineEnd := i
      if verifySliceBounds lineStart.toUInt64 (lineEnd - lineStart).toUInt64 (rawBuf.size).toUInt64 != 1 ||
         verifySliceBounds 0 (lineEnd - lineStart).toUInt64 st.maxCarryCap.toUInt64 != 1 then
        return none
      let nextPos :=
        if b == 13 then
          if verifySliceBounds i.toUInt64 2 rawBuf.size.toUInt64 == 1 && rawBuf.get! (i + 1) == 10 then i + 2 else i + 1
        else i + 1
      if b == 13 && verifySliceBounds i.toUInt64 2 rawBuf.size.toUInt64 != 1 then
        skipLf := true
      if lineEnd == lineStart then
        -- Blank line dispatches event iff at least one `data:` field was accumulated (W3C SSE §9.2.6)
        if !dLines.isEmpty then
          let evName := if curEv.isEmpty then "message" else curEv
          let joined := String.intercalate "\n" dLines.toList
          emitted := emitted.push {
            event := evName
            id? := lastId
            retryMs? := lastRetry
            data := joined
          }
        curEv := ""
        dLines := #[]
        pendBytes := 0
      else if rawBuf.get! lineStart == 58 then
        -- Comment / keepalive line (`:...`): ignore
        pure ()
      else
        let lineStr := decodeUtf8Lossy (rawBuf.extract lineStart lineEnd)
        match lineStr.splitOn ":" with
        | [] => pure ()
        | [fieldOnly] =>
          if fieldOnly == "data" then
            if verifySliceBounds (pendBytes + curEv.utf8ByteSize).toUInt64 1 st.maxCarryCap.toUInt64 != 1 then
              return none
            dLines := dLines.push ""
            pendBytes := pendBytes + 1
          else if fieldOnly == "event" then
            curEv := ""
          else if fieldOnly == "id" then
            lastId := some ""
        | field :: rest =>
          let rawVal := String.intercalate ":" rest
          let val := if rawVal.startsWith " " then (rawVal.drop 1).toString else rawVal
          if field == "data" then
            let addBytes := val.utf8ByteSize + 1
            if verifySliceBounds (pendBytes + curEv.utf8ByteSize).toUInt64 addBytes.toUInt64 st.maxCarryCap.toUInt64 != 1 then
              return none
            dLines := dLines.push val
            pendBytes := pendBytes + addBytes
          else if field == "event" then
            if verifySliceBounds pendBytes.toUInt64 val.utf8ByteSize.toUInt64 st.maxCarryCap.toUInt64 != 1 then
              return none
            curEv := val
          else if field == "id" then
            if verifySliceBounds 0 val.utf8ByteSize.toUInt64 st.maxCarryCap.toUInt64 != 1 then
              return none
            -- W3C SSE §9.2.6: ignore `id` containing NULL
            if (val.splitOn "\x00").length == 1 then
              lastId := some val
          else if field == "retry" then
            if let some ms := parseDigitsOnlyNat? val then
              lastRetry := some ms
      lineStart := nextPos
      i := nextPos
    else
      i := i + 1
  let rem := if lineStart < rawBuf.size then rawBuf.extract lineStart rawBuf.size else ByteArray.empty
  if verifySliceBounds (pendBytes + curEv.utf8ByteSize).toUInt64 rem.size.toUInt64 st.maxCarryCap.toUInt64 != 1 then
    return none
  return some ({
    carry := rem
    curEvent := curEv
    lastEventId := lastId
    lastRetryMs? := lastRetry
    dataLines := dLines
    pendingBytes := pendBytes
    sawFirstByte := sawFirst
    skipNextLf := skipLf
    maxCarryCap := st.maxCarryCap
  }, emitted)

end SseEventStream

/-! ### Raw-byte framing (on `List UInt8`) and the residual-compositionality lemmas

    The split law forces the *frame/residual* decomposition: every complete frame is emitted and
    exactly the trailing incomplete frame is kept. Framing uses `\n` as the only line terminator and
    treats `[]` / `[13]` as a blank line, so `\n\n`, `\r\n\r\n` and `\n\r\n` all delimit a frame. -/

/-- A terminated line is blank when it is empty or a lone `\r`. -/
def isBlankLine : List UInt8 → Bool
  | [] => true
  | [13] => true
  | _ => false

/-- Split a raw buffer into its `\n`-terminated lines plus the unterminated tail. -/
def linesAndTail : List UInt8 → List (List UInt8) × List UInt8
  | [] => ([], [])
  | b :: bs =>
    match linesAndTail bs with
    | (ls, t) =>
      if b = 10 then ([] :: ls, t)
      else match ls with
        | [] => ([], b :: t)
        | l :: ls' => ((b :: l) :: ls', t)

/-- Re-attach the `\n` terminators to a list of terminated lines. -/
def unlines (ls : List (List UInt8)) : List UInt8 := ls.flatMap (fun l => l ++ [10])

/-- Split a line list at its LAST blank line: the prefix ends with a blank line, the suffix has none. -/
def splitLinesAtLastBlank : List (List UInt8) → List (List UInt8) × List (List UInt8)
  | [] => ([], [])
  | l :: ls =>
    match splitLinesAtLastBlank ls with
    | (p, r) =>
      if p.isEmpty then
        if isBlankLine l then ([l], r) else ([], l :: r)
      else (l :: p, r)

/-- `true` iff the line list ends with a blank line. -/
def endsWithBlank : List (List UInt8) → Bool
  | [] => false
  | [l] => isBlankLine l
  | _ :: ls => endsWithBlank ls

/-- Group consecutive lines into frame blocks, each ending with its blank line. -/
def blocksOf : List (List UInt8) → List (List (List UInt8))
  | [] => []
  | l :: ls =>
    if isBlankLine l then [[l]] ++ blocksOf ls
    else match blocksOf ls with
      | [] => [[l]]
      | b :: bs => (l :: b) :: bs

/-- The frame blocks of a raw buffer. -/
def frameBlocks (buf : List UInt8) : List (List (List UInt8)) :=
  blocksOf (splitLinesAtLastBlank (linesAndTail buf).1).1

/-- The raw residual of a buffer: everything after its last blank line. -/
def frameResidual (buf : List UInt8) : List UInt8 :=
  unlines (splitLinesAtLastBlank (linesAndTail buf).1).2 ++ (linesAndTail buf).2

/-- No byte of `l` is `\n`. -/
def noLf : List UInt8 → Bool
  | [] => true
  | b :: bs => (b != 10) && noLf bs

/-- Every line of `ls` is `\n`-free. -/
def noLfLines : List (List UInt8) → Bool
  | [] => true
  | l :: ls => noLf l && noLfLines ls

/-- No line of `ls` is blank. -/
def noBlankLines : List (List UInt8) → Bool
  | [] => true
  | l :: ls => (!isBlankLine l) && noBlankLines ls

theorem unlines_linesAndTail (x : List UInt8) :
    unlines (linesAndTail x).1 ++ (linesAndTail x).2 = x := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    rcases h : linesAndTail bs with ⟨ls, t⟩
    rw [h] at ih; dsimp at ih
    rw [linesAndTail, h]; dsimp
    by_cases hb : b = 10
    · simp only [hb, ↓reduceIte]; simpa [unlines] using ih
    · simp only [hb, ↓reduceIte]
      cases ls with
      | nil => simpa [unlines] using ih
      | cons l ls' => simpa [unlines] using ih

theorem noLfLines_linesAndTail (x : List UInt8) : noLfLines (linesAndTail x).1 = true := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    rcases h : linesAndTail bs with ⟨ls, t⟩
    rw [h] at ih; dsimp at ih
    rw [linesAndTail, h]; dsimp
    by_cases hb : b = 10
    · simp only [hb, ↓reduceIte]; simpa [noLfLines, noLf] using ih
    · simp only [hb, ↓reduceIte]
      cases ls with
      | nil => simp [noLfLines]
      | cons l ls' => simpa [noLfLines, noLf, hb] using ih

theorem unlines_append (l1 l2 : List (List UInt8)) :
    unlines (l1 ++ l2) = unlines l1 ++ unlines l2 := by
  simp [unlines, List.flatMap_append]

theorem linesAndTail_append_lf (l y : List UInt8) (hl : noLf l = true) :
    linesAndTail (l ++ 10 :: y) = (l :: (linesAndTail y).1, (linesAndTail y).2) := by
  induction l with
  | nil => simp [linesAndTail]
  | cons b bs ih =>
    simp only [noLf, Bool.and_eq_true, bne_iff_ne, ne_eq] at hl
    obtain ⟨hb, hbs⟩ := hl
    simp only [List.cons_append]
    rw [linesAndTail, ih hbs]
    dsimp
    simp [hb]

theorem linesAndTail_unlines_append (ls : List (List UInt8)) (x : List UInt8)
    (hl : noLfLines ls = true) :
    linesAndTail (unlines ls ++ x) = (ls ++ (linesAndTail x).1, (linesAndTail x).2) := by
  induction ls with
  | nil => simp [unlines]
  | cons l ls ih =>
    simp only [noLfLines, Bool.and_eq_true] at hl
    obtain ⟨h1, h2⟩ := hl
    have hstep : unlines (l :: ls) ++ x = l ++ 10 :: (unlines ls ++ x) := by
      simp [unlines, List.append_assoc]
    rw [hstep, linesAndTail_append_lf l (unlines ls ++ x) h1, ih h2]
    rfl

theorem splitLinesAtLastBlank_append (ls p r : List (List UInt8))
    (h : splitLinesAtLastBlank ls = (p, r)) : p ++ r = ls := by
  induction ls generalizing p r with
  | nil =>
    simp only [splitLinesAtLastBlank, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons l ls ih =>
    rcases h2 : splitLinesAtLastBlank ls with ⟨p', r'⟩
    have ih' := ih p' r' h2
    simp only [splitLinesAtLastBlank, h2] at h
    cases p' with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at h
      by_cases hb : isBlankLine l = true
      · simp only [hb] at h
        obtain ⟨rfl, rfl⟩ := h; simp [ih']
      · simp only [hb] at h
        obtain ⟨rfl, rfl⟩ := h; simpa using ih'
    | cons p0 ps =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [ih']

theorem splitLinesAtLastBlank_noBlank (ls p r : List (List UInt8))
    (h : splitLinesAtLastBlank ls = (p, r)) : noBlankLines r = true := by
  induction ls generalizing p r with
  | nil =>
    simp only [splitLinesAtLastBlank, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; rfl
  | cons l ls ih =>
    rcases h2 : splitLinesAtLastBlank ls with ⟨p', r'⟩
    have ih' := ih p' r' h2
    simp only [splitLinesAtLastBlank, h2] at h
    cases p' with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at h
      by_cases hb : isBlankLine l = true
      · simp only [hb] at h
        obtain ⟨_, rfl⟩ := h; exact ih'
      · simp only [hb] at h
        obtain ⟨_, rfl⟩ := h; simp [noBlankLines, hb, ih']
    | cons p0 ps =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h; exact ih'

theorem splitLinesAtLastBlank_endsWith (ls p r : List (List UInt8))
    (h : splitLinesAtLastBlank ls = (p, r)) (hne : p ≠ []) : endsWithBlank p = true := by
  induction ls generalizing p r with
  | nil =>
    simp only [splitLinesAtLastBlank, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; exact absurd rfl hne
  | cons l ls ih =>
    rcases h2 : splitLinesAtLastBlank ls with ⟨p', r'⟩
    simp only [splitLinesAtLastBlank, h2] at h
    cases p' with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at h
      by_cases hb : isBlankLine l = true
      · simp only [hb] at h
        obtain ⟨rfl, _⟩ := h; simp [endsWithBlank, hb]
      · simp only [hb] at h
        obtain ⟨rfl, _⟩ := h; exact absurd rfl hne
    | cons p0 ps =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      have ih' := ih (p0 :: ps) r' h2 (by simp)
      simpa [endsWithBlank] using ih'

theorem splitLinesAtLastBlank_noLf (ls p r : List (List UInt8))
    (h : splitLinesAtLastBlank ls = (p, r)) (hl : noLfLines ls = true) : noLfLines p = true := by
  induction ls generalizing p r with
  | nil =>
    simp only [splitLinesAtLastBlank, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; rfl
  | cons l ls ih =>
    simp only [noLfLines, Bool.and_eq_true] at hl
    obtain ⟨h1, h2⟩ := hl
    rcases h3 : splitLinesAtLastBlank ls with ⟨p', r'⟩
    have ih' := ih p' r' h3 h2
    simp only [splitLinesAtLastBlank, h3] at h
    cases p' with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at h
      by_cases hb : isBlankLine l = true
      · simp only [hb] at h
        obtain ⟨rfl, _⟩ := h; simp [noLfLines, h1]
      · simp only [hb] at h
        obtain ⟨rfl, _⟩ := h; simp [noLfLines]
    | cons p0 ps =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h; simpa [noLfLines, h1] using ih'

theorem splitLinesAtLastBlank_shift (pl l2 : List (List UInt8)) (hp : pl ≠ [])
    (he : endsWithBlank pl = true) :
    splitLinesAtLastBlank (pl ++ l2) =
      (pl ++ (splitLinesAtLastBlank l2).1, (splitLinesAtLastBlank l2).2) := by
  induction pl with
  | nil => exact absurd rfl hp
  | cons l ls ih =>
    rcases h2 : splitLinesAtLastBlank l2 with ⟨p2, r2⟩
    cases ls with
    | nil =>
      simp only [endsWithBlank] at he
      simp only [List.cons_append, List.nil_append]
      rw [splitLinesAtLastBlank, h2]
      cases p2 with
      | nil => simp [he]
      | cons q qs => simp
    | cons l0 ls0 =>
      simp only [endsWithBlank] at he
      have ih' := ih (by simp) he
      simp only [List.cons_append] at ih' ⊢
      rw [splitLinesAtLastBlank, ih', h2]
      simp

theorem blocksOf_ne_nil (ls : List (List UInt8)) (he : endsWithBlank ls = true) : blocksOf ls ≠ [] := by
  induction ls with
  | nil => simp [endsWithBlank] at he
  | cons l ls ih =>
    cases ls with
    | nil =>
      simp only [endsWithBlank] at he
      simp [blocksOf, he]
    | cons l0 ls0 =>
      simp only [endsWithBlank] at he
      have ih' := ih he
      have h1 : blocksOf (l :: l0 :: ls0) =
          (if isBlankLine l then [[l]] ++ blocksOf (l0 :: ls0)
           else match blocksOf (l0 :: ls0) with | [] => [[l]] | b :: bs => (l :: b) :: bs) := by
        rw [blocksOf]
      rw [h1]
      by_cases hb : isBlankLine l = true
      · simp [hb]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        cases hq : blocksOf (l0 :: ls0) with
        | nil => exact absurd hq ih'
        | cons b bs => simp

theorem blocksOf_append (pl p2 : List (List UInt8)) (hp : pl ≠ [])
    (he : endsWithBlank pl = true) :
    blocksOf (pl ++ p2) = blocksOf pl ++ blocksOf p2 := by
  induction pl with
  | nil => exact absurd rfl hp
  | cons l ls ih =>
    cases ls with
    | nil =>
      simp only [endsWithBlank] at he
      simp only [List.cons_append, List.nil_append]
      simp [blocksOf, he, List.append_nil]
    | cons l0 ls0 =>
      simp only [endsWithBlank] at he
      have ih' := ih (by simp) he
      have hne := blocksOf_ne_nil (l0 :: ls0) he
      simp only [List.cons_append] at ih' ⊢
      have h1 : blocksOf (l :: (l0 :: (ls0 ++ p2))) =
          (if isBlankLine l then [[l]] ++ blocksOf (l0 :: (ls0 ++ p2))
           else match blocksOf (l0 :: (ls0 ++ p2)) with | [] => [[l]] | b :: bs => (l :: b) :: bs) := by
        rw [blocksOf]
      have h2 : blocksOf (l :: l0 :: ls0) =
          (if isBlankLine l then [[l]] ++ blocksOf (l0 :: ls0)
           else match blocksOf (l0 :: ls0) with | [] => [[l]] | b :: bs => (l :: b) :: bs) := by
        rw [blocksOf]
      rw [h1, h2]
      by_cases hb : isBlankLine l = true
      · simp only [hb, ↓reduceIte]
        simp [ih']
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [ih']
        cases hq : blocksOf (l0 :: ls0) with
        | nil => exact absurd hq hne
        | cons b bs => simp

/-- The buffer is its complete-frame prefix followed by its residual. -/
theorem buf_eq_unlines_prefix (buf : List UInt8) :
    buf = unlines (splitLinesAtLastBlank (linesAndTail buf).1).1 ++ frameResidual buf := by
  let la := (linesAndTail buf).1
  let ta := (linesAndTail buf).2
  let pl := (splitLinesAtLastBlank la).1
  let rl := (splitLinesAtLastBlank la).2
  have hsplit : pl ++ rl = la := splitLinesAtLastBlank_append la pl rl rfl
  calc buf = unlines la ++ ta := (unlines_linesAndTail buf).symm
    _ = unlines (pl ++ rl) ++ ta := by rw [hsplit]
    _ = (unlines pl ++ unlines rl) ++ ta := by rw [unlines_append]
    _ = unlines pl ++ (unlines rl ++ ta) := List.append_assoc _ _ _
    _ = unlines pl ++ frameResidual buf := rfl

theorem frameResidual_length_le (buf : List UInt8) : (frameResidual buf).length ≤ buf.length := by
  calc (frameResidual buf).length
    _ ≤ (unlines (splitLinesAtLastBlank (linesAndTail buf).1).1).length + (frameResidual buf).length := by
        omega
    _ = (unlines (splitLinesAtLastBlank (linesAndTail buf).1).1 ++ frameResidual buf).length := by
        rw [List.length_append]
    _ = buf.length := by rw [← buf_eq_unlines_prefix buf]

/-- **Compositionality fact 2** (frame/residual append law, block side). -/
theorem frameBlocks_append (a b : List UInt8) :
    frameBlocks (a ++ b) = frameBlocks a ++ frameBlocks (frameResidual a ++ b) := by
  let la := (linesAndTail a).1
  let ta := (linesAndTail a).2
  let pl := (splitLinesAtLastBlank la).1
  let rl := (splitLinesAtLastBlank la).2
  have hsplit : pl ++ rl = la := splitLinesAtLastBlank_append la pl rl rfl
  by_cases hpl : pl = []
  · have hrl : rl = la := by simpa [hpl] using hsplit
    have hres : frameResidual a = a := by
      change unlines rl ++ ta = a
      rw [hrl, ← unlines_linesAndTail a]
    have hfb : frameBlocks a = [] := by
      change blocksOf pl = []; rw [hpl]; rfl
    rw [hres, hfb, List.nil_append]
  · have hnl : noLfLines pl = true :=
      splitLinesAtLastBlank_noLf la pl rl rfl (noLfLines_linesAndTail a)
    have hend : endsWithBlank pl = true := splitLinesAtLastBlank_endsWith la pl rl rfl hpl
    have h2 : a = unlines pl ++ frameResidual a := by
      calc a = unlines la ++ ta := (unlines_linesAndTail a).symm
        _ = unlines (pl ++ rl) ++ ta := by rw [hsplit]
        _ = (unlines pl ++ unlines rl) ++ ta := by rw [unlines_append]
        _ = unlines pl ++ (unlines rl ++ ta) := List.append_assoc _ _ _
        _ = unlines pl ++ frameResidual a := rfl
    have hab : a ++ b = unlines pl ++ (frameResidual a ++ b) := by
      rw [congrArg (fun x => x ++ b) h2, List.append_assoc]
    have hlt : linesAndTail (a ++ b) =
        (pl ++ (linesAndTail (frameResidual a ++ b)).1, (linesAndTail (frameResidual a ++ b)).2) := by
      rw [hab]; exact linesAndTail_unlines_append pl _ hnl
    have hsh : splitLinesAtLastBlank (linesAndTail (a ++ b)).1 =
        (pl ++ (splitLinesAtLastBlank (linesAndTail (frameResidual a ++ b)).1).1,
         (splitLinesAtLastBlank (linesAndTail (frameResidual a ++ b)).1).2) := by
      rw [hlt]; exact splitLinesAtLastBlank_shift pl _ hpl hend
    unfold frameBlocks
    rw [hsh]
    dsimp
    rw [blocksOf_append pl _ hpl hend]

/-- **Compositionality fact 2** (frame/residual append law, residual side). -/
theorem frameResidual_append (a b : List UInt8) :
    frameResidual (a ++ b) = frameResidual (frameResidual a ++ b) := by
  let la := (linesAndTail a).1
  let ta := (linesAndTail a).2
  let pl := (splitLinesAtLastBlank la).1
  let rl := (splitLinesAtLastBlank la).2
  have hsplit : pl ++ rl = la := splitLinesAtLastBlank_append la pl rl rfl
  by_cases hpl : pl = []
  · have hrl : rl = la := by simpa [hpl] using hsplit
    have hres : frameResidual a = a := by
      change unlines rl ++ ta = a
      rw [hrl, ← unlines_linesAndTail a]
    rw [hres]
  · have hnl : noLfLines pl = true :=
      splitLinesAtLastBlank_noLf la pl rl rfl (noLfLines_linesAndTail a)
    have hend : endsWithBlank pl = true := splitLinesAtLastBlank_endsWith la pl rl rfl hpl
    have h2 : a = unlines pl ++ frameResidual a := by
      calc a = unlines la ++ ta := (unlines_linesAndTail a).symm
        _ = unlines (pl ++ rl) ++ ta := by rw [hsplit]
        _ = (unlines pl ++ unlines rl) ++ ta := by rw [unlines_append]
        _ = unlines pl ++ (unlines rl ++ ta) := List.append_assoc _ _ _
        _ = unlines pl ++ frameResidual a := rfl
    have hab : a ++ b = unlines pl ++ (frameResidual a ++ b) := by
      rw [congrArg (fun x => x ++ b) h2, List.append_assoc]
    have hlt : linesAndTail (a ++ b) =
        (pl ++ (linesAndTail (frameResidual a ++ b)).1, (linesAndTail (frameResidual a ++ b)).2) := by
      rw [hab]; exact linesAndTail_unlines_append pl _ hnl
    have hsh : splitLinesAtLastBlank (linesAndTail (a ++ b)).1 =
        (pl ++ (splitLinesAtLastBlank (linesAndTail (frameResidual a ++ b)).1).1,
         (splitLinesAtLastBlank (linesAndTail (frameResidual a ++ b)).1).2) := by
      rw [hlt]; exact splitLinesAtLastBlank_shift pl _ hpl hend
    unfold frameResidual
    rw [hsh, hlt]
    dsimp
    rfl

/-! ### W3C SSE frame decoding (after framing) -/

/-- Accumulated field state while decoding one frame block. -/
structure SseFieldState where
  ev       : String := "message"
  id?      : Option String := none
  retryMs? : Option Nat := none
  dlines   : List String := []

/-- Split a field line at its first `:` (the field name keeps everything before it). -/
def takeUntilColon : List UInt8 → List UInt8 × List UInt8
  | [] => ([], [])
  | 58 :: bs => ([], bs)
  | b :: bs => let (f, v) := takeUntilColon bs; (b :: f, v)

/-- W3C SSE §9.2.6: strip at most one leading space from a field value. -/
def stripOneSpace : List UInt8 → List UInt8
  | 32 :: bs => bs
  | bs => bs

/-- Kernel-reducible byte-list → `String` decode. -/
def bytesToString (bs : List UInt8) : String := String.ofList (bs.map (fun b => Char.ofNat b.toNat))

/-- W3C SSE §9.2.6 `retry:`: digits `0..9` only. -/
def parseDigitsAux : List UInt8 → Nat → Option Nat
  | [], acc => some acc
  | b :: bs, acc => if 48 ≤ b && b ≤ 57 then parseDigitsAux bs (acc * 10 + (b - 48).toNat) else none

def parseDigits (bs : List UInt8) : Option Nat :=
  if bs.isEmpty then none else parseDigitsAux bs 0

/-- Fold one terminated line into the field state (blank lines and `:` comments are ignored). -/
def decLine (s : SseFieldState) (l : List UInt8) : SseFieldState :=
  match l with
  | [] => s
  | b :: rest =>
    if b = 58 then s
    else
      let (f, v) := takeUntilColon (b :: rest)
      let val := bytesToString (stripOneSpace v)
      if bytesToString f = "data" then { s with dlines := s.dlines ++ [val] }
      else if bytesToString f = "event" then { s with ev := val }
      else if bytesToString f = "id" then { s with id? := some val }
      else if bytesToString f = "retry" then { s with retryMs? := parseDigits v }
      else s

/-- Join multiple `data:` lines with `\n` (W3C SSE §9.2.6). -/
def joinLines : List String → String
  | [] => ""
  | [s] => s
  | s :: ss => s ++ "\n" ++ joinLines ss

/-- Decode one frame block; `none` when it carried no `data:` field. -/
def decodeBlock (blk : List (List UInt8)) : Option SseEvent :=
  let s := blk.foldl decLine {}
  if s.dlines.isEmpty then none
  else some { event := if s.ev.isEmpty then "message" else s.ev, id? := s.id?, retryMs? := s.retryMs?,
              data := joinLines s.dlines }

def decodeBlocks (bs : List (List (List UInt8))) : List SseEvent := bs.filterMap decodeBlock

theorem decodeBlocks_append (x y : List (List (List UInt8))) :
    decodeBlocks (x ++ y) = decodeBlocks x ++ decodeBlocks y := by
  simp [decodeBlocks, List.filterMap_append]

theorem list_toArray_append {α : Type _} (x y : List α) : (x ++ y).toArray = x.toArray ++ y.toArray := by
  simp [List.toArray]

/-! ### `ByteArray` ↔ `List UInt8` bridge -/

def bytesOf (ba : ByteArray) : List UInt8 := ba.data.toList
def baOf (l : List UInt8) : ByteArray := ByteArray.mk (Array.mk l)

theorem bytesOf_append (a b : ByteArray) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := by
  simp [bytesOf]

theorem baOf_bytesOf (ba : ByteArray) : baOf (bytesOf ba) = ba := by
  cases ba; simp [baOf, bytesOf]

theorem bytesOf_baOf (l : List UInt8) : bytesOf (baOf l) = l := by
  simp [baOf, bytesOf]

theorem size_eq_length_bytesOf (ba : ByteArray) : ba.size = (bytesOf ba).length := by
  simp [bytesOf, ← ByteArray.size_data]

theorem size_baOf (l : List UInt8) : (baOf l).size = l.length := by
  rw [size_eq_length_bytesOf, bytesOf_baOf]

theorem size_extract_le (ba : ByteArray) (b e : Nat) : (ba.extract b e).size ≤ e - b := by
  simp; omega

theorem toByteArray_size_le (s : LeanSys.Posix.ByteSlice) : s.toByteArray.size ≤ s.len := by
  unfold LeanSys.Posix.ByteSlice.toByteArray
  by_cases h : (s.off == 0 && s.len == s.ba.size) = true
  · simp only [h, ↓reduceIte]
    simp at h
    omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [ByteArray.size_extract]
    omega

theorem ofByteArray_toByteArray (ba : ByteArray) :
    (LeanSys.Posix.ByteSlice.ofByteArray ba).toByteArray = ba := by
  simp [LeanSys.Posix.ByteSlice.ofByteArray, LeanSys.Posix.ByteSlice.toByteArray]

/-! ### Wave 2c — raw-byte SSE stream with the frozen split law -/

/-- One raw-byte SSE stream. Capacity is the pre-decode `pending` buffer, not the shipped
    decoded `carry` (`LeanSys/Sse.lean:132`). -/
structure SseByteStream where
  pending    : ByteArray
  maxPending : Nat

/-- Empty pending buffer with the given raw-byte cap. -/
def SseByteStream.init (cap : Nat) : SseByteStream :=
  { pending := ByteArray.empty, maxPending := cap }

/-- Push one raw chunk. Returns decoded events plus the residual raw buffer, or `none` when the
    combined raw bytes would exceed `maxPending`. UTF-8 decode happens only after this framing step. -/
def pushChunkBytes (st : SseByteStream) (chunk : LeanSys.Posix.ByteSlice) :
    Option (Array SseEvent × SseByteStream) :=
  if st.pending.size + chunk.len > st.maxPending then none
  else
    let buf := bytesOf st.pending ++ bytesOf chunk.toByteArray
    some ((decodeBlocks (frameBlocks buf)).toArray,
          { pending := baOf (frameResidual buf), maxPending := st.maxPending })

/-- **Frozen target obligation (Wave 2c):** under raw-byte headroom, feeding `c1 ++ c2` equals
    feeding `c1` then the residual of `c2`. -/
theorem pushChunkBytes_split_law (st : SseByteStream) (c1 c2 : LeanSys.Posix.ByteSlice)
    (h : st.pending.size + c1.len + c2.len ≤ st.maxPending) :
    pushChunkBytes st (LeanSys.Posix.ByteSlice.ofByteArray (c1.toByteArray ++ c2.toByteArray)) =
      (match pushChunkBytes st c1 with
       | none => none
       | some (ev1, st1) =>
         match pushChunkBytes st1 c2 with
         | none => none
         | some (ev2, st2) => some (ev1 ++ ev2, st2)) := by
  let A := bytesOf st.pending ++ bytesOf c1.toByteArray
  let B := bytesOf c2.toByteArray
  have h1 : c1.toByteArray.size ≤ c1.len := toByteArray_size_le c1
  have h2 : c2.toByteArray.size ≤ c2.len := toByteArray_size_le c2
  have hlen : (LeanSys.Posix.ByteSlice.ofByteArray (c1.toByteArray ++ c2.toByteArray)).len
      = c1.toByteArray.size + c2.toByteArray.size := by
    simp [LeanSys.Posix.ByteSlice.ofByteArray]
  have hg1 : ¬ (st.pending.size +
      (LeanSys.Posix.ByteSlice.ofByteArray (c1.toByteArray ++ c2.toByteArray)).len > st.maxPending) := by
    rw [hlen]; omega
  have hg2 : ¬ (st.pending.size + c1.len > st.maxPending) := by omega
  have hres : (frameResidual A).length ≤ A.length := frameResidual_length_le A
  have hA : A.length = st.pending.size + c1.toByteArray.size := by
    simp [A, bytesOf, ← ByteArray.size_data]
  have hg3 : ¬ ((baOf (frameResidual A)).size + c2.len > st.maxPending) := by
    rw [size_baOf]; omega
  have hbuf : bytesOf st.pending ++
      bytesOf (LeanSys.Posix.ByteSlice.ofByteArray (c1.toByteArray ++ c2.toByteArray)).toByteArray =
      A ++ B := by
    rw [ofByteArray_toByteArray, bytesOf_append]
    simp [A, B, List.append_assoc]
  have hp1 : pushChunkBytes st c1 =
      some ((decodeBlocks (frameBlocks A)).toArray,
            { pending := baOf (frameResidual A), maxPending := st.maxPending }) := by
    simp only [pushChunkBytes, hg2, ↓reduceIte]; rfl
  have hp2 : pushChunkBytes ({ pending := baOf (frameResidual A), maxPending := st.maxPending }) c2 =
      some ((decodeBlocks (frameBlocks (frameResidual A ++ B))).toArray,
            { pending := baOf (frameResidual (frameResidual A ++ B)), maxPending := st.maxPending }) := by
    simp only [pushChunkBytes, hg3, ↓reduceIte, bytesOf_baOf]; rfl
  have hp3 : pushChunkBytes st
        (LeanSys.Posix.ByteSlice.ofByteArray (c1.toByteArray ++ c2.toByteArray)) =
      some ((decodeBlocks (frameBlocks (A ++ B))).toArray,
            { pending := baOf (frameResidual (A ++ B)), maxPending := st.maxPending }) := by
    simp only [pushChunkBytes, hg1, ↓reduceIte, hbuf]
  rw [hp3, hp1]
  dsimp
  rw [hp2]
  dsimp
  rw [frameBlocks_append A B, frameResidual_append A B, decodeBlocks_append, list_toArray_append]

/-- Split law, over-cap rejection, and one non-vacuous frame. `fun _ _ => none` fails (c);
    `fun st _ => some (#[], st)` fails (c) too. -/
def SseSplitSpec
    (push : SseByteStream → LeanSys.Posix.ByteSlice → Option (Array SseEvent × SseByteStream)) : Prop :=
  (∀ st c1 c2, st.pending.size + c1.len + c2.len ≤ st.maxPending →
    push st (LeanSys.Posix.ByteSlice.ofByteArray (c1.toByteArray ++ c2.toByteArray)) =
      (match push st c1 with
       | none => none
       | some (ev1, st1) =>
         match push st1 c2 with
         | none => none
         | some (ev2, st2) => some (ev1 ++ ev2, st2))) ∧
  (∀ st c, st.pending.size + c.len > st.maxPending → push st c = none) ∧
  (∀ cap, cap ≥ 10 →
    (push (SseByteStream.init cap) (LeanSys.Posix.ByteSlice.ofString "data: ok\n\n")).map Prod.fst
      = some #[{ event := "message", data := "ok", id? := none, retryMs? := none }])

/-- Frozen target obligation (Wave 2c) -/
theorem pushChunkBytes_spec : SseSplitSpec pushChunkBytes := by
  refine ⟨pushChunkBytes_split_law, ?_, ?_⟩
  · intro st c hc
    simp only [pushChunkBytes, hc, ↓reduceIte]
  · intro cap hcap
    have hlen : (LeanSys.Posix.ByteSlice.ofString "data: ok\n\n").len = 10 := by decide
    have hg : ¬ ((SseByteStream.init cap).pending.size +
        (LeanSys.Posix.ByteSlice.ofString "data: ok\n\n").len > (SseByteStream.init cap).maxPending) := by
      rw [hlen]; simp [SseByteStream.init]; omega
    simp only [pushChunkBytes, hg, ↓reduceIte]
    rfl

/-- Whole-buffer view of one byte. -/
def oneByte (b : UInt8) : LeanSys.Posix.ByteSlice :=
  { ba := ByteArray.empty.push b, off := 0, len := 1 }

/-- Concrete mutant: accepts a chunk only when its length is exactly 2, so each half of a
    1+1 split is dropped while the concatenation is kept. -/
def splitLossMutant (st : SseByteStream) (chunk : LeanSys.Posix.ByteSlice) :
    Option (Array SseEvent × SseByteStream) :=
  if chunk.len = 2 ∧ st.pending.size + chunk.len ≤ st.maxPending then
    some (#[], { pending := ByteArray.empty, maxPending := st.maxPending })
  else
    none

theorem oneByte_len (b : UInt8) : (oneByte b).len = 1 := rfl

theorem oneByte_toByteArray (b : UInt8) : (oneByte b).toByteArray = ByteArray.empty.push b := by
  simp [oneByte, LeanSys.Posix.ByteSlice.toByteArray]

theorem split_concat_len (b c : UInt8) :
    (LeanSys.Posix.ByteSlice.ofByteArray ((oneByte b).toByteArray ++ (oneByte c).toByteArray)).len = 2 := by
  rw [oneByte_toByteArray, oneByte_toByteArray]
  simp [LeanSys.Posix.ByteSlice.ofByteArray]

theorem splitLoss_whole_some :
    splitLossMutant { pending := ByteArray.empty, maxPending := 8 }
      (LeanSys.Posix.ByteSlice.ofByteArray ((oneByte 97).toByteArray ++ (oneByte 98).toByteArray)) =
      some (#[], { pending := ByteArray.empty, maxPending := 8 }) := by
  simp [splitLossMutant, split_concat_len]

theorem splitLoss_half_none (b : UInt8) :
    splitLossMutant { pending := ByteArray.empty, maxPending := 8 } (oneByte b) = none := by
  simp [splitLossMutant, oneByte_len]

theorem splitLossMutant_refuted : ¬ SseSplitSpec splitLossMutant := by
  intro hspec
  let st : SseByteStream := { pending := ByteArray.empty, maxPending := 8 }
  let c1 := oneByte 97
  let c2 := oneByte 98
  have hroom : st.pending.size + c1.len + c2.len ≤ st.maxPending := by
    simp [st, c1, c2, oneByte_len]
  have h := hspec.1 st c1 c2 hroom
  rw [show c1.toByteArray ++ c2.toByteArray = (oneByte 97).toByteArray ++ (oneByte 98).toByteArray from rfl,
      splitLoss_whole_some, splitLoss_half_none] at h
  cases h

end LeanSys.Sse
