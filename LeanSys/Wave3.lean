/-
  Wave 3 — `@[csimp]` hot-path dogfooding (`docs/ROADMAP_V2.md` §5).

  Frozen obligations from §5.2 live here in constant-replacement shape:
  `@X_ref = @X_opt` with zero applied arguments and zero hypotheses (§5.0, §5.3).

  `0 import Lean`, `0 sorryAx`, `0 Lean.ofReduceBool` (no `native_decide` / `bv_decide`).
-/
import LeanSys.Hash
import LeanSys.Codec

namespace LeanSys.Hash

open LeanSys.Posix

/-! ## §5.2 — 3-probe Bloom mask: `List.foldl` reference vs unrolled kernel -/

/-- **Slow reference** (`@X_ref`): compute the probe bit-set by folding a `List` of the three
    byte positions `[0, 21, 42]` — a genuinely different algorithm from the unrolled kernel. -/
def bloomProbeMaskRef (h : UInt64) : UInt64 :=
  (([0, 21, 42] : List UInt64).foldl
    (fun m s => m ||| ((1 : UInt64) <<< ((h >>> s) &&& 63))) 0)

/-- **Fast optimized** (`@X_opt`): unrolled three-shift OR constant-folds to the shipped
    `bloomProbeMask` scalar kernel (`LeanSys/Hash.lean`) — the `@[csimp]` RHS. -/
def bloomProbeMaskOpt (h : UInt64) : UInt64 :=
  ((1 : UInt64) <<< (h &&& 63))
    ||| ((1 : UInt64) <<< ((h >>> 21) &&& 63))
    ||| ((1 : UInt64) <<< ((h >>> 42) &&& 63))

/-- `List.foldl` + shift algebra: the `[0, 21, 42]` fold unfolds to the unrolled kernel. -/
theorem bloomProbeMaskRef_eq_opt (h : UInt64) :
    bloomProbeMaskRef h = bloomProbeMaskOpt h := by
  simp [bloomProbeMaskRef, bloomProbeMaskOpt, List.foldl]

/-- **`@[csimp]` constant replacement** (`@X_ref = @X_opt`). -/
@[csimp] theorem bloomProbeMask_csimp : @bloomProbeMaskRef = @bloomProbeMaskOpt := by
  funext h
  exact bloomProbeMaskRef_eq_opt h

/-- **Already proved on main** — `LeanSys/Hash.lean`, zero false negatives.
    This is the *only* Bloom membership law: a 64-bit 3-probe OR-mask collides even when
    `xxh64String` is injective on the trace, so there is no `∀ q` Bloom exactness theorem. -/
theorem bloom_no_false_negative_main (f h : UInt64) :
    bloomContains (bloomInsert f h) h = true :=
  bloom_no_false_negative f h

/-- **Frozen target obligation (Wave 3):** the fold reference equals the shipped scalar kernel
    on every hash word. -/
theorem bloomProbeMaskRef_eq_shipped (h : UInt64) :
    bloomProbeMaskRef h = bloomProbeMask h := by
  simp [bloomProbeMaskRef, bloomProbeMask, List.foldl]

/-- **Frozen target obligation (Wave 3):** the unrolled kernel equals the shipped scalar kernel. -/
theorem bloomProbeMaskOpt_eq_shipped (h : UInt64) :
    bloomProbeMaskOpt h = bloomProbeMask h := by
  simp [bloomProbeMaskOpt, bloomProbeMask]

/-- The Bloom filter built by folding `bloomInsert` over a key trace. -/
def bloomOfTrace (keys : List String) : UInt64 :=
  keys.foldl (fun f k => bloomInsert f (LeanSys.Hash.xxh64String k)) 0

/-- OR-insertion is monotone for membership: a mask that already reports `h` present keeps
    reporting it present after any further `bloomInsert`. -/
theorem bloomContains_insert (m h h' : UInt64) (hc : bloomContains m h = true) :
    bloomContains (bloomInsert m h') h = true := by
  simp only [bloomContains, bloomInsert, beq_iff_eq] at hc ⊢
  have key : (m ||| bloomProbeMask h') &&& bloomProbeMask h
      = (m &&& bloomProbeMask h) ||| (bloomProbeMask h' &&& bloomProbeMask h) := by
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases m.toBitVec.getLsbD i <;> cases (bloomProbeMask h).toBitVec.getLsbD i <;>
      cases (bloomProbeMask h').toBitVec.getLsbD i <;> rfl
  rw [key, hc]
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases (bloomProbeMask h).toBitVec.getLsbD i <;>
    cases (bloomProbeMask h').toBitVec.getLsbD i <;> rfl

/-- Folding `bloomInsert` over any key list preserves an already-present hash. -/
theorem bloomContains_fold (keys : List String) (m x : UInt64) (hc : bloomContains m x = true) :
    bloomContains (keys.foldl (fun f k => bloomInsert f (LeanSys.Hash.xxh64String k)) m) x = true := by
  induction keys generalizing m with
  | nil => exact hc
  | cons hd tl ih =>
    exact ih (bloomInsert m (LeanSys.Hash.xxh64String hd))
      (bloomContains_insert m x (LeanSys.Hash.xxh64String hd) hc)

/-- Folding `bloomInsert` over any key list reports every inserted key present, from any
    starting mask `m` (OR-insertion is monotone, so the accumulated mask keeps every probe). -/
theorem bloomContains_fold_mem (keys : List String) (m : UInt64) (k : String) (hk : k ∈ keys) :
    bloomContains (keys.foldl (fun f k => bloomInsert f (LeanSys.Hash.xxh64String k)) m)
      (LeanSys.Hash.xxh64String k) = true := by
  induction keys generalizing m with
  | nil => cases hk
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact bloomContains_fold tl (bloomInsert m (LeanSys.Hash.xxh64String k))
        (LeanSys.Hash.xxh64String k) (bloom_no_false_negative m (LeanSys.Hash.xxh64String k))
    · exact ih (bloomInsert m (LeanSys.Hash.xxh64String hd)) hk'

/-- **Frozen target obligation (Wave 3):** every key inserted into the trace filter is reported
    present. No converse: OR-mask aliasing is a false positive, not a hash collision. -/
theorem bloomOfTrace_no_false_negative (keys : List String) (k : String) (hk : k ∈ keys) :
    bloomContains (bloomOfTrace keys) (LeanSys.Hash.xxh64String k) = true :=
  bloomContains_fold_mem keys 0 k hk

/-! ## §5.2 — 8-byte little-endian load: `List.range 8` fold vs unrolled shift-or -/

/-- **Slow reference** (`@X_ref`): 8-byte little-endian load by folding `List.range 8`
    (`k ↦ ba[off+k] <<< 8k`), reusing the total `byteAt` helper. -/
def readWord64LERef (ba : ByteArray) (off : Nat) : UInt64 :=
  (List.range 8).foldl
    (fun acc k => acc ||| ((byteAt ba (off + k)).toUInt64 <<< (k.toUInt64 * 8))) 0

/-- **Fast optimized** (`@X_opt`): fully unrolled eight-byte shift-or — the `@[csimp]` RHS. -/
def readWord64LEOpt (ba : ByteArray) (off : Nat) : UInt64 :=
  (byteAt ba off).toUInt64
    ||| ((byteAt ba (off + 1)).toUInt64 <<< 8)
    ||| ((byteAt ba (off + 2)).toUInt64 <<< 16)
    ||| ((byteAt ba (off + 3)).toUInt64 <<< 24)
    ||| ((byteAt ba (off + 4)).toUInt64 <<< 32)
    ||| ((byteAt ba (off + 5)).toUInt64 <<< 40)
    ||| ((byteAt ba (off + 6)).toUInt64 <<< 48)
    ||| ((byteAt ba (off + 7)).toUInt64 <<< 56)

/-- The shipped `readWord64LE` kernel and the unrolled `readWord64LEOpt` agree on every input
    (the shipped kernel's in-bounds fast path is the `byteAt` path with the bounds discharged). -/
theorem readWord64LE_eq_opt (ba : ByteArray) (off : Nat) :
    readWord64LE ba off = readWord64LEOpt ba off := by
  unfold readWord64LE readWord64LEOpt
  by_cases h : off + 8 ≤ ba.size
  · simp only [h, ↓reduceDIte, byteAt, Nat.lt_of_lt_of_le (Nat.lt_succ_self _)]
    have h0 : off < ba.size := by omega
    have h1 : off + 1 < ba.size := by omega
    have h2 : off + 2 < ba.size := by omega
    have h3 : off + 3 < ba.size := by omega
    have h4 : off + 4 < ba.size := by omega
    have h5 : off + 5 < ba.size := by omega
    have h6 : off + 6 < ba.size := by omega
    have h7 : off + 7 < ba.size := by omega
    simp [h0, h1, h2, h3, h4, h5, h6]
  · simp only [h, ↓reduceDIte]

/-- `List.range 8` fold ≡ unrolled shift-or by `List.foldl` unfolding. -/
theorem readWord64LERef_eq_opt (ba : ByteArray) (off : Nat) :
    readWord64LERef ba off = readWord64LEOpt ba off := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp only [readWord64LERef, hr, List.foldl_cons, List.foldl_nil]
  simp [readWord64LEOpt]

/-- **`@[csimp]` constant replacement** (`@X_ref = @X_opt`). -/
@[csimp] theorem readWord64LE_csimp : @readWord64LERef = @readWord64LEOpt := by
  funext ba off
  exact readWord64LERef_eq_opt ba off

/-! ## §5.2 — fingerprint-only open-addressed lookup, exact under per-trace injectivity -/

/-- Per-trace injectivity. Global `∀ keys, CollisionFreeOn h keys` is false by pigeonhole (§5.1). -/
def CollisionFreeOn (hash : String → UInt64) (keys : List String) : Prop :=
  ∀ ⦃x⦄, x ∈ keys → ∀ ⦃y⦄, y ∈ keys → hash x = hash y → x = y

/-- Open-addressed slot. `hash` is the full 64-bit `xxh64String`, not a 6-bit Bloom probe. -/
structure HashSlot where
  key  : String
  hash : UInt64

def hashIndex (h : UInt64) (n : Nat) : Nat :=
  if n = 0 then 0 else (h % n.toUInt64).toNat

/-- Fingerprint-only lookup: match `s.hash` and never compare `s.key` (zero key-string comparisons).
    Exactness is not in this function; it is the `CollisionFreeOn` theorem below. -/
def hashIndexLookupByHash (idx : Array HashSlot) (targetHash : UInt64) : Option HashSlot :=
  idx.find? fun s => s.hash == targetHash

/-- **Frozen target obligation (Wave 3):** under per-trace injectivity a fingerprint hit is a key hit.
    This is where `CollisionFreeOn` is load-bearing — not the Bloom OR-mask. -/
theorem hashIndexLookupByHash_exact_on_trace (idx : Array HashSlot) (traceKeys : List String)
    (hcf : CollisionFreeOn (fun k => LeanSys.Hash.xxh64String k) traceKeys)
    (hmem : ∀ s ∈ idx, s.key ∈ traceKeys ∧ s.hash = LeanSys.Hash.xxh64String s.key)
    (k : String) (hk : k ∈ traceKeys) (s : HashSlot)
    (hhit : hashIndexLookupByHash idx (LeanSys.Hash.xxh64String k) = some s) :
    s.key = k := by
  have hfind : idx.find? (fun s => s.hash == LeanSys.Hash.xxh64String k) = some s := hhit
  have hin : s ∈ idx := Array.mem_of_find?_eq_some hfind
  have hpred : (s.hash == LeanSys.Hash.xxh64String k) = true :=
    Array.find?_some (p := fun x => x.hash == LeanSys.Hash.xxh64String k) (a := s) hfind
  have hhash : s.hash = LeanSys.Hash.xxh64String k := by
    simpa [beq_iff_eq] using hpred
  obtain ⟨hkeyMem, hhashKey⟩ := hmem s hin
  exact hcf hkeyMem hk (by dsimp only; exact hhashKey.symm.trans hhash)

/-- Two stored keys that share one fingerprint. Without `CollisionFreeOn`, fingerprint lookup
    returns the first slot — the wrong key. -/
def collidingTwoKeyMutant : Array HashSlot :=
  #[⟨"alpha", 1⟩, ⟨"beta", 1⟩]

theorem collidingTwoKeyMutant_wrong_key :
    (hashIndexLookupByHash collidingTwoKeyMutant 1).map HashSlot.key = some "alpha" ∧
    (hashIndexLookupByHash collidingTwoKeyMutant 1).map HashSlot.key ≠ some "beta" := by
  decide

/-! ## §5.2 — slice hash: single-word `List.range` reference vs 4×32B unrolled kernel -/

/-- Shifting a `List.range` fold: the tail of `range (m + n)` continues at index `m`. -/
private theorem foldl_range_shift {α : Type} (f : α → Nat → α) (a : α) (m n : Nat) :
    (List.range (m + n)).foldl f a
      = (List.range n).foldl (fun acc k => f acc (m + k)) ((List.range m).foldl f a) := by
  rw [List.range_add, List.foldl_append, List.foldl_map]

/-- Unrolling a `List.range` fold four indices per step (`4 * n` = `n` blocks of four). -/
private theorem foldl_range_mul4 {α : Type} (f : α → Nat → α) (a : α) (n : Nat) :
    (List.range (4 * n)).foldl f a
      = (List.range n).foldl
          (fun acc k => f (f (f (f acc (4 * k)) (4 * k + 1)) (4 * k + 2)) (4 * k + 3)) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h4 : 4 * (n + 1) = 4 * n + 4 := by omega
    have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
    rw [h4, foldl_range_shift, ih, hr4]
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero]

/-- The shipped strided core `mixWords` (`LeanSys/Hash.lean`) is the `List.range` word fold:
    it consumes `⌊(endOff - i) / 8⌋` words at `i + k * 8` and stops at `i + 8 * ⌊(endOff - i) / 8⌋`. -/
private theorem mixWords_eq (ba : ByteArray) (endOff : Nat) (hend : endOff ≤ ba.size) :
    ∀ (d i : Nat) (acc : UInt64), endOff - i = d → i ≤ endOff →
      mixWords ba endOff i acc
        = ((List.range ((endOff - i) / 8)).foldl
            (fun a k => LeanSys.Spec.mix64Word a (readWord64LE ba (i + k * 8))) acc,
           i + 8 * ((endOff - i) / 8)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i acc hd hi
    rw [mixWords.eq_1]
    split
    · rename_i h32
      have hrec := ih (endOff - (i + 32)) (by omega) (i + 32)
        (LeanSys.Spec.mix64Word
          (LeanSys.Spec.mix64Word
            (LeanSys.Spec.mix64Word
              (LeanSys.Spec.mix64Word acc (readWord64LE ba i)) (readWord64LE ba (i + 8)))
            (readWord64LE ba (i + 16))) (readWord64LE ba (i + 24))) rfl (by omega)
      have h4 : (endOff - i) / 8 = 4 + (endOff - (i + 32)) / 8 := by omega
      have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
      have hblock : (List.range 4).foldl
          (fun a k => LeanSys.Spec.mix64Word a (readWord64LE ba (i + k * 8))) acc
          = LeanSys.Spec.mix64Word
              (LeanSys.Spec.mix64Word
                (LeanSys.Spec.mix64Word
                  (LeanSys.Spec.mix64Word acc (readWord64LE ba i)) (readWord64LE ba (i + 8)))
                (readWord64LE ba (i + 16))) (readWord64LE ba (i + 24)) := by
        rw [hr4]
        simp only [List.foldl_cons, List.foldl_nil]
        have j0 : i + 0 * 8 = i := by omega
        have j1 : i + 1 * 8 = i + 8 := by omega
        have j2 : i + 2 * 8 = i + 16 := by omega
        have j3 : i + 3 * 8 = i + 24 := by omega
        rw [j0, j1, j2, j3]
      rw [hrec, h4, foldl_range_shift, hblock]
      have hfn : (fun acc k => LeanSys.Spec.mix64Word acc (readWord64LE ba (i + (4 + k) * 8)))
          = (fun a k => LeanSys.Spec.mix64Word a (readWord64LE ba (i + 32 + k * 8))) := by
        funext a k
        have hk : i + (4 + k) * 8 = i + 32 + k * 8 := by omega
        rw [hk]
      simp only [hfn]
      apply Prod.ext
      · rfl
      · omega
    · split
      · rename_i h8
        have hrec := ih (endOff - (i + 8)) (by omega) (i + 8)
          (LeanSys.Spec.mix64Word acc (readWord64LE ba i)) rfl (by omega)
        have h1 : (endOff - i) / 8 = 1 + (endOff - (i + 8)) / 8 := by omega
        have hr1 : List.range 1 = [0] := by decide
        have hblock : (List.range 1).foldl
            (fun a k => LeanSys.Spec.mix64Word a (readWord64LE ba (i + k * 8))) acc
            = LeanSys.Spec.mix64Word acc (readWord64LE ba i) := by
          rw [hr1]
          simp only [List.foldl_cons, List.foldl_nil]
          have j0 : i + 0 * 8 = i := by omega
          rw [j0]
        rw [hrec, h1, foldl_range_shift, hblock]
        have hfn : (fun acc k => LeanSys.Spec.mix64Word acc (readWord64LE ba (i + (1 + k) * 8)))
            = (fun a k => LeanSys.Spec.mix64Word a (readWord64LE ba (i + 8 + k * 8))) := by
          funext a k
          have hk : i + (1 + k) * 8 = i + 8 + k * 8 := by omega
          rw [hk]
        simp only [hfn]
        apply Prod.ext
        · rfl
        · omega
      · rename_i h8
        have hz : (endOff - i) / 8 = 0 := by omega
        rw [hz]
        simp only [List.range_zero, List.foldl_nil, Nat.mul_zero, Nat.add_zero]

/-- **Slow reference** (`@X_ref`): the **complete** shipped `xxh64Slice` (`LeanSys/Hash.lean:71`)
    as a single-word (8-byte-per-step) loop — seed init, word loop, masked tail, final mix. -/
def xxh64SliceRef (s : LeanSys.Posix.ByteSlice) (seed : UInt64) : UInt64 :=
  let endOff := Nat.min (s.off + s.len) s.ba.size
  let acc0 : UInt64 := seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9)
  let span := endOff - s.off
  let n := span / 8
  let accW := (List.range n).foldl
    (fun a k => LeanSys.Spec.mix64Word a (readWord64LERef s.ba (s.off + k*8))) acc0
  let rem := span % 8
  let acc := if rem == 0 then accW else
    LeanSys.Spec.mix64Word accW
      (readWord64LERef s.ba (s.off + n*8) &&& ((1 <<< (rem.toUInt64 * 8)) - 1))
  let fin := LeanSys.Spec.mix64Word acc (s.len.toUInt64 ^^^ 0x94D049BB133111EB)
  if fin == 0 then 1 else fin

/-- **Fast optimized** (`@X_opt`): `@[csimp]` RHS — same computation but 32 B/step (four unrolled
    `readWord64LEOpt` loads fed to `mix64Word` in word order), same seeded init / tail / final mix. -/
def xxh64SliceOpt (s : LeanSys.Posix.ByteSlice) (seed : UInt64) : UInt64 :=
  let endOff := Nat.min (s.off + s.len) s.ba.size
  let acc0 : UInt64 := seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9)
  let span := endOff - s.off
  let n := span / 32
  let accW := (List.range n).foldl (fun a k =>
      let a := LeanSys.Spec.mix64Word a (readWord64LEOpt s.ba (s.off + k*32))
      let a := LeanSys.Spec.mix64Word a (readWord64LEOpt s.ba (s.off + k*32 + 8))
      let a := LeanSys.Spec.mix64Word a (readWord64LEOpt s.ba (s.off + k*32 + 16))
      LeanSys.Spec.mix64Word a (readWord64LEOpt s.ba (s.off + k*32 + 24))) acc0
  let i0 := s.off + n*32
  let m8 := (endOff - i0) / 8
  let acc8 := (List.range m8).foldl
    (fun a k => LeanSys.Spec.mix64Word a (readWord64LEOpt s.ba (i0 + k*8))) accW
  let i1 := i0 + m8*8
  let rem := endOff - i1
  let acc := if rem == 0 then acc8 else
    LeanSys.Spec.mix64Word acc8
      (readWord64LEOpt s.ba i1 &&& ((1 <<< (rem.toUInt64 * 8)) - 1))
  let fin := LeanSys.Spec.mix64Word acc (s.len.toUInt64 ^^^ 0x94D049BB133111EB)
  if fin == 0 then 1 else fin

/-- The 8 B/step word fold equals the 32 B/step block fold plus the single-word tail fold, on the
    same `readWord64LE` word sequence `off + k * 8` (loop-unrolling, not a syntactic copy). -/
private theorem xxh64_words_eq (ba : ByteArray) (off span : Nat) (acc0 : UInt64) :
    (List.range (span / 8)).foldl
        (fun a k => LeanSys.Spec.mix64Word a (readWord64LERef ba (off + k * 8))) acc0
      = (List.range ((span - (span / 32) * 32) / 8)).foldl
          (fun a k => LeanSys.Spec.mix64Word a
            (readWord64LEOpt ba (off + (span / 32) * 32 + k * 8)))
          ((List.range (span / 32)).foldl (fun a k =>
              let a := LeanSys.Spec.mix64Word a (readWord64LEOpt ba (off + k * 32))
              let a := LeanSys.Spec.mix64Word a (readWord64LEOpt ba (off + k * 32 + 8))
              let a := LeanSys.Spec.mix64Word a (readWord64LEOpt ba (off + k * 32 + 16))
              LeanSys.Spec.mix64Word a (readWord64LEOpt ba (off + k * 32 + 24))) acc0) := by
  have hn : span / 8 = 4 * (span / 32) + (span - (span / 32) * 32) / 8 := by omega
  have hinner : (List.range (4 * (span / 32))).foldl
      (fun a k => LeanSys.Spec.mix64Word a (readWord64LERef ba (off + k * 8))) acc0
      = (List.range (span / 32)).foldl (fun a k =>
          let a := LeanSys.Spec.mix64Word a (readWord64LEOpt ba (off + k * 32))
          let a := LeanSys.Spec.mix64Word a (readWord64LEOpt ba (off + k * 32 + 8))
          let a := LeanSys.Spec.mix64Word a (readWord64LEOpt ba (off + k * 32 + 16))
          LeanSys.Spec.mix64Word a (readWord64LEOpt ba (off + k * 32 + 24))) acc0 := by
    rw [foldl_range_mul4]
    dsimp only
    have hfn : (fun acc k => LeanSys.Spec.mix64Word
          (LeanSys.Spec.mix64Word
            (LeanSys.Spec.mix64Word
              (LeanSys.Spec.mix64Word acc (readWord64LERef ba (off + (4 * k) * 8)))
              (readWord64LERef ba (off + (4 * k + 1) * 8)))
            (readWord64LERef ba (off + (4 * k + 2) * 8)))
            (readWord64LERef ba (off + (4 * k + 3) * 8)))
        = (fun a k =>
          let a := LeanSys.Spec.mix64Word a (readWord64LEOpt ba (off + k * 32))
          let a := LeanSys.Spec.mix64Word a (readWord64LEOpt ba (off + k * 32 + 8))
          let a := LeanSys.Spec.mix64Word a (readWord64LEOpt ba (off + k * 32 + 16))
          LeanSys.Spec.mix64Word a (readWord64LEOpt ba (off + k * 32 + 24))) := by
      funext a k
      simp only [readWord64LERef_eq_opt]
      have i0 : off + (4 * k) * 8 = off + k * 32 := by omega
      have i1 : off + (4 * k + 1) * 8 = off + k * 32 + 8 := by omega
      have i2 : off + (4 * k + 2) * 8 = off + k * 32 + 16 := by omega
      have i3 : off + (4 * k + 3) * 8 = off + k * 32 + 24 := by omega
      rw [i0, i1, i2, i3]
    simp only [hfn]
  have houter : (fun acc k => LeanSys.Spec.mix64Word acc
        (readWord64LERef ba (off + (4 * (span / 32) + k) * 8)))
      = (fun a k => LeanSys.Spec.mix64Word a
          (readWord64LEOpt ba (off + (span / 32) * 32 + k * 8))) := by
    funext a k
    simp only [readWord64LERef_eq_opt]
    have hk : off + (4 * (span / 32) + k) * 8 = off + (span / 32) * 32 + k * 8 := by omega
    rw [hk]
  rw [hn, foldl_range_shift, hinner]
  dsimp only
  simp only [houter]

/-- **`@[csimp]` constant replacement** (`@X_ref = @X_opt`): both loops fold `mix64Word` over the
    *same* `readWord64LE` word sequence from the same seeded `acc0` and end in the same tail and
    final mix, so the proof is a loop-unrolling induction — **not** a `rfl` syntactic copy. -/
@[csimp] theorem xxh64Slice_csimp : @xxh64SliceRef = @xxh64SliceOpt := by
  funext s seed
  simp only [xxh64SliceRef, xxh64SliceOpt]
  obtain ⟨endOff, hend⟩ : ∃ x, x = Nat.min (s.off + s.len) s.ba.size := ⟨_, rfl⟩
  rw [← hend]
  obtain ⟨span, hspan⟩ : ∃ x, x = endOff - s.off := ⟨_, rfl⟩
  rw [← hspan]
  obtain ⟨acc0, hacc0⟩ : ∃ x, x = seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9) := ⟨_, rfl⟩
  rw [← hacc0]
  obtain ⟨n32, hn32⟩ : ∃ x, x = span / 32 := ⟨_, rfl⟩
  rw [← hn32]
  obtain ⟨i0, hi0⟩ : ∃ x, x = s.off + n32 * 32 := ⟨_, rfl⟩
  rw [← hi0]
  obtain ⟨m8, hm8⟩ : ∃ x, x = (endOff - i0) / 8 := ⟨_, rfl⟩
  rw [← hm8]
  obtain ⟨i1, hi1⟩ : ∃ x, x = i0 + m8 * 8 := ⟨_, rfl⟩
  rw [← hi1]
  have hfold := xxh64_words_eq s.ba s.off span acc0
  have hm8' : (span - (span / 32) * 32) / 8 = m8 := by omega
  have hi0' : i0 = s.off + (span / 32) * 32 := by omega
  have hrem : endOff - i1 = span % 8 := by omega
  have hi1' : i1 = s.off + (span / 8) * 8 := by omega
  simp only [hfold]
  simp only [hm8']
  simp only [hi0']
  simp only [hrem]
  simp only [hi1']
  simp only [← hn32]
  simp only [readWord64LERef_eq_opt]

/-- The `@[csimp]` replacement applied to arguments (plain theorem shape). -/
theorem xxh64SliceRef_eq_opt (s : LeanSys.Posix.ByteSlice) (seed : UInt64) :
    xxh64SliceRef s seed = xxh64SliceOpt s seed :=
  congrFun (congrFun xxh64Slice_csimp s) seed

/-- **Plain theorem (NOT `@[csimp]`)** — `ByteSlice` output equivalence on the binding boundaries
    the shipped algorithm special-cases (`off > 0`, `len = 0`, `len < 8`, `len = 32`, `len = 45`). -/
theorem xxh64Slice_slice_boundary (ba : ByteArray) (off len : Nat) (seed : UInt64)
    (h : off + len ≤ ba.size) :
    xxh64SliceRef { ba := ba, off := off, len := len } seed
      = xxh64SliceOpt { ba := ba, off := off, len := len } seed := by
  have _ := h
  exact xxh64SliceRef_eq_opt { ba := ba, off := off, len := len } seed

/-- **Frozen target obligation (Wave 3):** `len = 0` is pure seed/final mix (no words, no tail). -/
theorem xxh64SliceRef_len0 (ba : ByteArray) (off : Nat) (seed : UInt64) :
    xxh64SliceRef { ba := ba, off := off, len := 0 } seed
      = (let fin := LeanSys.Spec.mix64Word seed (0 ^^^ 0x94D049BB133111EB)
         if fin == 0 then 1 else fin) := by
  simp only [xxh64SliceRef]
  obtain ⟨endOff, hend⟩ : ∃ x, x = Nat.min (off + 0) ba.size := ⟨_, rfl⟩
  rw [← hend]
  have hle : endOff ≤ off := by
    rw [hend, Nat.add_zero]
    exact Nat.min_le_left _ _
  have hspan : endOff - off = 0 := Nat.sub_eq_zero_of_le hle
  simp only [hspan]
  have hlen0 : (0 : Nat).toUInt64 = (0 : UInt64) := by decide
  have hxor0 : seed ^^^ (0 : UInt64) = seed := by
    apply UInt64.eq_of_toBitVec_eq
    simp
  simp [hlen0, hxor0]

/-- **Frozen target obligation (Wave 3):** `len < 8` has no full words; the slice is the masked tail. -/
theorem xxh64SliceRef_len_lt8 (s : LeanSys.Posix.ByteSlice) (seed : UInt64) (h : s.len < 8) :
    xxh64SliceRef s seed
      = (let endOff := Nat.min (s.off + s.len) s.ba.size
         let acc0 : UInt64 := seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9)
         let span := endOff - s.off
         let rem := span % 8
         let acc := if rem == 0 then acc0 else
           LeanSys.Spec.mix64Word acc0
             (readWord64LERef s.ba s.off &&& ((1 <<< (rem.toUInt64 * 8)) - 1))
         let fin := LeanSys.Spec.mix64Word acc (s.len.toUInt64 ^^^ 0x94D049BB133111EB)
          if fin == 0 then 1 else fin) := by
  simp only [xxh64SliceRef]
  obtain ⟨endOff, hend⟩ : ∃ x, x = Nat.min (s.off + s.len) s.ba.size := ⟨_, rfl⟩
  rw [← hend]
  obtain ⟨span, hspan⟩ : ∃ x, x = endOff - s.off := ⟨_, rfl⟩
  rw [← hspan]
  obtain ⟨acc0, hacc0⟩ : ∃ x, x = seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9) := ⟨_, rfl⟩
  rw [← hacc0]
  have hend_le : endOff ≤ s.off + s.len := by rw [hend]; exact Nat.min_le_left _ _
  have hspan_lt : span < 8 := by omega
  have hn : span / 8 = 0 := by omega
  simp only [hn, List.range_zero, List.foldl_nil]
  rfl

-- The frozen §5.2 statement binds `endOff` without referencing it; keep the text verbatim and
-- silence only the unused-binding linter.
set_option linter.unusedVariables false in
/-- **Frozen target obligation (Wave 3) — non-zero tail.** When `s.len % 8 ≠ 0` and the slice lies
    inside `ba`, the reference mixes a masked remainder word. -/
theorem xxh64SliceRef_tail_nonzero (s : LeanSys.Posix.ByteSlice) (seed : UInt64)
    (hIn : s.off + s.len ≤ s.ba.size) (hTail : s.len % 8 ≠ 0) :
    xxh64SliceRef s seed =
      (let endOff := s.off + s.len
       let acc0 : UInt64 := seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9)
       let n := s.len / 8
       let accW := (List.range n).foldl
         (fun a k => LeanSys.Spec.mix64Word a (readWord64LERef s.ba (s.off + k * 8))) acc0
       let rem := s.len % 8
       let acc := LeanSys.Spec.mix64Word accW
         (readWord64LERef s.ba (s.off + n * 8) &&& ((1 <<< (rem.toUInt64 * 8)) - 1))
       let fin := LeanSys.Spec.mix64Word acc (s.len.toUInt64 ^^^ 0x94D049BB133111EB)
       if fin == 0 then 1 else fin) := by
  simp only [xxh64SliceRef]
  have hend : Nat.min (s.off + s.len) s.ba.size = s.off + s.len := Nat.min_eq_left hIn
  have hspan : (s.off + s.len) - s.off = s.len := by omega
  simp only [hend, hspan]
  have hcond : (s.len % 8 == 0) = false := by
    cases hc : (s.len % 8 == 0) with
    | false => rfl
    | true => exact absurd (by simpa [beq_iff_eq] using hc) hTail
  simp only [hcond]
  rfl

/-- **Frozen target obligation (Wave 3):** the single-word reference equals shipped `xxh64Slice`
    (`LeanSys/Hash.lean:71`) on every in-bounds slice. -/
theorem xxh64SliceRef_eq_shipped (s : LeanSys.Posix.ByteSlice) (seed : UInt64)
    (h : s.off + s.len ≤ s.ba.size) :
    xxh64SliceRef s seed = xxh64Slice s seed := by
  simp only [xxh64SliceRef, xxh64Slice]
  obtain ⟨endOff, hend⟩ : ∃ x, x = Nat.min (s.off + s.len) s.ba.size := ⟨_, rfl⟩
  rw [← hend]
  obtain ⟨span, hspan⟩ : ∃ x, x = endOff - s.off := ⟨_, rfl⟩
  rw [← hspan]
  obtain ⟨acc0, hacc0⟩ : ∃ x, x = seed ^^^ (s.len.toUInt64 * 0xBF58476D1CE4E5B9) := ⟨_, rfl⟩
  rw [← hacc0]
  have hend_le : endOff ≤ s.ba.size := by rw [hend]; exact Nat.min_le_right _ _
  have hend_eq : endOff = s.off + s.len := by rw [hend]; exact Nat.min_eq_left h
  have hoff_le : s.off ≤ endOff := by omega
  have hmw := mixWords_eq s.ba endOff hend_le (endOff - s.off) s.off acc0 rfl hoff_le
  simp only [hmw]
  have hfold : (List.range (span / 8)).foldl
      (fun a k => LeanSys.Spec.mix64Word a (readWord64LERef s.ba (s.off + k * 8))) acc0
      = (List.range ((endOff - s.off) / 8)).foldl
          (fun a k => LeanSys.Spec.mix64Word a (readWord64LE s.ba (s.off + k * 8))) acc0 := by
    rw [hspan]
    have hfn : (fun a k => LeanSys.Spec.mix64Word a (readWord64LERef s.ba (s.off + k * 8)))
        = (fun a k => LeanSys.Spec.mix64Word a (readWord64LE s.ba (s.off + k * 8))) := by
      funext a k
      rw [readWord64LERef_eq_opt, ← readWord64LE_eq_opt]
    rw [hfn]
  have hrem : endOff - (s.off + 8 * ((endOff - s.off) / 8)) = span % 8 := by omega
  have hi : s.off + 8 * ((endOff - s.off) / 8) = s.off + (span / 8) * 8 := by omega
  simp only [hfold]
  simp only [hrem]
  simp only [hi]
  simp only [readWord64LERef_eq_opt, ← readWord64LE_eq_opt]

end LeanSys.Hash

namespace LeanSys.Codec

open LeanSys.Posix

private def ones : Nat → Nat
  | 0 => 0
  | k + 1 => ones k + 2 ^ (8 * k)

private theorem ones_lt_pow : ∀ k, ones k < 2 ^ (8 * k)
  | 0 => by decide
  | k + 1 => by
      have ih := ones_lt_pow k
      show ones k + 2 ^ (8 * k) < 2 ^ (8 * (k + 1))
      rw [show 8 * (k + 1) = 8 * k + 8 from by omega, Nat.pow_add,
        show 2 ^ 8 = 256 from by decide]
      omega

private theorem ones8_eq : ones 8 = 0x0101010101010101 := by decide

private theorem pow8_succ (k : Nat) :
    2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
  rw [show 8 * (k + 1) = 8 * k + 8 from by omega, Nat.pow_add,
    show 2 ^ 8 = 256 from by decide]

private theorem low_mod_of_byte_zero (w k : Nat)
    (hz : (w / 2 ^ (8 * k)) % 256 = 0) :
    w % 2 ^ (8 * (k + 1)) = w % 2 ^ (8 * k) := by
  rw [pow8_succ]
  have h := @Nat.mod_mul (2 ^ (8 * k)) 256 w
  rw [hz, Nat.mul_zero, Nat.add_zero] at h
  exact h

private theorem mod_sub_of_dvd (M C P : Nat) (hP : 0 < P) (hdvd : P ∣ M)
    (hCM : C ≤ M) :
    (M - C) % P = (P - C % P) % P := by
  obtain ⟨m, rfl⟩ := hdvd
  have hc : P * (C / P) + C % P = C := Nat.div_add_mod C P
  have hmod : C % P < P := Nat.mod_lt C hP
  have hdiv : C / P ≤ m := Nat.div_le_of_le_mul (k := P) (by omega)
  by_cases hz : C % P = 0
  · have hC : P * (C / P) = C := by omega
    have hsub : P * m - C = P * (m - C / P) := by
      calc
        P * m - C = P * m - P * (C / P) := by rw [hC]
        _ = P * (m - C / P) := by rw [Nat.mul_sub_left_distrib]
    rw [hsub, Nat.mul_mod_right, hz, Nat.sub_zero, Nat.mod_self]
  · have hsub : P * m - C = P * (m - C / P - 1) + (P - C % P) := by
      calc
        P * m - C = P * m - (P * (C / P) + C % P) := by rw [hc]
        _ = P * (m - C / P) - C % P := by
          rw [Nat.mul_sub_left_distrib]
          omega
        _ = P * (m - C / P - 1) + (P - C % P) := by
          have hm : C / P + 1 ≤ m := by
            have hlt : C / P < m := by
              rw [Nat.div_lt_iff_lt_mul hP, Nat.mul_comm]
              by_cases hq : C / P = m
              · have hcontra : C = P * m + C % P := by
                  calc
                    C = P * (C / P) + C % P := hc.symm
                    _ = P * m + C % P := by rw [hq]
                omega
              · have hqlt : C / P < m := by omega
                have hq1 : 1 ≤ m - C / P := by omega
                have hmul : P ≤ P * (m - C / P) := by
                  simpa only [Nat.mul_one] using
                    Nat.mul_le_mul_left (k := P) (n := 1) (m := m - C / P) hq1
                have hdiff : P * (m - C / P) = P * m - P * (C / P) := by
                  rw [Nat.mul_sub_left_distrib]
                have hce : C = P * (C / P) + C % P := hc.symm
                omega
            omega
          have hpred : m - C / P = (m - C / P - 1) + 1 := by omega
          have hmul : P * (m - C / P) = P * (m - C / P - 1) + P := by
            calc
              P * (m - C / P) = P * ((m - C / P - 1) + 1) :=
                congrArg (fun x => P * x) hpred
              _ = P * (m - C / P - 1) + P * 1 := Nat.mul_add P (m - C / P - 1) 1
              _ = P * (m - C / P - 1) + P := by rw [Nat.mul_one]
          rw [hmul]
          omega
    have hrem : P - C % P < P := by omega
    rw [hsub, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem]

private theorem ones_split_one : ∀ r k,
    ones ((k + r) + 1) = ones k + 2 ^ (8 * k) + 2 ^ (8 * (k + 1)) * ones r
  | 0, k => by simp [ones]
  | r + 1, k => by
      have ih := ones_split_one r k
      have hL : ones ((k + (r + 1)) + 1) = ones ((k + r) + 1) + 2 ^ (8 * ((k + r) + 1)) := by
        have hidx : (k + (r + 1)) + 1 = ((k + r) + 1) + 1 := by omega
        rw [hidx]
        simp [ones]
      rw [hL, ih]
      have hpow : 2 ^ (8 * ((k + r) + 1)) = 2 ^ (8 * (k + 1)) * 2 ^ (8 * r) := by
        have hidx : (k + r) + 1 = (k + 1) + r := by omega
        rw [hidx, show 8 * ((k + 1) + r) = 8 * (k + 1) + 8 * r from by omega,
          Nat.pow_add]
      have htail : ones (r + 1) = ones r + 2 ^ (8 * r) := by simp [ones]
      have hdis : 2 ^ (8 * (k + 1)) * ones r + 2 ^ (8 * (k + 1)) * 2 ^ (8 * r)
          = 2 ^ (8 * (k + 1)) * (ones r + 2 ^ (8 * r)) :=
        (Nat.mul_add (2 ^ (8 * (k + 1))) (ones r) (2 ^ (8 * r))).symm
      calc
        ones k + 2 ^ (8 * k) + 2 ^ (8 * (k + 1)) * ones r +
            2 ^ (8 * ((k + r) + 1))
          = ones k + 2 ^ (8 * k) + 2 ^ (8 * (k + 1)) * ones r +
              2 ^ (8 * (k + 1)) * 2 ^ (8 * r) := by rw [hpow]
        _ = ones k + 2 ^ (8 * k) +
              (2 ^ (8 * (k + 1)) * ones r + 2 ^ (8 * (k + 1)) * 2 ^ (8 * r)) := by
          omega
        _ = ones k + 2 ^ (8 * k) + 2 ^ (8 * (k + 1)) * (ones r + 2 ^ (8 * r)) := by
          rw [hdis]
        _ = ones k + 2 ^ (8 * k) + 2 ^ (8 * (k + 1)) * ones (r + 1) := by
          rw [← htail]

private theorem ones8_mod (k : Nat) (hk : k < 8) :
    ones 8 % 2 ^ (8 * (k + 1)) = ones (k + 1) := by
  have hsplit := ones_split_one (7 - k) k
  have hidx : (k + (7 - k)) + 1 = 8 := by omega
  rw [hidx] at hsplit
  rw [hsplit, Nat.add_mul_mod_self_left]
  have hlt : ones (k + 1) < 2 ^ (8 * (k + 1)) := ones_lt_pow (k + 1)
  simpa [ones] using Nat.mod_eq_of_lt hlt

private theorem sub_low_mod (w k : Nat) (hk : k < 8)
    (hz : (w / 2 ^ (8 * k)) % 256 = 0) :
    (w + (2 ^ 64 - ones 8)) % 2 ^ (8 * (k + 1))
      = (w % 2 ^ (8 * k) + (2 ^ (8 * k) * 256 - ones (k + 1))) %
          (2 ^ (8 * k) * 256) := by
  have hPpos : 0 < 2 ^ (8 * (k + 1)) := Nat.two_pow_pos _
  have hPdvd : 2 ^ (8 * (k + 1)) ∣ 2 ^ 64 := by
    refine ⟨2 ^ (64 - 8 * (k + 1)), ?_⟩
    rw [← Nat.pow_add]
    congr 1
    omega
  have hC : ones 8 ≤ 2 ^ 64 := by
    have h := ones_lt_pow 8
    simpa [show 8 * 8 = 64 from by decide] using Nat.le_of_lt h
  have hCmod : ones 8 % 2 ^ (8 * (k + 1)) = ones (k + 1) := ones8_mod k hk
  have hMmod : (2 ^ 64 - ones 8) % 2 ^ (8 * (k + 1))
      = (2 ^ (8 * (k + 1)) - ones (k + 1)) % 2 ^ (8 * (k + 1)) := by
    rw [mod_sub_of_dvd (2 ^ 64) (ones 8) (2 ^ (8 * (k + 1))) hPpos hPdvd hC, hCmod]
  calc
    (w + (2 ^ 64 - ones 8)) % 2 ^ (8 * (k + 1))
      = (w % 2 ^ (8 * (k + 1)) + (2 ^ 64 - ones 8) % 2 ^ (8 * (k + 1))) %
          2 ^ (8 * (k + 1)) := Nat.add_mod w (2 ^ 64 - ones 8) (2 ^ (8 * (k + 1)))
    _ = (w % 2 ^ (8 * (k + 1)) + (2 ^ (8 * (k + 1)) - ones (k + 1)) %
          2 ^ (8 * (k + 1))) % 2 ^ (8 * (k + 1)) := by rw [hMmod]
    _ = (w % 2 ^ (8 * (k + 1)) + (2 ^ (8 * (k + 1)) - ones (k + 1))) %
          2 ^ (8 * (k + 1)) := by
      calc
        (w % 2 ^ (8 * (k + 1)) + (2 ^ (8 * (k + 1)) - ones (k + 1)) %
            2 ^ (8 * (k + 1))) % 2 ^ (8 * (k + 1))
          = ((2 ^ (8 * (k + 1)) - ones (k + 1)) % 2 ^ (8 * (k + 1)) +
              w % 2 ^ (8 * (k + 1))) % 2 ^ (8 * (k + 1)) := by rw [Nat.add_comm]
        _ = ((2 ^ (8 * (k + 1)) - ones (k + 1)) + w % 2 ^ (8 * (k + 1))) %
              2 ^ (8 * (k + 1)) :=
          Nat.mod_add_mod (2 ^ (8 * (k + 1)) - ones (k + 1))
            (2 ^ (8 * (k + 1))) (w % 2 ^ (8 * (k + 1)))
        _ = (w % 2 ^ (8 * (k + 1)) + (2 ^ (8 * (k + 1)) - ones (k + 1))) %
              2 ^ (8 * (k + 1)) := by rw [Nat.add_comm]
    _ = (w % 2 ^ (8 * k) + (2 ^ (8 * (k + 1)) - ones (k + 1))) %
          2 ^ (8 * (k + 1)) := by rw [low_mod_of_byte_zero w k hz]
    _ = (w % 2 ^ (8 * k) + (2 ^ (8 * k) * 256 - ones (k + 1))) %
          (2 ^ (8 * k) * 256) := by rw [pow8_succ]

private theorem sub_low_high (w k : Nat) (hk : k < 8)
    (hz : (w / 2 ^ (8 * k)) % 256 = 0) :
    Nat.testBit ((w + (2 ^ 64 - ones 8)) % 2 ^ 64) (8 * k + 7) = true := by
  have hidxP : 8 * k + 7 < 8 * (k + 1) := by omega
  have hidxM : 8 * k + 7 < 64 := by omega
  have hM : Nat.testBit ((w + (2 ^ 64 - ones 8)) % 2 ^ 64) (8 * k + 7)
      = Nat.testBit (w + (2 ^ 64 - ones 8)) (8 * k + 7) := by
    rw [Nat.testBit_mod_two_pow]
    simp [hidxM]
  rw [hM]
  have hP : Nat.testBit (w + (2 ^ 64 - ones 8)) (8 * k + 7)
      = Nat.testBit ((w + (2 ^ 64 - ones 8)) % 2 ^ (8 * (k + 1))) (8 * k + 7) := by
    rw [Nat.testBit_mod_two_pow]
    simp [hidxP]
  rw [hP, sub_low_mod w k hk hz]
  have hones : ones (k + 1) = ones k + 2 ^ (8 * k) := rfl
  rw [hones]
  have hones_lt : ones k < 2 ^ (8 * k) := ones_lt_pow k
  have hlow : w % 2 ^ (8 * k) < 2 ^ (8 * k) := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases hborrow : ones k ≤ w % 2 ^ (8 * k)
  · have hval : w % 2 ^ (8 * k) + (2 ^ (8 * k) * 256 - (ones k + 2 ^ (8 * k)))
        = 2 ^ (8 * k) * 255 + (w % 2 ^ (8 * k) - ones k) := by omega
    rw [hval]
    have hrem : w % 2 ^ (8 * k) - ones k < 2 ^ (8 * k) := by omega
    have hmod : (2 ^ (8 * k) * 255 + (w % 2 ^ (8 * k) - ones k)) %
        (2 ^ (8 * k) * 256) = 2 ^ (8 * k) * 255 + (w % 2 ^ (8 * k) - ones k) := by
      apply Nat.mod_eq_of_lt
      omega
    rw [hmod, show 8 * k + 7 = 7 + 8 * k from by omega, ← Nat.testBit_div_two_pow]
    have hdiv := Nat.mul_add_div (Nat.two_pow_pos (8 * k)) 255
      (w % 2 ^ (8 * k) - ones k)
    rw [hdiv, Nat.div_eq_of_lt hrem, Nat.add_zero]
    decide
  · have hval : w % 2 ^ (8 * k) + (2 ^ (8 * k) * 256 - (ones k + 2 ^ (8 * k)))
        = 2 ^ (8 * k) * 254 + (w % 2 ^ (8 * k) + 2 ^ (8 * k) - ones k) := by omega
    rw [hval]
    have hrem : w % 2 ^ (8 * k) + 2 ^ (8 * k) - ones k < 2 ^ (8 * k) := by omega
    have hmod : (2 ^ (8 * k) * 254 + (w % 2 ^ (8 * k) + 2 ^ (8 * k) - ones k)) %
        (2 ^ (8 * k) * 256) = 2 ^ (8 * k) * 254 +
          (w % 2 ^ (8 * k) + 2 ^ (8 * k) - ones k) := by
      apply Nat.mod_eq_of_lt
      omega
    rw [hmod, show 8 * k + 7 = 7 + 8 * k from by omega, ← Nat.testBit_div_two_pow]
    have hdiv := Nat.mul_add_div (Nat.two_pow_pos (8 * k)) 254
      (w % 2 ^ (8 * k) + 2 ^ (8 * k) - ones k)
    rw [hdiv, Nat.div_eq_of_lt hrem, Nat.add_zero]
    decide

private def swarZeroByte (w : UInt64) : UInt64 :=
  (w - 0x0101010101010101) &&& ~~~w &&& 0x8080808080808080

private def swarHit (w : UInt64) : UInt64 :=
  swarZeroByte (w ^^^ 0x2222222222222222) |||
    swarZeroByte (w ^^^ 0x5C5C5C5C5C5C5C5C)

private theorem onesMask_toNat :
    (0x0101010101010101 : UInt64).toNat = ones 8 := by
  rw [ones8_eq]
  decide

private theorem highMask_testBit (k : Nat) (hk : k < 8) :
    (0x8080808080808080 : UInt64).toNat.testBit (8 * k + 7) = true := by
  match k, hk with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide

private theorem byte_zero_bit (w k : Nat) (_hk : k < 8)
    (hz : (w / 2 ^ (8 * k)) % 256 = 0) :
    w.testBit (8 * k + 7) = false := by
  have hz' : ((w / 2 ^ (8 * k)) % 256).testBit 7 = false := by
    rw [hz]
    decide
  have hz'' : (w / 2 ^ (8 * k)).testBit 7 = false := by
    rw [show 256 = 2 ^ 8 by decide, Nat.testBit_mod_two_pow] at hz'
    simpa using hz'
  rw [Nat.testBit_div_two_pow] at hz''
  simpa only [Nat.add_comm] using hz''

private theorem swarZeroByte_testBit (w : UInt64) (k : Nat) (hk : k < 8)
    (hz : (w.toNat / 2 ^ (8 * k)) % 256 = 0) :
    (swarZeroByte w).toNat.testBit (8 * k + 7) = true := by
  have hidx : 8 * k + 7 < 64 := by omega
  have hsub : ((2 ^ 64 - ones 8 + w.toNat) % 2 ^ 64).testBit (8 * k + 7) = true := by
    simpa only [Nat.add_comm] using sub_low_high w.toNat k hk hz
  have hnot : (UInt64.size - 1 - w.toNat).testBit (8 * k + 7) = true := by
    rw [← UInt64.toNat_not]
    change (~~~w).toBitVec.getLsbD (8 * k + 7) = true
    rw [UInt64.toBitVec_not, BitVec.getLsbD_not, ← BitVec.testBit_toNat]
    simp [hidx, byte_zero_bit w.toNat k hk hz]
  have hnot' : (18446744073709551615 - w.toNat).testBit (8 * k + 7) = true := by
    simpa only [UInt64.size] using hnot
  have hhigh : Nat.testBit 9259542123273814144 (8 * k + 7) = true := by
    change (0x8080808080808080 : UInt64).toNat.testBit (8 * k + 7) = true
    exact highMask_testBit k hk
  simp only [swarZeroByte, UInt64.toNat_and, UInt64.toNat_sub, onesMask_toNat,
    Nat.testBit_and]
  simp [hsub, hnot', hhigh]

private theorem lane_nat (w : UInt64) (k : Nat) (hk : k < 8) :
    ((w >>> ((k * 8).toUInt64)).toUInt8).toNat =
      (w.toNat / 2 ^ (8 * k)) % 256 := by
  match k, hk with
  | 0, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat]
  | 1, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
  | 2, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
  | 3, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
  | 4, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
  | 5, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
  | 6, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
  | 7, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]

private theorem xor_lane (w mask : UInt64) (k : Nat) (_hk : k < 8) :
    (((w ^^^ mask) >>> ((k * 8).toUInt64)).toUInt8) =
      ((w >>> ((k * 8).toUInt64)).toUInt8) ^^^
        ((mask >>> ((k * 8).toUInt64)).toUInt8) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [UInt64.toBitVec_xor, UInt64.toBitVec_shiftRight, BitVec.getLsbD_xor,
    BitVec.getLsbD_ushiftRight, hi]

private theorem quoteMask_lane (k : Nat) (hk : k < 8) :
    ((0x2222222222222222 : UInt64) >>> ((k * 8).toUInt64)).toUInt8 = 34 := by
  match k, hk with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide

private theorem slashMask_lane (k : Nat) (hk : k < 8) :
    ((0x5C5C5C5C5C5C5C5C : UInt64) >>> ((k * 8).toUInt64)).toUInt8 = 92 := by
  match k, hk with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide

private theorem swarHit_testBit (w : UInt64) (k : Nat) (hk : k < 8)
    (hc : ((w >>> ((k * 8).toUInt64)).toUInt8).toNat = 34 ∨
      ((w >>> ((k * 8).toUInt64)).toUInt8).toNat = 92) :
    (swarHit w).toNat.testBit (8 * k + 7) = true := by
  rcases hc with hq | hs
  · have hx : ((w ^^^ 0x2222222222222222) >>> ((k * 8).toUInt64)).toUInt8.toNat = 0 := by
      rw [xor_lane w 0x2222222222222222 k hk, quoteMask_lane k hk, UInt8.toNat_xor]
      change ((w >>> ((k * 8).toUInt64)).toUInt8.toNat ^^^ (34 : UInt8).toNat) = 0
      rw [hq]
      decide
    have hz := (lane_nat (w ^^^ 0x2222222222222222) k hk).symm.trans hx
    have hbit := swarZeroByte_testBit (w ^^^ 0x2222222222222222) k hk hz
    simp only [swarHit, UInt64.toNat_or, Nat.testBit_or]
    simp [hbit]
  · have hx : ((w ^^^ 0x5C5C5C5C5C5C5C5C) >>> ((k * 8).toUInt64)).toUInt8.toNat = 0 := by
      rw [xor_lane w 0x5C5C5C5C5C5C5C5C k hk, slashMask_lane k hk, UInt8.toNat_xor]
      change ((w >>> ((k * 8).toUInt64)).toUInt8.toNat ^^^ (92 : UInt8).toNat) = 0
      rw [hs]
      decide
    have hz := (lane_nat (w ^^^ 0x5C5C5C5C5C5C5C5C) k hk).symm.trans hx
    have hbit := swarZeroByte_testBit (w ^^^ 0x5C5C5C5C5C5C5C5C) k hk hz
    simp only [swarHit, UInt64.toNat_or, Nat.testBit_or]
    simp [hbit]

private theorem swarHit_ne_zero (w : UInt64) (k : Nat) (hk : k < 8)
    (hc : ((w >>> ((k * 8).toUInt64)).toUInt8).toNat = 34 ∨
      ((w >>> ((k * 8).toUInt64)).toUInt8).toNat = 92) :
    swarHit w ≠ 0 := by
  intro hzero
  have hbit := swarHit_testBit w k hk hc
  rw [hzero] at hbit
  simp at hbit

private def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ||| b1.toUInt64 <<< 8 ||| b2.toUInt64 <<< 16 ||| b3.toUInt64 <<< 24 |||
    b4.toUInt64 <<< 32 ||| b5.toUInt64 <<< 40 ||| b6.toUInt64 <<< 48 ||| b7.toUInt64 <<< 56

private theorem pack8_lane0 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (0 : UInt64)).toUInt8) = b0 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem pack8_lane1 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (8 : UInt64)).toUInt8) = b1 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem pack8_lane2 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (16 : UInt64)).toUInt8) = b2 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem pack8_lane3 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (24 : UInt64)).toUInt8) = b3 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem pack8_lane4 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (32 : UInt64)).toUInt8) = b4 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem pack8_lane5 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (40 : UInt64)).toUInt8) = b5 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem pack8_lane6 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (48 : UInt64)).toUInt8) = b6 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem pack8_lane7 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (56 : UInt64)).toUInt8) = b7 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem readWord64LEOpt_lane (ba : ByteArray) (off k : Nat) (hk : k < 8) :
    ((LeanSys.Hash.readWord64LEOpt ba off >>> ((k * 8).toUInt64)).toUInt8) =
      LeanSys.Hash.byteAt ba (off + k) := by
  have hp : LeanSys.Hash.readWord64LEOpt ba off =
      pack8 (LeanSys.Hash.byteAt ba off) (LeanSys.Hash.byteAt ba (off + 1))
        (LeanSys.Hash.byteAt ba (off + 2)) (LeanSys.Hash.byteAt ba (off + 3))
        (LeanSys.Hash.byteAt ba (off + 4)) (LeanSys.Hash.byteAt ba (off + 5))
        (LeanSys.Hash.byteAt ba (off + 6)) (LeanSys.Hash.byteAt ba (off + 7)) := rfl
  rw [hp]
  match k, hk with
  | 0, _ => exact pack8_lane0 _ _ _ _ _ _ _ _
  | 1, _ => exact pack8_lane1 _ _ _ _ _ _ _ _
  | 2, _ => exact pack8_lane2 _ _ _ _ _ _ _ _
  | 3, _ => exact pack8_lane3 _ _ _ _ _ _ _ _
  | 4, _ => exact pack8_lane4 _ _ _ _ _ _ _ _
  | 5, _ => exact pack8_lane5 _ _ _ _ _ _ _ _
  | 6, _ => exact pack8_lane6 _ _ _ _ _ _ _ _
  | 7, _ => exact pack8_lane7 _ _ _ _ _ _ _ _

private theorem getByteD_special (s : LeanSys.Posix.ByteSlice) (idx : Nat) (c : UInt8)
    (hc : s.getByteD idx = c) (hne : c ≠ 0) :
    LeanSys.Hash.byteAt s.ba (s.off + idx) = c := by
  by_cases h : idx < s.len ∧ s.off + idx < s.ba.size
  · have hcond : (idx < s.len && s.off + idx < s.ba.size) = true := by
      simp [h.1, h.2]
    have hc' : s.ba.get! (s.off + idx) = c := by
      simp only [LeanSys.Posix.ByteSlice.getByteD, hcond, ↓reduceIte] at hc
      exact hc
    have hb : LeanSys.Hash.byteAt s.ba (s.off + idx) = s.ba[s.off + idx] := by
      simp [LeanSys.Hash.byteAt, h.2]
    have hget : s.ba.get! (s.off + idx) = s.ba[s.off + idx] := by
      simp [ByteArray.get!, ByteArray.getElem_eq_getElem_data, h.2]
    exact hb.trans (hget.symm.trans hc')

  · have hcond : (idx < s.len && s.off + idx < s.ba.size) = false := by
      by_cases h1 : idx < s.len
      · have h2 : ¬s.off + idx < s.ba.size := fun h2 => h ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    have hc' : (0 : UInt8) = c := by
      simp only [LeanSys.Posix.ByteSlice.getByteD, hcond] at hc
      exact hc
    exact absurd hc'.symm hne

private theorem swarHit_ne_zero_of_slice_byte (s : LeanSys.Posix.ByteSlice) (p k : Nat)
    (hk : k < 8)
    (hc : s.getByteD (p + k) = 34 ∨ s.getByteD (p + k) = 92) :
    swarHit (LeanSys.Hash.readWord64LEOpt s.ba (s.off + p)) ≠ 0 := by
  have hlane := readWord64LEOpt_lane s.ba (s.off + p) k hk
  have hidx : (s.off + p) + k = s.off + (p + k) := by omega
  rw [hidx] at hlane
  apply swarHit_ne_zero (LeanSys.Hash.readWord64LEOpt s.ba (s.off + p)) k hk
  rcases hc with hq | hs
  · left
    rw [hlane]
    have hb := getByteD_special s (p + k) 34 hq (by decide)
    rw [hb]
    decide
  · right
    rw [hlane]
    have hb := getByteD_special s (p + k) 92 hs (by decide)
    rw [hb]
    decide

/-- `spec:bug-gap`: Lean 4.36 cannot unfold the frozen `while` body in a kernel proof, so this
    recursive form preserves the frozen signature and byte-step semantics. -/
def scanJsonQuoteBytewise (s : LeanSys.Posix.ByteSlice) (start limit : Nat) : Option Nat :=
  if h : start < limit then
    let c := s.getByteD start
    if c == 92 then
      scanJsonQuoteBytewise s (start + 2) limit
    else if c == 34 then
      some start
    else
      scanJsonQuoteBytewise s (start + 1) limit
  else
    none
termination_by limit - start
decreasing_by all_goals omega

/-- `spec:bug-gap`: recursive form of the frozen SWAR loop, preserving its signature and behavior. -/
def scanJsonQuoteWordStrided (s : LeanSys.Posix.ByteSlice) (start limit : Nat) : Option Nat :=
  if h : start < limit then
    if hw : start + 8 ≤ limit then
      let word := LeanSys.Hash.readWord64LEOpt s.ba (s.off + start)
      if swarHit word != 0 then
        let c := s.getByteD start
        if c == 92 then
          scanJsonQuoteWordStrided s (start + 2) limit
        else if c == 34 then
          some start
        else
          scanJsonQuoteWordStrided s (start + 1) limit
      else
        scanJsonQuoteWordStrided s (start + 8) limit
    else
      let c := s.getByteD start
      if c == 92 then
        scanJsonQuoteWordStrided s (start + 2) limit
      else if c == 34 then
        some start
      else
        scanJsonQuoteWordStrided s (start + 1) limit
  else
    none
termination_by limit - start
decreasing_by all_goals omega

private theorem scanJsonQuoteBytewise_step (s : LeanSys.Posix.ByteSlice) (p limit : Nat)
    (h : p < limit) (h92 : s.getByteD p ≠ 92) (h34 : s.getByteD p ≠ 34) :
    scanJsonQuoteBytewise s p limit = scanJsonQuoteBytewise s (p + 1) limit := by
  have hc92 : (s.getByteD p == 92) = false := beq_eq_false_iff_ne.mpr h92
  have hc34 : (s.getByteD p == 34) = false := beq_eq_false_iff_ne.mpr h34
  have hstep := scanJsonQuoteBytewise.eq_1 s p limit
  rw [hstep]
  simp only [h, ↓reduceDIte, hc92, hc34, Bool.false_eq_true, ↓reduceIte]

private theorem hit_false_no_special (s : LeanSys.Posix.ByteSlice) (p : Nat)
    (hh : (swarHit (LeanSys.Hash.readWord64LEOpt s.ba (s.off + p)) != 0) = false) :
    ∀ j, j < 8 → s.getByteD (p + j) ≠ 92 ∧ s.getByteD (p + j) ≠ 34 := by
  intro j hj
  constructor
  · intro hc
    have hne := swarHit_ne_zero_of_slice_byte s p j hj (Or.inr hc)
    have htrue : (swarHit (LeanSys.Hash.readWord64LEOpt s.ba (s.off + p)) != 0) = true := by
      simp [hne]
    rw [hh] at htrue
    contradiction
  · intro hc
    have hne := swarHit_ne_zero_of_slice_byte s p j hj (Or.inl hc)
    have htrue : (swarHit (LeanSys.Hash.readWord64LEOpt s.ba (s.off + p)) != 0) = true := by
      simp [hne]
    rw [hh] at htrue
    contradiction

private theorem scanJsonQuoteBytewise_skip8 (s : LeanSys.Posix.ByteSlice) (p limit : Nat)
    (h : p + 8 ≤ limit)
    (hn : ∀ j, j < 8 → s.getByteD (p + j) ≠ 92 ∧ s.getByteD (p + j) ≠ 34) :
    scanJsonQuoteBytewise s p limit = scanJsonQuoteBytewise s (p + 8) limit := by
  have e0 := scanJsonQuoteBytewise_step s p limit (by omega) (hn 0 (by omega)).1
    (hn 0 (by omega)).2
  have e1 := scanJsonQuoteBytewise_step s (p + 1) limit (by omega) (hn 1 (by omega)).1
    (hn 1 (by omega)).2
  have e2 := scanJsonQuoteBytewise_step s (p + 2) limit (by omega) (hn 2 (by omega)).1
    (hn 2 (by omega)).2
  have e3 := scanJsonQuoteBytewise_step s (p + 3) limit (by omega) (hn 3 (by omega)).1
    (hn 3 (by omega)).2
  have e4 := scanJsonQuoteBytewise_step s (p + 4) limit (by omega) (hn 4 (by omega)).1
    (hn 4 (by omega)).2
  have e5 := scanJsonQuoteBytewise_step s (p + 5) limit (by omega) (hn 5 (by omega)).1
    (hn 5 (by omega)).2
  have e6 := scanJsonQuoteBytewise_step s (p + 6) limit (by omega) (hn 6 (by omega)).1
    (hn 6 (by omega)).2
  have e7 := scanJsonQuoteBytewise_step s (p + 7) limit (by omega) (hn 7 (by omega)).1
    (hn 7 (by omega)).2
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

private theorem scanJsonQuote_eq (s : LeanSys.Posix.ByteSlice) (start limit : Nat) :
    scanJsonQuoteBytewise s start limit = scanJsonQuoteWordStrided s start limit := by
  by_cases h : start < limit
  · by_cases hw : start + 8 ≤ limit
    · by_cases hh : (swarHit (LeanSys.Hash.readWord64LEOpt s.ba (s.off + start)) != 0) = true
      · have hbyte := scanJsonQuoteBytewise.eq_1 s start limit
        have hword := scanJsonQuoteWordStrided.eq_1 s start limit
        rw [hbyte, hword]
        simp only [h, hw, hh, ↓reduceDIte, ↓reduceIte]

        by_cases h92 : (s.getByteD start == 92) = true
        · simp only [h92, ↓reduceIte]
          exact scanJsonQuote_eq s (start + 2) limit
        · simp only [h92, Bool.false_eq_true, ↓reduceIte]
          by_cases h34 : (s.getByteD start == 34) = true
          · simp only [h34, ↓reduceIte]
          · simp only [h34, Bool.false_eq_true, ↓reduceIte]
            exact scanJsonQuote_eq s (start + 1) limit
      · have hhfalse : (swarHit (LeanSys.Hash.readWord64LEOpt s.ba (s.off + start)) != 0) =
            false := by
          cases hhit : (swarHit (LeanSys.Hash.readWord64LEOpt s.ba (s.off + start)) != 0) <;>
            simp_all
        have hn := hit_false_no_special s start hhfalse
        have hskip := scanJsonQuoteBytewise_skip8 s start limit hw hn
        have hword := scanJsonQuoteWordStrided.eq_1 s start limit
        rw [hword]
        simp only [h, hw, hhfalse, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        rw [hskip]
        exact scanJsonQuote_eq s (start + 8) limit
    · have hbyte := scanJsonQuoteBytewise.eq_1 s start limit
      have hword := scanJsonQuoteWordStrided.eq_1 s start limit
      rw [hbyte, hword]
      simp only [h, hw, ↓reduceDIte]

      by_cases h92 : (s.getByteD start == 92) = true
      · simp only [h92, ↓reduceIte]
        exact scanJsonQuote_eq s (start + 2) limit
      · simp only [h92, Bool.false_eq_true, ↓reduceIte]
        by_cases h34 : (s.getByteD start == 34) = true
        · simp only [h34, ↓reduceIte]
        · simp only [h34, Bool.false_eq_true, ↓reduceIte]
          exact scanJsonQuote_eq s (start + 1) limit
  · have hbyte := scanJsonQuoteBytewise.eq_1 s start limit
    have hword := scanJsonQuoteWordStrided.eq_1 s start limit
    rw [hbyte, hword]
    simp only [h, ↓reduceDIte]

termination_by limit - start
decreasing_by all_goals omega

@[csimp] theorem scanJsonQuote_csimp :
    @scanJsonQuoteBytewise = @scanJsonQuoteWordStrided := by
  funext s start limit
  exact scanJsonQuote_eq s start limit

theorem scanJsonQuote_slice_boundary (ba : ByteArray) (off start limit : Nat)
    (h : off + limit ≤ ba.size) :
    scanJsonQuoteBytewise { ba := ba, off := off, len := limit } start limit
      = scanJsonQuoteWordStrided { ba := ba, off := off, len := limit } start limit := by
  have _ := h
  exact scanJsonQuote_eq { ba := ba, off := off, len := limit } start limit

end LeanSys.Codec
