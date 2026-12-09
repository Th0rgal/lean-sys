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
