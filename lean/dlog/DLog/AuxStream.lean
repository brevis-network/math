import DLog.RationalInput
import DLog.Elementary

/-!
# Scanning the auxiliary group and weights in bounded space

The generator and logarithms are found in increasing order. The only
materialized table is the small matrix and vector of logarithms of the
digit bases. The integer weights and roots of unity are generated as
needed by the two sums over frequencies.
-/

namespace DLog.AuxStream

open Finset DLog.FiniteField DLog.Auxiliary

variable {p d r : ℕ}

/-- The first successful trial, scanning without allocating a list. -/
def findFirst (f : ℕ → Bool) (k : ℕ) : Option ℕ :=
  k.fold (fun i _ y => match y with
    | none => if f i then some i else none
    | some a => some a) none

theorem findFirst_spec (f : ℕ → Bool) (k : ℕ) :
    match findFirst f k with
    | none => ∀ j < k, f j = false
    | some i => i < k ∧ f i = true ∧ ∀ j < i, f j = false := by
  induction k with
  | zero =>
    change ∀ j < 0, _
    exact fun j hj => (Nat.not_lt_zero j hj).elim
  | succ k ih =>
    have he : findFirst f (k+1) = match findFirst f k with
        | none => if f k then some k else none
        | some a => some a := by
      rw [findFirst, Nat.fold_succ]
      rfl
    rw [he]
    cases hf : findFirst f k with
    | none =>
      rw [hf] at ih
      by_cases h : f k = true
      · simp only [h, if_true]
        exact ⟨Nat.lt_succ_self _, trivial, ih⟩
      · simp only [if_neg h]
        intro j hj
        rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with h' | h'
        · exact h'.symm ▸ Bool.eq_false_iff.mpr h
        · exact ih j h'
    | some i =>
      rw [hf] at ih
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩

theorem none_iff {f : ℕ → Bool} {k : ℕ} :
    findFirst f k = none ↔ ((range k).filter fun i => f i = true) = ∅ := by
  have h := findFirst_spec f k
  cases e : findFirst f k with
  | none =>
    rw [e] at h
    simp only [true_iff, eq_empty_iff_forall_notMem, mem_filter, mem_range]
    rintro i ⟨hi, ht⟩
    exact Bool.false_ne_true ((h i hi).symm.trans ht)
  | some i =>
    rw [e] at h
    have hp : i ∈ ((range k).filter fun j => f j = true) :=
      mem_filter.mpr ⟨mem_range.mpr h.1, h.2.1⟩
    simp only [reduceCtorEq, false_iff]
    exact nonempty_iff_ne_empty.mp ⟨i, hp⟩

theorem findFirst_eq (f : ℕ → Bool) (k : ℕ) :
    (findFirst f k).getD 0 = firstIndex ((range k).filter fun i => f i = true) := by
  have h := findFirst_spec f k
  cases e : findFirst f k with
  | none =>
    rw [none_iff.mp e]
    simp [firstIndex]
  | some i =>
    rw [e] at h
    let S := (range k).filter fun j => f j = true
    have hi : i ∈ S := mem_filter.mpr ⟨mem_range.mpr h.1, h.2.1⟩
    have hs : S.Nonempty := ⟨i, hi⟩
    change i = firstIndex S
    rw [firstIndex, dif_pos hs]
    refine le_antisymm (le_of_not_gt fun he => ?_) (min'_le _ _ hi)
    have hm := (mem_filter.mp (min'_mem S hs)).2
    exact Bool.false_ne_true ((h.2.2 _ he).symm.trans hm)

def primitiveTest (r i : ℕ) : Bool :=
  decide ((i : ZMod r) ^ (r-1) = 1) &&
  (findFirst (fun j => decide (0 < j ∧ (i : ZMod r) ^ j = 1)) (r-1)).isNone

theorem primitiveTest_iff (r i : ℕ) :
    primitiveTest r i = true ↔
    (i : ZMod r) ^ (r-1) = 1 ∧
      ((range (r-1)).filter fun j => 0 < j ∧ (i : ZMod r) ^ j = 1) = ∅ := by
  simp only [primitiveTest, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, none_iff]

def root (r : ℕ) : ZMod r := ((findFirst (primitiveTest r) r).getD 0 : ℕ)

theorem root_eq (r : ℕ) : root r = generator r := by
  simp only [root, findFirst_eq, primitiveTest_iff, generator, candidates]

def logarithm (w x : ZMod r) : ℕ :=
  (findFirst (fun i => decide (w^i = x)) (r-1)).getD 0

theorem logarithm_eq (w x : ZMod r) : logarithm w x = tableLog w x := by
  simp only [logarithm, findFirst_eq, decide_eq_true_eq, tableLog]

/-- Store just the data for d squared plus d bases. -/
structure Data (r d : ℕ) where
  w : ZMod r
  coeff : Vector (Vector ℕ d) d
  linear : Vector ℕ d

@[noinline] def prepare (g h : (ZMod p)ˣ) (d r : ℕ) : Data r d :=
  let B := radix p d
  let w := root r
  { w := w
    coeff := Vector.ofFn fun i => Vector.ofFn fun j =>
      logarithm w (liftedBase g B (i.val+j.val))
    linear := Vector.ofFn fun j => logarithm w (liftedBase h⁻¹ B j.val) }

def Data.matrix (x : Data r d) (t : ℕ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun i j => reduced (r-1) t ((x.coeff.get i).get j)

def Data.vector (x : Data r d) (t : ℕ) : Fin d → ℚ :=
  fun j => reduced (r-1) t (x.linear.get j)

theorem matrix_eq (g h : (ZMod p)ˣ) (d r t : ℕ) :
    (prepare g h d r).matrix t = reducedA g d (radix p d) (generator r) t := by
  ext i j
  simp [Data.matrix, prepare, logarithm_eq, root_eq, reducedA, A]

theorem vector_eq (g h : (ZMod p)ˣ) (d r t : ℕ) :
    (prepare g h d r).vector t = reducedC h d (radix p d) (generator r) t := by
  funext j
  simp [Data.vector, prepare, logarithm_eq, root_eq, reducedC, c]

def sum {α : Type*} [AddCommMonoid α] (q : ℕ) (f : ℕ → α) : α :=
  q.fold (fun i _ a => a + f i) 0

theorem sum_eq {α : Type*} [AddCommMonoid α] (q : ℕ) (f : ℕ → α) :
    sum q f = ∑ i ∈ range q, f i := by
  induction q with
  | zero => simp [sum]
  | succ q ih =>
    rw [sum_range_succ, ← ih, sum, Nat.fold_succ]
    rfl

/-- Both coordinates of the negative frequency are accumulated in the
same pass over s. -/
def negative (p r t : ℕ) (w : ZMod r) : ℚ × ℚ :=
  sum (r-1) fun s =>
    let z := Exponentials.negativeRoot p r t s
    let a : ℚ := weight w s
    (a * z.1, a * z.2)

theorem negative_eq (g h : (ZMod p)ˣ) (d r t : ℕ) :
    negative p r t (prepare g h d r).w =
      RationalInput.transform (Exponentials.negativeRoot p) r t := by
  rw [negative, sum_eq]
  apply Prod.ext <;> simp only [prepare, root_eq, RationalInput.transform, Prod.fst_sum, Prod.snd_sum]

end DLog.AuxStream
