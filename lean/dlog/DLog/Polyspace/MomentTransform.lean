import DLog.Polyspace.MomentSplit
import DLog.Polyspace.Resources

/-!
# A streamed transform with adaptive degree and deferred π

Use the geometric leaf bounds to choose a degree at each lattice point.
Recover the entire vector for the unscaled quadratic, then evaluate at a
dyadic approximation to π. The weighted model charges the same conservative
face budget as in the original solver. It does not measure machine time.
-/

namespace DLog.MomentTransform

open Finset PrefixBlocks
open IntegralError (Leaf dyadicPi coefficient rationalCode rationals roundPair)
open FiniteTransform (prec sideLengths startAt Points)
open MovingPoisson (Family widths)
open ContinuousCost (digits bits taskBudget)

variable {d n r p m : ℕ}

/-- The constant and phase are handled after the finite-ring calculation. -/
def output (ℓ : ℕ) (l : Leaf) : ℤ × ℤ :=
  let z := MomentSplit.evaluate (LeafProgram.adaptive ℓ l) (dyadicPi ℓ)
  let y := Exponentials.mul (coefficient l.square l.phase ℓ) (z.re, z.im)
  rationalCode (128*ℓ) y

theorem output_eq {ℓ : ℕ} {l : Leaf} (hℓ : 0 < ℓ) (hl : l.Valid ℓ) :
    output ℓ l = (LeafProgram.adaptive ℓ l).output ℓ := by
  unfold output
  rw [MomentSplit.moments_eq hℓ (LeafProgram.adaptive_valid hℓ hl)]
  rfl

def termWith (T : Task d) (g : Family T.b (sideLengths T)) (C : RationalFrameSum.Change d d)
    (xs : List ℤ) (j : CellIntegral.Index (d+d)) : ℤ × ℤ :=
  output (prec T) (LeafProgram.leafWith T.A T.c (startAt T) g C xs j)

def total (T : Task d) : ℤ × ℤ :=
  LeafCount.familyScanWith T.A T.c (startAt T) (termWith T)

def transform (T : Task d) : ℚ × ℚ :=
  if ∀ i, 0 < sideLengths T i then
    roundPair (110 * prec T) (rationals (128 * prec T) (total T))
  else (0, 0)

/-- The same charge applies to the actual new callback. -/
theorem instrumented (hn : 2 ≤ n) (A : ℕ) (hd : d = digits n)
    (T : Task d) (hb : T.b = bits n r) :
    LeafWork.taskMeasured A T (termWith T) = (total T, taskBudget A hd r T) :=
  LeafWork.taskMeasured_eq hn A hd r T hb (termWith T)

section Analysis

open scoped Classical

noncomputable def adapted (T : Task d) (hl : ∀ i, 0 < sideLengths T i) (i : Points T hl) :=
  LeafProgram.adaptive (prec T) (FiniteTransform.leaf T hl i)

variable {T : Task d}

theorem positive (hT : T.Valid) : 0 < prec T :=
  (hT.dimension.1.trans hT.dimension.2).trans (Precision.base_le_bits _ _)

theorem valid (hT : T.Valid) (hl : ∀ i, 0 < sideLengths T i) (i : Points T hl) :
    (adapted T hl i).Valid (prec T) :=
  LeafProgram.adaptive_valid (positive hT) (FiniteTransform.all_valid hT hl i)

/-- Adaptive selection does not increase the uniform moment dimension. -/
theorem size (hT : T.Valid) (hl : ∀ i, 0 < sideLengths T i) (i : Points T hl) :
    (adapted T hl i).degree ≤ (FiniteTransform.leaf T hl i).degree :=
  LeafProgram.adaptive_degree _ (positive hT) _

theorem total_eq (hT : T.Valid) (hl : ∀ i, 0 < sideLengths T i) :
    total T = IntegralError.total (prec T) univ (adapted T hl) := by
  rw [total, LeafCount.familyScanWith_eq, LeafCount.familyScan_eq T.A T.c (startAt T)
    hl hT.dimension.1 (hT.dimension.1.trans hT.dimension.2)]
  refine sum_congr rfl fun i _ => ?_
  exact (congrArg (output (prec T))
    (LeafProgram.leaf_eq T.A T.c (startAt T) i.1 hl i.2.1.val i.2.2.val)).trans
      (output_eq (positive hT) (FiniteTransform.all_valid hT hl i))

theorem partial_sums (hT : T.Valid) (hl : ∀ i, 0 < sideLengths T i)
    (s : Finset (Points T hl)) :
    let v := ∑ i ∈ s, output (prec T) (FiniteTransform.leaf T hl i)
    |v.1| ≤ (2 : ℤ)^(146*prec T+1) ∧ |v.2| ≤ (2 : ℤ)^(146*prec T+1) := by
  have he : (∑ i ∈ s, output (prec T) (FiniteTransform.leaf T hl i)) =
      IntegralError.total (prec T) s (adapted T hl) :=
    sum_congr rfl fun i _ => output_eq (positive hT) (FiniteTransform.all_valid hT hl i)
  rw [he]
  exact IntegralError.accumulator_bound (positive hT) univ (adapted T hl)
    (FiniteTransform.count_le hT hl) (fun i _ => valid hT hl i) (subset_univ s)

theorem refines : ContinuousSolver.Refines (transform (d := d)) := by
  intro T hT
  have hl := FiniteTransform.lengths_pos hT
  have hb := hT.dimension.1.trans hT.dimension.2
  have ht := (UniformTail.task_stages T hT).2.2
  rw [FiniteTransform.sum_exact hT hl] at ht
  rw [transform, if_pos hl, total_eq hT hl]
  exact IntegralError.response_refines hb (Precision.base_le_bits _ _) univ
    (adapted T hl) (FiniteTransform.count_le hT hl) (fun i _ => valid hT hl i) ht

theorem close (hT : T.Valid) : T.Close (transform T) :=
  ContinuousSolver.refines_close refines T hT

end Analysis

/-- Prime-field branch, using the rational transform. -/
def prime (g h : (ZMod p)ˣ) : Option ℕ :=
  let d := PolynomialSpace.dim p
  if p = 2 then some 0 else
    PrimeStream.solve g h d (StreamTransform.residueWith (d := d) transform g h)

theorem prime_eq (g h : (ZMod p)ˣ) (hp : p ≠ 2) :
    prime g h = ContinuousSolver.search g h (PolynomialSpace.dim p) transform := by
  simp only [prime, if_neg hp, StreamTransform.residueWith_eq, ContinuousSolver.search]

theorem prime_correct [Fact p.Prime] (g h : (ZMod p)ˣ) :
    match prime g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  by_cases hp : p = 2
  · have he : prime g h = StreamTransform.solve g h := by
      simp only [prime, StreamTransform.solve, if_pos hp]
    rw [he]
    exact StreamTransform.solve_correct g h
  · have hp' : 3 ≤ p := by
      have := (Fact.out : Nat.Prime p).two_le
      omega
    rw [prime_eq g h hp]
    obtain ⟨hd, hu⟩ := Cost.dimension_bounds (LatticeRecovery.big_enough hp') 3
    exact ContinuousSolver.search_correct g h hd hu refines

theorem prime_main (A a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∀ g h : (ZMod p)ˣ,
      (match prime g h with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
      (PolynomialSpace.primeWork g h A a transform : ℝ) ≤
        Real.exp ((2 * Real.sqrt 6 + ε) * Cost.naturalScale p) := by
  filter_upwards [PolynomialSpace.prime_refinement A a hε] with p hp
  intro hprime g h
  let _ : Fact p.Prime := ⟨hprime⟩
  exact ⟨prime_correct g h, (hp hprime g h transform refines).2.2⟩

noncomputable section

open scoped Classical
variable [Fact p.Prime]

def count (R : FieldInput p m) (u : ℕ) := BlockStream.query R.input transform u

theorem count_correct (R : FieldInput p m) {u : ℕ} (hu : u < p^m) :
    count R u = ((range u).filter fun i => R.g^i = R.h).card :=
  (BlockStream.query_correct R.input R.fits (fun _ hT => close hT) hu).trans (R.count u)

def solve (R : FieldInput p m) := BlockStream.algorithm R.input transform

/-- The new transform need not agree with the uniform one before rounding.
The final least exponent or nonmembership answer does agree. -/
theorem solve_eq (R : FieldInput p m) : solve R = DiscreteLog.solve R := by
  have h : R.Correct (solve R) := by
    rw [solve, BlockStream.algorithm_eq]
    exact AllFields.correct R refines
  have h' := DiscreteLog.correct R
  cases he : solve R <;> rw [he] at h <;>
    cases he' : DiscreteLog.solve R <;> rw [he'] at h'
  · exact (h _ h'.2.1).elim
  · exact (h' _ h.2.1).elim
  · exact congrArg some (h.2.unique h'.2)

theorem solve_correct (R : FieldInput p m) :
    match solve R with
    | none => ∀ j : ℕ, R.g ^ j ≠ R.h
    | some i => i < p ^ m - 1 ∧ IsLeast {j : ℕ | R.g ^ j = R.h} i := by
  rw [solve_eq]
  exact DiscreteLog.solve_correct R

/-- The actual adaptive schedule inherits the all-field weighted bound. -/
theorem main (A a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in Filter.atTop, ∀ (p m : ℕ) [Fact p.Prime], p^m = Q →
      ∀ R : FieldInput p m, R.Correct (solve R) ∧
        (∀ i, Nat.clog 2 (R.input.prepared.block i).modulus ≤
          1000 * (Nat.clog 2 Q + 1)^4) ∧
        (AllFields.operations R A a transform : ℝ) ≤
          Real.exp ((2 * Real.sqrt 6 + ε) * Cost.naturalScale Q) := by
  filter_upwards [Cost.bit_length_tendsto.eventually_ge_atTop 32,
    AllFields.refinement A a hε] with Q hn hQ
  intro p m hp he R
  subst Q
  rw [solve_eq]
  exact ⟨DiscreteLog.correct R, DiscreteLog.block_bits R hn, (hQ p m rfl R transform refines).2⟩

end

end DLog.MomentTransform
