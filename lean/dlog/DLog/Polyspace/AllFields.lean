import DLog.Polyspace.PolynomialSpace
import DLog.Polyspace.FieldInput
import DLog.Polyspace.PrimeSupply

/-!
# From polynomial-basis inputs to the continuous digit-prefix algorithm

The input supplies the field and two nonzero elements. The selected
shift, suitable roots, local lattice reductions and all positive and
negative Fourier requests are internal to the construction. The
quantity bounded below is a weighted count of the prescribed loops.
Bit costs for elementary operations and peak memory are separate.
-/

namespace DLog.AllFields

open Filter ContinuousCost
open PrefixBlocks (FieldInput Task)
open ContinuousSolver (Refines estimate refines_close estimate_refines)
open Cost (naturalScale)
open scoped Classical

noncomputable section

variable {p m : ℕ} [Fact p.Prime]

/-- A local rule takes a rational bilinear task of the specified dimension. -/
abbrev Rule (p m : ℕ) := Task (FieldInput.digits p m) → ℚ × ℚ

def run (R : FieldInput p m) (f : Rule p m) := R.input.algorithm f

/-- All blocks, prime evaluations and bisection queries refer to this input. -/
def operations (R : FieldInput p m) (A a : ℕ) (f : Rule p m) : ℕ :=
  planWork R.input.prepared a
    (fun r T => taskBudget (n := lengthBits p m) A rfl r T) f

theorem correct (R : FieldInput p m) {f : Rule p m} (hf : Refines f) :
    R.Correct (run R f) :=
  R.solution (refines_close hf)

theorem exact_prefix (R : FieldInput p m) {f : Rule p m} (hf : Refines f)
    {u : ℕ} (hu : u < p^m) :
    R.input.prefixQuery f u =
       ((Finset.range u).filter fun i => R.g^i = R.h).card :=
  R.prefix_correct (refines_close hf) hu

theorem limit_bound (R : FieldInput p m) (hn : 32 ≤ lengthBits p m) :
    R.input.limit ≤ limit (lengthBits p m) :=
  R.input.continuous_limit_le hn (Nat.le_pow_clog (by decide : 1 < 2) (p^m)) rfl rfl R.growth

theorem prepared_limit (R : FieldInput p m) (hn : 32 ≤ lengthBits p m) :
    ∀ r ∈ R.input.prepared.primes, r ≤ limit (lengthBits p m) := by
  intro r hr
  exact ((R.input.prepared_bounds.2.1 r hr).2.2.2).trans (limit_bound R hn)

/-- Uniform over all polynomial-basis inputs, all valid positive
transforms and their search traces. There is no supplied block plan. -/
theorem refinement (A a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ (p m : ℕ) [Fact p.Prime], p^m = Q →
      ∀ (R : FieldInput p m) (f : Rule p m), Refines f →
        R.Correct (run R f) ∧
          (operations R A a f : ℝ) ≤
            Real.exp ((2 * Real.sqrt 6 + ε) * naturalScale Q) := by
  filter_upwards [Cost.bit_length_tendsto.eventually_ge_atTop 32,
    ContinuousCost.main A a hε] with Q hn hQ
  intro p m hp he R f hf
  subst Q
  have fit : (R.input.shift R.input.selected).Fits := R.fits
  refine ⟨correct R hf, ?_⟩
  have h := planWork_le R.input.prepared fit rfl (prepared_limit R hn) A a
    (fun r T => taskBudget (n := lengthBits p m) A rfl r T) (fun _ _ _ _ => le_rfl) f
  exact (Nat.cast_le.mpr h).trans (hQ _ _)

/-- The continuous specification rounds the exact grid integral. It is
noncomputable and serves as a reference for a finite numerical rule. -/
def specification (R : FieldInput p m) : Option ℕ := run R estimate

theorem specification_correct (R : FieldInput p m) :
    match specification R with
    | none => ∀ j : ℕ, R.g ^ j ≠ R.h
    | some i => i < p ^ m - 1 ∧ IsLeast {j : ℕ | R.g ^ j = R.h} i := by
  have h : R.Correct (specification R) := correct R estimate_refines
  cases he : specification R <;> rw [he] at h <;> exact h

theorem specification_main (A a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ (p m : ℕ) [Fact p.Prime], p^m = Q →
      ∀ R : FieldInput p m,
        R.Correct (specification R) ∧
          (operations R A a estimate : ℝ) ≤
            Real.exp ((2 * Real.sqrt 6 + ε) * naturalScale Q) := by
  filter_upwards [refinement A a hε] with Q hQ
  exact fun p m _ he R => hQ p m he R estimate estimate_refines

end
end DLog.AllFields
