import DLog.Polyspace.StreamTransform
import DLog.Polyspace.BlockStream

/-!
# Discrete logarithms in finite fields in polynomial space

The input is a monic irreducible polynomial together with two nonzero
elements of its quotient over a prime field. There is no auxiliary
plan, numerical oracle or order parameter. The algorithm uses the
streamed rational transform and regenerates prime blocks.

The extension-field wrapper uses Mathlib's quotient and polynomial
operations as mathematical definitions. For an executable prime-field
solver see DLog.StreamTransform.solve. The cost here is a weighted
count. The peak bit-space and multitape bit-time arguments are in the
paper.
-/

namespace DLog.DiscreteLog

open PrefixBlocks
open StreamTransform (transform)
open Filter Polynomial
open scoped Classical

noncomputable section

variable {p m : ℕ} [Fact p.Prime]

/-- The count for the original field instance. -/
def count (R : FieldInput p m) (u : ℕ) :=
  BlockStream.query R.input transform u

theorem count_correct (R : FieldInput p m) {u : ℕ} (hu : u < p^m) :
    count R u = ((Finset.range u).filter fun i => R.g^i = R.h).card :=
  (BlockStream.query_correct R.input R.fits
    (fun _ hT => StreamTransform.close hT) hu).trans (R.count u)

/-- The least-solution search over the streamed count. -/
def solve (R : FieldInput p m) : Option ℕ :=
  BlockStream.algorithm R.input transform

theorem solve_eq (R : FieldInput p m) :
    solve R = AllFields.run R transform :=
  BlockStream.algorithm_eq R.input transform

theorem correct (R : FieldInput p m) : R.Correct (solve R) := by
  rw [solve_eq]
  exact AllFields.correct R StreamTransform.refines

theorem solve_correct (R : FieldInput p m) :
    match solve R with
    | none => ∀ j : ℕ, R.g ^ j ≠ R.h
    | some i => i < p ^ m - 1 ∧ IsLeast {j : ℕ | R.g ^ j = R.h} i := by
  have h := correct R
  cases he : solve R <;> rw [he] at h <;> exact h

/-- An equivalent statement involving ordinary polynomial divisibility. -/
theorem coefficients (f : (ZMod p)[X]) (hf : f.Monic) (hi : Irreducible f)
    (g h : (ZMod p)[X]) (hg : g ≠ 0) (hh : h ≠ 0)
    (dg : g.natDegree < f.natDegree) (dh : h.natDegree < f.natDegree) :
    match solve (FieldInput.ofCoefficients f hf hi g h hg hh dg dh) with
    | none => ∀ j : ℕ, ¬ f ∣ g^j - h
    | some i => i < p^f.natDegree-1 ∧ IsLeast {j : ℕ | f ∣ g^j - h} i := by
  rw [solve, BlockStream.algorithm_eq]
  exact FieldInput.coefficients_main f hf hi g h hg hh dg dh
    (S := transform) (fun _ hT => StreamTransform.close hT)

/-- The charge uses the same bisection path and the same phase
requests as the streamed algorithm. -/
def operations (R : FieldInput p m) (A a : ℕ) : ℕ :=
  AllFields.operations R A a transform

theorem trace_eq (R : FieldInput p m) :
    (Budget.solveLog (p^m) (count R)).1 =
      (Budget.solveLog (p^m) (R.input.prefixQuery transform)).1 := by
  have h : count R = R.input.prefixQuery transform :=
    funext (BlockStream.query_eq R.input transform)
  rw [h]

/-- The logarithm of each retained block product is polynomial in the
input length even though the product over all blocks can be enormous. -/
theorem block_bits (R : FieldInput p m) (hn : 32 ≤ FieldInput.bits p m) :
    ∀ i, Nat.clog 2 (R.input.prepared.block i).modulus ≤
      1000 * (FieldInput.bits p m + 1)^4 :=
  (R.prepared_caps hn).2.2.2

/-- The solution, block-size guarantee and weighted L[1/2,2√6] estimate
hold uniformly over all polynomial-basis fields and nonzero pairs.
There are no externally supplied accuracy or reduction hypotheses. -/
theorem main (A a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ (p m : ℕ) [Fact p.Prime], p^m = Q →
      ∀ R : FieldInput p m,
        (match solve R with
        | none => ∀ j : ℕ, R.g ^ j ≠ R.h
        | some i => i < p ^ m - 1 ∧ IsLeast {j : ℕ | R.g ^ j = R.h} i) ∧
        (∀ i, Nat.clog 2 (R.input.prepared.block i).modulus ≤
               1000 * (Nat.clog 2 Q + 1)^4) ∧
        (operations R A a : ℝ) ≤
          Real.exp ((2 * Real.sqrt 6 + ε) * Real.sqrt (Real.log Q * Real.log (Real.log Q))) := by
  filter_upwards [Cost.bit_length_tendsto.eventually_ge_atTop 32,
    AllFields.refinement A a hε] with Q hn hQ
  intro p m hp he R
  subst Q
  exact ⟨solve_correct R, block_bits R hn,
    (hQ p m rfl R transform StreamTransform.refines).2⟩

end
end DLog.DiscreteLog
