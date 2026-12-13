import DLog.Elementary
import DLog.BoxPrecision

/-!
# Rational inputs to the lattice-factor estimates and accumulators
-/

namespace DLog.Exponentials

open Finset DLog.Precision DLog.RationalInput DLog.Constants

variable {D : ℕ}

/-- Replace the three approximate factors in a lattice calculation by the
values of the rational algorithms. All exact data are left unchanged. -/
noncomputable def withApproximations (Z : LatticeData D) (q : ℚ)
    (W Θ : Z.Point → ℚ) (ℓ : ℕ) : LatticeData D :=
  { Z with
    recipApprox := (invSqrtApprox q (128 * ℓ) : ℂ)
    gaussApprox := fun p => (gaussian (W p) (128 * ℓ) : ℂ)
    phaseApprox := fun p => value (unitRoot (Θ p) (128 * ℓ)) }

theorem withApproximations_value (Z : LatticeData D) (q : ℚ)
    (W Θ : Z.Point → ℚ) (ℓ : ℕ) :
    (withApproximations Z q W Θ ℓ).value = Z.value := rfl

/-- Rational descriptions of the exact reciprocal covolume, retained
energies and phases give all three accuracy estimates at once. -/
theorem withApproximations_accuracy {ℓ : ℕ} {R : ℝ} (Z : LatticeData D)
    {q : ℚ} {W Θ : Z.Point → ℚ}
    (hq : 0 < q) (hu : Z.recip = (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ))
    (hw : ∀ p ∈ Z.points R, 0 ≤ W p)
    (hg : ∀ p ∈ Z.points R, Z.gauss p = (Real.exp (-Real.pi * (W p : ℝ)) : ℂ))
    (hp : ∀ p, Z.phase p = Complex.exp (2 * Real.pi * Complex.I * (Θ p : ℂ)))
    (hdet : ‖Z.det‖ ≤ 2 ^ (2 * ℓ)) (hrec : ‖Z.recip‖ ≤ 2 ^ (4 * ℓ)) :
    (withApproximations Z q W Θ ℓ).Accuracy ℓ R where
  phase_le p := by
    change ‖Z.phase p‖ ≤ 1
    rw [hp p, phase_norm]
  det_le := hdet
  recip_le := hrec
  recip_error := by
    change ‖Z.recip - (invSqrtApprox q (128 * ℓ) : ℂ)‖ ≤ _
    rw [hu]
    exact invSqrt_complex_error hq _
  gauss_error p h := by
    change ‖Z.gauss p - (gaussian (W p) (128 * ℓ) : ℂ)‖ ≤ _
    rw [hg p h]
    exact gaussian_complex_error (hw p h) _
  phase_error p _ := by
    change ‖Z.phase p - value (unitRoot (Θ p) (128 * ℓ))‖ ≤ _
    rw [hp p, norm_sub_rev]
    exact unitRoot_error _ _

/-! ## Executable arithmetic for a retained lattice sum -/

/-- Exact rational inputs to one scalar summand. The coefficient includes
the external weight and determinant. The reciprocal covolume is the inverse
square root of the Gram determinant. -/
structure Scalar where
  coefficient : ℚ × ℚ
  gram : ℚ
  energy : ℚ
  angle : ℚ

namespace Scalar

def factors (a : Scalar) (t : ℕ) : ℚ × ℚ :=
  mul (mul (mul a.coefficient (invSqrtApprox a.gram t, 0))
    (gaussian a.energy t, 0)) (unitRoot a.angle t)

theorem value_factors (a : Scalar) (t : ℕ) :
    value (a.factors t) = value a.coefficient * (invSqrtApprox a.gram t : ℂ) *
      (gaussian a.energy t : ℂ) * value (unitRoot a.angle t) := by
  have hr (q : ℚ) : value (q, 0) = (q : ℂ) := by
    apply Complex.ext <;> simp [value]
  rw [factors, value_mul, value_mul, value_mul, hr, hr]

/-- Integer numerators at denominator `2 ^ (110 * ℓ)`. -/
def evaluate (a : Scalar) (ℓ : ℕ) : ℤ × ℤ :=
  let z := a.factors (128 * ℓ)
  (⌊z.1 * 2 ^ (110 * ℓ)⌋, ⌊z.2 * 2 ^ (110 * ℓ)⌋)

theorem evaluate_eq (a : Scalar) (ℓ : ℕ) :
    a.evaluate ℓ =
      (numerator (110 * ℓ) (value (a.factors (128 * ℓ))).re,
       numerator (110 * ℓ) (value (a.factors (128 * ℓ))).im) := by
  have hf (q : ℚ) (n : ℕ) : ⌊q * 2 ^ n⌋ = numerator n (q : ℝ) := by
    unfold numerator
    rw [← Rat.floor_cast (α := ℝ) (q * 2 ^ n)]
    push_cast
    rfl
  exact Prod.ext (hf _ _) (hf _ _)

noncomputable def exactValue (a : Scalar) : ℂ :=
  value a.coefficient * (((Real.sqrt (a.gram : ℝ))⁻¹ : ℝ) : ℂ) *
    (Real.exp (-Real.pi * (a.energy : ℝ)) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (a.angle : ℂ))

structure Valid (a : Scalar) (ℓ : ℕ) : Prop where
  gram_pos : 0 < a.gram
  energy_nonneg : 0 ≤ a.energy
  coefficient_le : ‖value a.coefficient‖ ≤ 2 ^ (5 * ℓ)
  recip_le : (Real.sqrt (a.gram : ℝ))⁻¹ ≤ 2 ^ (4 * ℓ)

theorem error {a : Scalar} {ℓ : ℕ} (hℓ : 0 < ℓ) (ha : a.Valid ℓ) :
    ‖a.exactValue - Precision.rounded (110 * ℓ) (value (a.factors (128 * ℓ)))‖ ≤
      eps (101 * ℓ) := by
  rw [exactValue, value_factors]
  apply scalar_error_le hℓ ha.coefficient_le _ _ (phase_norm _).le
    (invSqrt_complex_error ha.gram_pos _) (gaussian_complex_error ha.energy_nonneg _)
  · rw [norm_sub_rev]
    exact unitRoot_error _ _
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact ha.recip_le
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
      (Rat.cast_nonneg.mpr ha.energy_nonneg)

end Scalar

/-- Each component is accumulated as an integer at a common precision. -/
def evaluateSum {ι : Type*} (s : Finset ι) (a : ι → Scalar) (ℓ : ℕ) : ℚ × ℚ :=
  let v := ∑ i ∈ s, (a i).evaluate ℓ
  ((v.1 : ℚ) / 2 ^ (110 * ℓ), (v.2 : ℚ) / 2 ^ (110 * ℓ))

theorem value_evaluateSum {ι : Type*} (s : Finset ι) (a : ι → Scalar) (ℓ : ℕ) :
    value (evaluateSum s a ℓ) =
      ∑ i ∈ s, Precision.rounded (110 * ℓ) (value ((a i).factors (128 * ℓ))) := by
  rw [rounded_sum]
  unfold evaluateSum
  simp only [Scalar.evaluate_eq, Prod.fst_sum, Prod.snd_sum]
  apply Complex.ext <;> simp only [value, decode, Complex.add_re, Complex.add_im,
    Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_add, add_zero, neg_zero, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
    Rat.cast_ofNat]

theorem evaluateSum_error {ι : Type*} (s : Finset ι) (a : ι → Scalar) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (hc : s.card ≤ 2 ^ (7 * ℓ)) (ha : ∀ i ∈ s, (a i).Valid ℓ) :
    ‖(∑ i ∈ s, (a i).exactValue) - value (evaluateSum s a ℓ)‖ < eps (93 * ℓ) := by
  rw [value_evaluateSum]
  exact scalar_sum_lt hℓ s _ _ hc (fun i hi => Scalar.error hℓ (ha i hi))

end DLog.Exponentials
