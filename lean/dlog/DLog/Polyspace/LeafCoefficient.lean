import DLog.Polyspace.CellIntegral
import DLog.Polyspace.PhaseIncrement

/-!
# Rational coefficients for the integral at a lattice point

The Jacobian, product of endpoint densities, determinant factor and reciprocal
covolume have rational squared product. The signs of the endpoint choices
are incorporated in the angle by adding half turns. A single coefficient
can therefore be supplied to the rational approximation algorithm for the
integral over a unit cube.
-/

namespace DLog.LeafCoefficient

open Finset Real MeasureTheory
open DLog.CellIntegral (jacobian axisVolume param)
open DLog.ContinuousWindow (Choice density orientation gridWidth)
open DLog.MovingPoisson
open DLog.Precision (Frame bits)
open DLog.Triangular (V Z)
open DLog.RationalGeometry (QCols QV castVec castMatrix)
open DLog.RationalFrameSum (ofFrame)

variable {b m n d s : ℕ}

/-- The right endpoint and the negative displacement each reverse the sign. -/
def turn : Choice b s → ℚ
  | none => 0
  | some ((r, _), t) => if r = t then 0 else 1 / 2

/-- A correction has density 1 / √3 at the reference point. -/
def weight : Choice b s → ℚ
  | none => 1
  | some _ => 1 / 3

/-- Explicit arithmetic on a cell's integer dimensions and a rational
lattice traversal record, given the current integer coordinates. -/
def fromInput {L : Fin d → ℕ} (g : Family b L) (I : RationalSum.Input) (xs : List ℤ) : ℚ × ℚ :=
  ((jacobian g : ℚ)^2 * (∏ i, weight (g i)) * I.coefficient.1^2 / I.gram,
    (∑ i, turn (g i)) + I.angle xs)

section Examples

/-- Test both signs, the width-two cell and the coarse dummy coordinate. -/
private def sampleInput : RationalSum.Input :=
  ⟨fun _ => 0, [1], (2, 0), 8, fun _ => 0, fun _ => 1 / 7⟩

private def coarseExample : Family 3 (fun _ : Fin 1 => 1) := fun _ => none
private def fineExample : Family 3 (fun _ : Fin 1 => 1) :=
  fun _ => some ((true, ⟨0, by
    change 0 < PairProducts.levels (ContinuousWindow.precision 3) 1
    decide⟩), false)

#guard fromInput coarseExample sampleInput [0] == (1 / 2, 1 / 7)
#guard fromInput fineExample sampleInput [0] == (8 / 3, 9 / 14)

end Examples

noncomputable section

theorem turn_eq (a : Choice b s) :
    Complex.exp (2 * π * Complex.I * (turn a : ℂ)) = orientation a := by
  have h : Complex.exp (2 * π * Complex.I * (2 : ℂ)⁻¹) = -1 := by
    rw [show 2 * π * Complex.I * (2 : ℂ)⁻¹ = π * Complex.I by ring, Complex.exp_pi_mul_I]
  rcases a with _ | ⟨⟨r, i⟩, t⟩
  · simp [turn, orientation, ContinuousWindow.axis, ContinuousWindow.displacement, PairInterval.sign]
  · cases r <;> cases t <;>
      simp [turn, orientation, ContinuousWindow.axis, ContinuousWindow.displacement,
        PairInterval.sign, ContinuousWindow.direction, h]

theorem weight_eq (a : Choice b s) :
    (weight a : ℝ) = (density a 0)^2 := by
  cases a with
  | none => simp [weight, density]
  | some _ =>
    simp [weight, density, ContinuousWindow.spread,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

section Scale

variable {L : Fin d → ℕ}

theorem turns_eq (g : Family b L) :
    Complex.exp (2 * π * Complex.I * ((∑ i, turn (g i) : ℚ) : ℂ)) =
      ∏ i, orientation (g i) := by
  rw [Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]
  exact prod_congr rfl (fun i _ => turn_eq (g i))

theorem weights_eq (g : Family b L) :
    ((∏ i, weight (g i) : ℚ) : ℝ) = (∏ i, density (g i) 0)^2 := by
  rw [Rat.cast_prod, ← prod_pow]
  exact prod_congr rfl (fun i _ => weight_eq (g i))

theorem density_le_one (a : Choice b s) : density a 0 ≤ 1 := by
  cases a with
  | none => simp [density]
  | some _ =>
    have h : (1 : ℝ) ≤ √3 := by rw [Real.one_le_sqrt]; norm_num
    simpa [density, ContinuousWindow.spread] using (inv_le_one_of_one_le₀ h)

/-- The grid volume bound counts both parameters even when one is a dummy. -/
theorem jacobian_le (hd : d ≤ 2 * b) (g : Family b L) :
    jacobian g ≤ 2^(2 * bits b d) := by
  let M := 128 * (b + 1)
  let k := Nat.clog 2 M
  have hδ : gridWidth b d ^ 2 ≤ M ^ 2 :=
    (Nat.sqrt_le' (bits b d / (2 * d))).trans
      ((Nat.div_le_self _ _).trans (Precision.bits_le_sq hd))
  have he (i : Fin d) : axisVolume (gridWidth b d) (g i) ≤ M ^ 2 := by
    cases g i with
    | none => exact Nat.one_le_pow _ _ (by unfold M; omega)
    | some _ => exact hδ
  calc
    jacobian g ≤ ∏ _i : Fin d, M^2 := prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => he i)
    _ = (M ^ 2) ^ d := by simp
    _ ≤ ((2 ^ k) ^ 2) ^ d :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) M) 2) d
    _ = 2 ^ (2 * (d * k)) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (Nat.le_add_left _ b))

end Scale

section Coefficient

variable {L : Fin (m + n) → ℕ} (A : QCols m n) (g : Family b L)
    (H : Frame.{0} (castMatrix A) (castVec (widths g)))

/-- Squared absolute value of the coefficient. This uses the rational
Gram determinant of the prefix before the orthogonal rotation. -/
def square : ℚ :=
  (jacobian g : ℚ)^2 * (∏ i, weight (g i)) * (RationalProducts.det m n (widths g))^2 /
    RationalGeometry.gram H.k H.l (basisQ A g (ofFrame H))

private theorem gram_eq :
    (RationalGeometry.gram H.k H.l (basisQ A g (ofFrame H)) : ℝ) = H.volume ^ 2 := by
  have hv : 0 < H.volume := H.triangular.front_pos.det_pos
  rw [MovingPoisson.volume_eq A g H] at hv ⊢
  exact (Real.sq_sqrt (Real.sqrt_pos.mp hv).le).symm

theorem square_eq :
    (square A g H : ℝ) =
      ((jacobian g : ℝ) * (∏ i, density (g i) 0) *
        WindowTheta.det m n (castVec (widths g)) / H.volume)^2 := by
  have hd : (RationalProducts.det m n (widths g) : ℝ) =
      WindowTheta.det m n (castVec (widths g)) := RationalProducts.cast_det m n _
  rw [square, Rat.cast_div, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    weights_eq, Rat.cast_pow, hd, gram_eq, div_pow, mul_pow, mul_pow]

private theorem positive (hD : 0 < m + n) (hl : ∀ i, 0 < L i) :
    0 < (jacobian g : ℝ) * (∏ i, density (g i) 0) *
      WindowTheta.det m n (castVec (widths g)) / H.volume :=
  div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (CellIntegral.jacobian_pos hD g))
    (prod_pos fun _ _ => ContinuousWindow.density_pos _ _))
    (WindowTheta.det_pos (widths_pos hl g))) H.triangular.front_pos.det_pos

theorem square_pos (hD : 0 < m + n) (hl : ∀ i, 0 < L i) : 0 < square A g H := by
  apply (Rat.cast_pos (K := ℝ)).mp
  rw [square_eq]
  exact pow_pos (positive A g H hD hl) _

theorem sqrt_eq (hl : ∀ i, 0 < L i) :
    √(square A g H : ℝ) = (jacobian g : ℝ) * (∏ i, density (g i) 0) *
      WindowTheta.det m n (castVec (widths g)) / H.volume := by
  rw [square_eq, Real.sqrt_sq]
  exact div_nonneg (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (prod_nonneg (fun _ _ => (ContinuousWindow.density_pos _ _).le)))
    (WindowTheta.det_pos (widths_pos hl g)).le) H.triangular.front_pos.det_pos.le

/-- The equal-width grid has Jacobian at most 2^(2λ). This saves two
powers of 2^λ over the general cell bound used for the precision budget. -/
theorem magnitude_sharp {B : ℕ} (hD : 0 < m + n) (hl : ∀ i, 0 < L i)
    (hd : m + n ≤ 2 * b) (hv : ∏ i, L i ≤ 2 ^ (2 * b))
    (hB : 1 ≤ B) (hmax : ∀ i, L i ≤ B) (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b))
    (ha : ∀ i j, |castMatrix A i j| ≤ 1) :
    √(square A g H : ℝ) ≤ 2 ^ (8 * bits b (m + n)) := by
  let r := bits b (m + n)
  have hJ : (jacobian g : ℝ) ≤ 2 ^ (2*r) := by exact_mod_cast jacobian_le hd g
  have hw : ∏ i, density (g i) 0 ≤ 1 :=
    prod_le_one (fun _ _ => (ContinuousWindow.density_pos _ _).le) (fun i _ => density_le_one (g i))
  have hj₀ := Nat.cast_pos (α := ℝ) |>.mpr (CellIntegral.jacobian_pos hD g)
  have hwj := (mul_le_of_le_one_right hj₀.le hw).trans hJ
  have hv' : 0 < H.volume := H.triangular.front_pos.det_pos
  have hdet := det_le hl hv g
  have hinv := reciprocal_le hl hd hB hmax hbudget ha H
  have hpos := WindowTheta.det_pos (m := m) (n := n) (widths_pos hl g)
  rw [Complex.norm_real, Real.norm_of_nonneg hpos.le] at hdet
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hv'.le] at hinv
  rw [sqrt_eq A g H hl, div_eq_mul_inv]
  calc
    _ ≤ ((2 : ℝ) ^ (2*r) * 2 ^ (2*r)) * 2 ^ (4*r) :=
      mul_le_mul (mul_le_mul hwj hdet hpos.le (by positivity)) hinv (inv_pos.mpr hv').le (by positivity)
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; unfold r; omega

theorem magnitude {B : ℕ} (hD : 0 < m + n) (hl : ∀ i, 0 < L i)
    (hd : m + n ≤ 2 * b) (hv : ∏ i, L i ≤ 2 ^ (2 * b))
    (hB : 1 ≤ B) (hmax : ∀ i, L i ≤ B) (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b))
    (ha : ∀ i j, |castMatrix A i j| ≤ 1) :
    √(square A g H : ℝ) ≤ 2 ^ (10 * bits b (m + n)) :=
  (magnitude_sharp A g H hD hl hd hv hB hmax hbudget ha).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))

variable (c : QV n) (z : Z (m + n))

/-- The angle in turns includes a half turn for every negative sign. -/
def phase (q : H.Point) : ℚ :=
  (∑ i, turn (g i)) + PhaseIncrement.angleQ A g H c z q 0

theorem fromInput_eq (q : H.Point) :
    fromInput g (referenceInput A c z g (ofFrame H)) (ExactBall.coordinates _ q) =
      (square A g H, phase A g H c z q) := by
  have he : RationalSum.unpack H.k H.l (ExactBall.coordinates _ q) = H.coeffEquiv q :=
    RationalSum.unpack_coordinates H.k H.l H.triangular q
  refine Prod.ext rfl ?_
  change (∑ i, turn (g i)) + RationalGeometry.angle H.k H.l (basisQ A g (ofFrame H))
    (shiftQ c z g (ofFrame H) 0) (frequencyQ z g (ofFrame H) 0)
    (RationalSum.unpack H.k H.l (ExactBall.coordinates _ q)) = phase A g H c z q
  rw [he]
  rfl

theorem phase_eq (q : H.Point) :
    Complex.exp (2 * π * Complex.I * (phase A g H c z q : ℂ)) =
      (∏ i, orientation (g i)) * H.phase (castVec c) (centers z g 0) q := by
  rw [phase, Rat.cast_add, mul_add, Complex.exp_add, turns_eq, PhaseIncrement.phase_eq,
    ← PhaseIncrement.angle_cast_zero, Poisson.e, Complex.ofReal_ratCast]

theorem exact_coefficient (hl : ∀ i, 0 < L i) (q : H.Point) :
    IntegralError.exactCoefficient (square A g H) (phase A g H c z q) =
      (jacobian g : ℂ) * PhaseIncrement.coefficient H (castVec c) z q := by
  rw [IntegralError.exactCoefficient, phase_eq, sqrt_eq A g H hl, PhaseIncrement.coefficient,
    amplitude]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Pi.zero_apply]
  ring

theorem point_eq (hl : ∀ i, 0 < L i) (q : H.Point) (p : Params (m + n)) :
    ((WindowTheta.det m n (castVec (widths g)) : ℂ) * (H.volume : ℂ)⁻¹) *
      (jacobian g : ℂ) * weightedTerm H (castVec c) z q p =
      IntegralError.exactCoefficient (square A g H) (phase A g H c z q) *
        Complex.exp (π * PhaseIncrement.exponent H (castVec c) z q p) := by
  rw [exact_coefficient A g H c z hl, mul_assoc (jacobian g : ℂ),
    ← PhaseIncrement.term_eq H (castVec c) z hl q p, weightedTerm]
  ring

/-- This identity converts a particular reference lattice point and cell
to its rational coefficient and one integral over the unit cube. -/
theorem integral_eq (hl : ∀ i, 0 < L i) (q : H.Point) (j : CellIntegral.Index (m + n)) :
    ((WindowTheta.det m n (castVec (widths g)) : ℂ) * (H.volume : ℂ)⁻¹) *
      (jacobian g : ℂ) *
      (∫ x in Set.Icc 0 1, weightedTerm H (castVec c) z q (param g j x)) =
      IntegralError.exactCoefficient (square A g H) (phase A g H c z q) *
      (∫ x in Set.Icc 0 1, Complex.exp (π * PhaseIncrement.exponent H (castVec c) z q
        (param g j x))) := by
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x =>
    point_eq A g H c z hl q (param g j x)))

end Coefficient

end

end DLog.LeafCoefficient
