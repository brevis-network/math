import DLog.PairNode

/-!
# Rational approximation of the scalar attached to a paired real node

The constant term in a completed square can be negative. In that case
the Gaussian is evaluated with extra precision before taking a reciprocal.
-/

namespace DLog.PairFactor

open Real
open Precision (eps)
open RationalGeometry (QMat castMatrix)

variable {d : ℕ}

/-- Binary magnitude bound for the positive part of the exponent. -/
def growth (δ : ℚ) := 7 * ⌈-δ⌉₊

theorem growth_le {δ : ℚ} {d : ℕ} (h : -(3 * (d : ℝ)) ≤ (δ : ℝ)) :
    growth δ ≤ 21 * d := by
  have hn : -δ ≤ ((3 * d : ℕ) : ℚ) := by
    have h' : -(δ : ℝ) ≤ ((3 * d : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h'
  have := Nat.ceil_le.mpr hn
  unfold growth
  omega

theorem gaussian_le (δ : ℚ) : exp (-π * (δ : ℝ)) ≤ (2 : ℝ) ^ growth δ := by
  have hδ : -(δ : ℝ) ≤ (⌈-δ⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil (-δ)
  calc
    _ ≤ exp ((⌈-δ⌉₊ : ℝ) * π) := exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    _ = exp π ^ ⌈-δ⌉₊ := Real.exp_nat_mul π _
    _ ≤ ((2 : ℝ) ^ 7) ^ ⌈-δ⌉₊ :=
      pow_le_pow_left₀ (exp_pos _).le (Precision.exp_pi_le.trans (by norm_num)) _
    _ = _ := (pow_mul _ _ _).symm

private theorem inverse_error {s t : ℕ} {u v : ℝ}
    (hu : eps s ≤ u) (he : |v - u| ≤ eps (t + 2 * s + 1)) :
    |v⁻¹ - u⁻¹| ≤ eps t := by
  have hu' := (Precision.eps_pos _).trans_le hu
  have hv : eps (s + 1) ≤ v := by
    have h := he.trans (Precision.eps_anti (by omega : s + 1 ≤ t + 2 * s + 1))
    have heq : 2 * eps (s + 1) = eps s := by
      simpa only [pow_one] using (Precision.scale_eps (by omega : s + 1 = 1 + s))
    linarith [(abs_le.mp h).1]
  have hv' := (Precision.eps_pos _).trans_le hv
  have hp : eps (s + 1) * eps s ≤ v * u :=
    mul_le_mul hv hu (Precision.eps_pos _).le hv'.le
  have ha : v⁻¹ - u⁻¹ = (u - v) / (v * u) := by field_simp
  rw [ha, abs_div, abs_of_pos (mul_pos hv' hu'), abs_sub_comm, div_le_iff₀ (mul_pos hv' hu')]
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hp (Precision.eps_pos t).le))
  unfold eps
  rw [← pow_add, ← pow_add, show t + 2 * s + 1 = t + (s + 1 + s) by omega]

/-- Signed constant terms require no transcendental function in the algorithm. -/
def signedGaussian (δ : ℚ) (t : ℕ) : ℚ :=
  if 0 ≤ δ then Exponentials.gaussian δ t
  else (Exponentials.gaussian (-δ) (t + 2 * growth δ + 1))⁻¹

theorem signedGaussian_error (δ : ℚ) (t : ℕ) :
    |(signedGaussian δ t : ℝ) - exp (-π * (δ : ℝ))| ≤ eps t := by
  rw [signedGaussian]
  split_ifs with h
  · exact Exponentials.gaussian_error h t
  · have hp := gaussian_le δ
    have hu : eps (growth δ) ≤ exp (-π * ((-δ : ℚ) : ℝ)) := by
      rw [Rat.cast_neg, mul_neg, exp_neg, eps, one_div, inv_pow]
      exact (inv_le_inv₀ (by positivity) (exp_pos _)).mpr hp
    have hi := inverse_error (t := t) hu
      (Exponentials.gaussian_error (neg_nonneg.mpr (le_of_not_ge h)) _)
    rwa [Rat.cast_neg, mul_neg, exp_neg, inv_inv, ← Rat.cast_inv] at hi

/-- Conservative bound obtained directly from a rational determinant. -/
def detBits (q : ℚ) : ℕ := Nat.clog 2 (⌈q⁻¹⌉₊ + 1)

theorem inv_sqrt_le (q : ℚ) : (√(q : ℝ))⁻¹ ≤ (2 : ℝ) ^ detBits q := by
  have hq : (q : ℝ)⁻¹ ≤ (⌈q⁻¹⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil q⁻¹
  have hb : (⌈q⁻¹⌉₊ : ℝ) + 1 ≤ (2 : ℝ) ^ detBits q := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (⌈q⁻¹⌉₊ + 1)
  rw [← sqrt_inv]
  exact sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := detBits q)]⟩

def scalar (q δ : ℚ) (t : ℕ) : ℚ :=
  let w := t + detBits q + growth δ + 4
  signedGaussian δ w * Constants.invSqrtApprox q w

theorem scalar_error {q : ℚ} (hq : 0 < q) (δ : ℚ) (t : ℕ) :
    |(scalar q δ t : ℝ) - exp (-π * (δ : ℝ)) / √(q : ℝ)| ≤ eps t := by
  let w := t + detBits q + growth δ + 4
  have hx : ‖(exp (-π * (δ : ℝ)) : ℂ)‖ ≤ (2 : ℝ) ^ growth δ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    exact gaussian_le δ
  have hy : ‖((√(q : ℝ))⁻¹ : ℝ)‖ ≤ (2 : ℝ) ^ detBits q := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_sqrt_le q
  have hx' : ‖((signedGaussian δ w : ℝ) : ℂ) - (exp (-π * (δ : ℝ)) : ℂ)‖ ≤ eps w := by
    rw [← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs]
    exact signedGaussian_error _ _
  have hy' : ‖((Constants.invSqrtApprox q w : ℝ) : ℂ) - (((√(q : ℝ))⁻¹ : ℝ) : ℂ)‖ ≤ eps w := by
    rw [← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs]
    exact Constants.invSqrtApprox_error hq w
  have h := PairNode.product_error (T := t) le_rfl hx
    ((Complex.norm_real _).trans_le hy) hx' hy'
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  rw [scalar, Rat.cast_mul, div_eq_mul_inv]
  exact h.trans (Precision.eps_anti (by omega))

/-- Numerical prefactor using the executable determinant. -/
def approx (G : QMat d) (δ : ℚ) (t : ℕ) : ℚ := scalar (FastMatrix.det G) δ t

theorem error {G : QMat d} (hG : (castMatrix G).PosDef) (δ : ℚ) (t : ℕ) :
    |(approx G δ t : ℝ) - PairPoisson.prefactor (castMatrix G) (δ : ℝ)| ≤ eps t := by
  have hg : 0 < G.det := by
    have he := hG.det_pos
    rw [← RationalGeometry.cast_det] at he
    exact_mod_cast he
  rw [approx, FastMatrix.det_eq, PairPoisson.prefactor, ← RationalGeometry.cast_det]
  exact scalar_error hg δ t

/-- The rounded sample has just one external numerical input, the lattice sum. -/
def sample (G : QMat d) (δ : ℚ) (T u b : ℕ) (z : ℚ × ℚ) : ℚ × ℚ :=
  PairNode.approx T (approx G δ (PairNode.guardBits T u b)) z

theorem sample_error {G : QMat d} (hG : (castMatrix G).PosDef) {δ : ℚ} {T u b : ℕ}
    {w : ℂ} {z : ℚ × ℚ}
    (ha : PairPoisson.prefactor (castMatrix G) (δ : ℝ) ≤ (2 : ℝ)^(17*b))
    (hw : ‖w‖ ≤ (2 : ℝ)^u)
    (ez : ‖BallInterpolation.value z - w‖ ≤ eps (PairNode.guardBits T u b)) :
    ‖BallInterpolation.value (sample G δ T u b z) -
      (PairPoisson.prefactor (castMatrix G) (δ : ℝ) : ℂ) * w‖ ≤ eps T := by
  have hp : 0 ≤ PairPoisson.prefactor (castMatrix G) (δ : ℝ) :=
    div_nonneg (exp_pos _).le (sqrt_nonneg _)
  exact PairNode.approx_error (by rwa [abs_of_nonneg hp]) hw (error hG _ _) ez

end DLog.PairFactor
