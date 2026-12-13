import Mathlib

/-!
# An oriented Gaussian rectangle as a single real integral

The differential identity is proved entirely over the reals. A continuous
mixed derivative can be integrated in either order on a compact rectangle.
This treats negative upper limits as well as the removable endpoint at zero.
-/

noncomputable section

namespace DLog.Plackett

open Real MeasureTheory Set Filter
open scoped Topology

/-- The rational change of parameter used in the Gaussian pair formula. -/
def A (v : ℝ) : ℝ := 2 * v / (1 + v ^ 2)

def B (v : ℝ) : ℝ := (1 - v ^ 2) / (1 + v ^ 2)

/-- The continuous extension of `A v / v`. -/
def rate (v : ℝ) : ℝ := 2 / (1 + v ^ 2)

def envelope (v s t : ℝ) : ℝ := exp (-π * A v ^ 2 * (s ^ 2 + t ^ 2))

def phase (v s t : ℝ) : ℝ := 2 * π * A v * B v * s * t

/-- The interpolating density vanishes at zero and factors at one. -/
def P (v s t : ℝ) : ℝ := A v * envelope v s t * cos (phase v s t)

/-- The quotient in the paper. It is used away from zero. -/
def K (v s t : ℝ) : ℝ := envelope v s t * sin (phase v s t) / (2 * π * v)

/-- The endpoint value makes the integrand continuous. -/
def extendedK (v s t : ℝ) : ℝ := if v = 0 then 2 * s * t else K v s t

/-- Derivative of `extendedK` with respect to the first spatial coordinate. -/
def slope (v s t : ℝ) : ℝ :=
  rate v * envelope v s t * (B v * t * cos (phase v s t) - A v * s * sin (phase v s t))

/-- Both the mixed spatial derivative and the parameter derivative. -/
def D (v s t : ℝ) : ℝ :=
  rate v * envelope v s t *
    (B v * (1 - 2 * π * A v ^ 2 * (s ^ 2 + t ^ 2)) * cos (phase v s t) -
      2 * π * A v * (B v ^ 2 - A v ^ 2) * s * t * sin (phase v s t))

theorem A_eq (v : ℝ) : A v = v * rate v := by
  unfold A rate
  ring

theorem hasDerivAt_A (v : ℝ) : HasDerivAt A (rate v * B v) v := by
  have h := ((hasDerivAt_id' v).const_mul 2).div
    (((hasDerivAt_id' v).pow 2).const_add 1) (by dsimp; positivity)
  apply h.congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, rate, B]
  field_simp
  ring

theorem hasDerivAt_B (v : ℝ) : HasDerivAt B (-(rate v * A v)) v := by
  have h := (((hasDerivAt_id' v).pow 2).const_sub 1).div
    (((hasDerivAt_id' v).pow 2).const_add 1) (by dsimp; positivity)
  apply h.congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, rate, A]
  field_simp
  ring

@[fun_prop] theorem continuous_A : Continuous A :=
  continuous_iff_continuousAt.mpr fun v => (hasDerivAt_A v).continuousAt

@[fun_prop] theorem continuous_B : Continuous B :=
  continuous_iff_continuousAt.mpr fun v => (hasDerivAt_B v).continuousAt

@[fun_prop] theorem continuous_rate : Continuous rate := by
  unfold rate
  fun_prop (disch := intro v; positivity)

theorem hasDerivAt_P (v s t : ℝ) : HasDerivAt (fun u => P u s t) (D v s t) v := by
  have ha := hasDerivAt_A v
  have hb := hasDerivAt_B v
  have he := (((ha.pow 2).const_mul (-π)).mul_const (s ^ 2 + t ^ 2)).exp
  have hc := (((((ha.const_mul (2 * π)).mul hb).mul_const s).mul_const t).cos)
  apply ((ha.mul he).mul hc).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.mul_apply, D, envelope, phase]
  ring

theorem hasDerivAt_K {v : ℝ} (hv : v ≠ 0) (s t : ℝ) :
    HasDerivAt (fun x => K v x t) (slope v s t) s := by
  have hx := hasDerivAt_id' s
  have he := (((hx.pow 2).add_const (t ^ 2)).const_mul (-π * A v ^ 2)).exp
  have hs := ((hx.const_mul (2 * π * A v * B v)).mul_const t).sin
  apply ((he.mul hs).div_const (2 * π * v)).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, slope, envelope, phase]
  rw [A_eq v]
  field_simp [pi_pos.ne']
  ring

theorem hasDerivAt_extendedK (v s t : ℝ) :
    HasDerivAt (fun x => extendedK v x t) (slope v s t) s := by
  by_cases hv : v = 0
  · subst v
    simp only [extendedK, if_true]
    apply (((hasDerivAt_id' s).const_mul 2).mul_const t).congr_deriv
    simp [slope, envelope, phase, A, B, rate]
  · simpa only [extendedK, if_neg hv] using hasDerivAt_K hv s t

theorem hasDerivAt_slope (v s t : ℝ) :
    HasDerivAt (fun y => slope v s y) (D v s t) t := by
  have hy := hasDerivAt_id' t
  have he := (((hy.pow 2).const_add (s ^ 2)).const_mul (-π * A v ^ 2)).exp
  have hp := hy.const_mul (2 * π * A v * B v * s)
  have h₁ := (hy.const_mul (B v)).mul hp.cos
  have h₂ := hp.sin.const_mul (A v * s)
  apply ((he.const_mul (rate v)).mul (h₁.sub h₂)).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply, Pi.mul_apply, D, envelope, phase]
  ring

/-- The real Plackett differential identity, including both spatial
derivatives in the order appropriate for integration over the rectangle. -/
theorem differential_identity {v : ℝ} (hv : v ≠ 0) (s t : ℝ) :
    deriv (fun u => P u s t) v = deriv (fun y => deriv (fun x => K v x y) s) t := by
  have he : (fun y => deriv (fun x => K v x y) s) = slope v s :=
    funext fun y => (hasDerivAt_K hv s y).deriv
  rw [he, (hasDerivAt_P v s t).deriv, (hasDerivAt_slope v s t).deriv]

section Integration

private theorem continuous_D {X : Type*} [TopologicalSpace X] {v s t : X → ℝ}
    (hv : Continuous v) (hs : Continuous s) (ht : Continuous t) :
    Continuous (fun x => D (v x) (s x) (t x)) := by
  unfold D envelope phase
  fun_prop

private theorem continuous_slope {X : Type*} [TopologicalSpace X] {v s t : X → ℝ}
    (hv : Continuous v) (hs : Continuous s) (ht : Continuous t) :
    Continuous (fun x => slope (v x) (s x) (t x)) := by
  unfold slope envelope phase
  fun_prop

@[simp] theorem P_zero (s t : ℝ) : P 0 s t = 0 := by simp [P, A]

@[simp] theorem slope_zero (v s : ℝ) : slope v s 0 = 0 := by simp [slope, phase]

@[simp] theorem extendedK_zero_left (v t : ℝ) : extendedK v 0 t = 0 := by
  simp [extendedK, K, phase]

@[simp] theorem extendedK_zero (s t : ℝ) : extendedK 0 s t = 2 * s * t := by
  simp [extendedK]

theorem integral_D_v (r s t : ℝ) : (∫ v in (0 : ℝ)..r, D v s t) = P r s t := by
  have hc : Continuous (fun v => D v s t) :=
    continuous_D continuous_id continuous_const continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => P v s t)
    (fun v _ => hasDerivAt_P v s t) (hc.intervalIntegrable _ _), P_zero, sub_zero]

theorem integral_D_t (v s y : ℝ) : (∫ t in (0 : ℝ)..y, D v s t) = slope v s y := by
  have hc : Continuous (fun t => D v s t) :=
    continuous_D continuous_const continuous_const continuous_id
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := slope v s)
    (fun t _ => hasDerivAt_slope v s t) (hc.intervalIntegrable _ _), slope_zero, sub_zero]

theorem integral_slope (v x y : ℝ) :
    (∫ s in (0 : ℝ)..x, slope v s y) = extendedK v x y := by
  have hc : Continuous (fun s => slope v s y) :=
    continuous_slope continuous_const continuous_id continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => extendedK v s y)
    (fun s _ => hasDerivAt_extendedK v s y) (hc.intervalIntegrable _ _),
    extendedK_zero_left, sub_zero]

/-- Integrating the mixed spatial derivative leaves only the far corner. -/
theorem integral_D_rectangle (v x y : ℝ) :
    (∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, D v s t) = extendedK v x y := by
  simp_rw [integral_D_t, integral_slope]

/-- The quotient has a continuous extension by its integral representation.
This avoids any bound that deteriorates as the parameter tends to zero. -/
theorem continuous_extendedK (x y : ℝ) : Continuous (fun v => extendedK v x y) := by
  simp_rw [← integral_slope]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun v s => slope v s y)
    (continuous_slope continuous_fst continuous_snd continuous_const) 0 x

theorem tendsto_K_zero (x y : ℝ) :
    Tendsto (fun v => K v x y) (𝓝[≠] (0 : ℝ)) (𝓝 (2 * x * y)) := by
  have h := (continuous_extendedK x y).tendsto 0
  rw [extendedK_zero] at h
  refine (tendsto_nhdsWithin_of_tendsto_nhds h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact if_neg hv

theorem intervalIntegrable_K (x y : ℝ) :
    IntervalIntegrable (fun v => K v x y) volume 0 1 := by
  refine IntervalIntegrable.congr ?_ ((continuous_extendedK x y).intervalIntegrable _ _)
  rw [uIoc_of_le zero_le_one]
  exact fun v hv => if_neg hv.1.ne'

/-- A formula without division by the integration parameter. -/
theorem extendedK_eq_sinc (v x y : ℝ) :
    extendedK v x y =
      envelope v x y * rate v * B v * x * y * sinc (phase v x y) := by
  by_cases hv : v = 0
  · subst v
    simp [envelope, phase, rate, A, B]
  have hs (z : ℝ) : sin z = z * sinc z := by
    by_cases hz : z = 0
    · simp [hz]
    rw [sinc_of_ne_zero hz, mul_div_cancel₀ _ hz]
  have hp : phase v x y = (2 * π * v) * (rate v * B v * x * y) := by
    rw [phase, A_eq]
    ring
  rw [extendedK, if_neg hv, K, hs, hp]
  field_simp [pi_pos.ne']

/-- A uniform bound on the real line, including the removable endpoint. -/
theorem abs_extendedK_le (v x y : ℝ) : |extendedK v x y| ≤ 2 * |x| * |y| := by
  have hd : 0 < 1 + v ^ 2 := by positivity
  have he : |envelope v x y| ≤ 1 := by
    rw [envelope, abs_of_pos (exp_pos _), exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (sq_nonneg _)) (by positivity)
  have hr : |rate v| ≤ 2 := by
    rw [rate, abs_of_pos (by positivity : 0 < 2 / (1 + v ^ 2)), div_le_iff₀ hd]
    nlinarith [sq_nonneg v]
  have hb : |B v| ≤ 1 := by
    rw [B, abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul, abs_le]
    constructor <;> nlinarith [sq_nonneg v]
  have hs := abs_sinc_le_one (phase v x y)
  rw [extendedK_eq_sinc]
  simp only [abs_mul]
  calc
    _ ≤ 1 * 2 * 1 * |x| * |y| * 1 := by gcongr
    _ = _ := by ring

theorem abs_K_le (v x y : ℝ) : |K v x y| ≤ 2 * |x| * |y| := by
  by_cases hv : v = 0
  · subst v
    simp only [K, mul_zero, div_zero, abs_zero]
    positivity
  simpa only [extendedK, if_neg hv] using abs_extendedK_le v x y

private theorem swap_intervals (f : ℝ → ℝ → ℝ) (hf : Continuous f.uncurry) (a b : ℝ) :
    (∫ x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b, f x y) =
      ∫ y in (0 : ℝ)..b, ∫ x in (0 : ℝ)..a, f x y := by
  apply intervalIntegral_intervalIntegral_swap
  exact (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- The oriented rectangle integral with the interpolation parameter last. -/
def rectangle (x y v : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, P v s t

/-- Integrate the continuous mixed derivative in two different orders.
All three upper limits may have either sign. -/
theorem rectangle_eq (x y r : ℝ) :
    rectangle x y r = ∫ v in (0 : ℝ)..r, extendedK v x y := by
  calc
    _ = ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, ∫ v in (0 : ℝ)..r, D v s t := by
      simp_rw [integral_D_v]
      rfl
    _ = ∫ s in (0 : ℝ)..x, ∫ v in (0 : ℝ)..r, ∫ t in (0 : ℝ)..y, D v s t := by
      apply intervalIntegral.integral_congr
      intro s _
      exact swap_intervals (fun t v => D v s t)
        (continuous_D continuous_snd continuous_const continuous_fst) y r
    _ = ∫ v in (0 : ℝ)..r, ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, D v s t := by
      apply swap_intervals (fun s v => ∫ t in (0 : ℝ)..y, D v s t)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun p : ℝ × ℝ => fun t => D p.2 p.1 t)
        (continuous_D (continuous_snd.comp continuous_fst)
          (continuous_fst.comp continuous_fst) continuous_snd) 0 y
    _ = _ := by simp_rw [integral_D_rectangle]

theorem hasDerivAt_rectangle (x y v : ℝ) :
    HasDerivAt (rectangle x y) (extendedK v x y) v := by
  rw [funext (rectangle_eq x y)]
  have hc := continuous_extendedK x y
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem hasDerivAt_rectangle_of_ne_zero (x y : ℝ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (rectangle x y) (K v x y) v := by
  simpa only [extendedK, if_neg hv] using hasDerivAt_rectangle x y v

end Integration

theorem P_one (s t : ℝ) : P 1 s t = exp (-π * s ^ 2) * exp (-π * t ^ 2) := by
  have ha : A 1 = 1 := by norm_num [A]
  have hb : B 1 = 0 := by norm_num [B]
  simp [P, envelope, phase, ha, hb, mul_add, exp_add]

/-- The centered Gaussian primitive, with total mass normalized to one. -/
def F0 (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, exp (-π * s ^ 2)

theorem rectangle_one (x y : ℝ) : rectangle x y 1 = F0 x * F0 y := by
  unfold rectangle F0
  simp_rw [P_one, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- The pair identity with its continuous integrand at the lower endpoint. -/
theorem pair_extended (x y : ℝ) :
    F0 x * F0 y = ∫ v in (0 : ℝ)..1, extendedK v x y :=
  (rectangle_one x y).symm.trans (rectangle_eq x y 1)

/-- The univariate integral with the quotient as written for `0 < v ≤ 1`. -/
theorem gaussian_pair (x y : ℝ) :
    (∫ s in (0 : ℝ)..x, exp (-π * s ^ 2)) * (∫ t in (0 : ℝ)..y, exp (-π * t ^ 2)) =
      ∫ v in (0 : ℝ)..1, K v x y := by
  refine (pair_extended x y).trans (intervalIntegral.integral_congr_Ioo_of_le zero_le_one ?_)
  exact fun v hv => if_neg hv.1.ne'

/-- The paper's formula with the factor `1 / (2π)` outside the integral. -/
theorem pair (x y : ℝ) :
    F0 x * F0 y = 1 / (2 * π) * ∫ v in (0 : ℝ)..1,
      exp (-π * A v ^ 2 * (x ^ 2 + y ^ 2)) * sin (2 * π * A v * B v * x * y) / v := by
  rw [← intervalIntegral.integral_const_mul]
  refine (gaussian_pair x y).trans (intervalIntegral.integral_congr ?_)
  intro v _
  unfold K envelope phase
  ring

/-- The Gaussian cumulative function in the normalization of the paper. -/
def Φ (x : ℝ) : ℝ := ∫ s in Iic x, exp (-π * s ^ 2)

theorem Phi_zero : Φ 0 = 1 / 2 := by
  have hi := integrable_exp_neg_mul_sq pi_pos
  have he := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  rw [integral_gaussian_Ioi, integral_gaussian, div_self pi_pos.ne', sqrt_one] at he
  unfold Φ
  linarith

theorem F0_eq (x : ℝ) : F0 x = Φ x - 1 / 2 := by
  have hi := integrable_exp_neg_mul_sq pi_pos
  rw [← Phi_zero]
  exact (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn).symm

theorem pair_Phi (x y : ℝ) :
    (Φ x - 1 / 2) * (Φ y - 1 / 2) = 1 / (2 * π) * ∫ v in (0 : ℝ)..1,
      exp (-π * A v ^ 2 * (x ^ 2 + y ^ 2)) * sin (2 * π * A v * B v * x * y) / v := by
  rw [← F0_eq, ← F0_eq, pair]

/-- All four corners of a pair of differences use the same real parameter. -/
def cornerKernel (x₀ x₁ y₀ y₁ v : ℝ) : ℝ :=
  (extendedK v x₁ y₁ - extendedK v x₁ y₀) -
    (extendedK v x₀ y₁ - extendedK v x₀ y₀)

theorem continuous_cornerKernel (x₀ x₁ y₀ y₁ : ℝ) : Continuous (cornerKernel x₀ x₁ y₀ y₁) :=
  ((continuous_extendedK x₁ y₁).sub (continuous_extendedK x₁ y₀)).sub
    ((continuous_extendedK x₀ y₁).sub (continuous_extendedK x₀ y₀))

theorem pair_differences (x₀ x₁ y₀ y₁ : ℝ) :
    (Φ x₁ - Φ x₀) * (Φ y₁ - Φ y₀) =
      ∫ v in (0 : ℝ)..1, cornerKernel x₀ x₁ y₀ y₁ v := by
  have hi (x y : ℝ) : IntervalIntegrable (fun v => extendedK v x y) volume 0 1 :=
    (continuous_extendedK x y).intervalIntegrable _ _
  unfold cornerKernel
  rw [intervalIntegral.integral_sub ((hi x₁ y₁).sub (hi x₁ y₀))
    ((hi x₀ y₁).sub (hi x₀ y₀)), intervalIntegral.integral_sub (hi x₁ y₁) (hi x₁ y₀),
    intervalIntegral.integral_sub (hi x₀ y₁) (hi x₀ y₀)]
  simp_rw [← pair_extended, F0_eq]
  ring

end DLog.Plackett
