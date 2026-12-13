import DLog.Plackett

/-!
# Complex extension and local bounds for the paired Gaussian integral

The complex integration parameter ranges over closed disks of radius
`2⁻¹²` centered on the real unit interval. A divided difference of sine
removes the apparent singularity at the origin. All estimates below are
uniform in the real coordinates and the centers of these disks.
-/

noncomputable section

namespace DLog.PairKernel

open Real Set Filter
open scoped Topology

section Sinc

/-- The entire extension of the normalized sine, including its value at zero. -/
def csinc : ℂ → ℂ := dslope Complex.sin 0

@[simp] theorem csinc_zero : csinc 0 = 1 := by
  rw [csinc, dslope_same, Complex.deriv_sin, Complex.cos_zero]

theorem csinc_eq {z : ℂ} (hz : z ≠ 0) : csinc z = Complex.sin z / z := by
  rw [csinc, dslope_of_ne _ hz, slope_def_field, Complex.sin_zero, sub_zero, sub_zero]

theorem sin_eq (z : ℂ) : Complex.sin z = z * csinc z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [csinc_eq hz, mul_div_cancel₀ _ hz]

theorem csinc_real (x : ℝ) : csinc x = (sinc x : ℂ) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [csinc_eq (Complex.ofReal_ne_zero.mpr hx), sinc_of_ne_zero hx,
    Complex.ofReal_div, Complex.ofReal_sin]

@[fun_prop] theorem analyticAt_csinc (z : ℂ) : AnalyticAt ℂ csinc z := by
  have hd : DifferentiableOn ℂ csinc univ :=
    (Complex.differentiableOn_dslope univ_mem).mpr Complex.differentiable_sin.differentiableOn
  exact hd.analyticAt univ_mem

/-- A real segment integral for the entire normalized sine. -/
theorem csinc_integral (z : ℂ) :
    csinc z = ∫ u in (0 : ℝ)..1, Complex.cos (z * (u : ℂ)) := by
  by_cases hz : z = 0
  · simp [hz]
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => Complex.sin (z * (t : ℂ)))
      (Complex.cos (z * (u : ℂ)) * z) u := by
    simpa only [mul_one] using (((hasDerivAt_id' (u : ℂ)).const_mul z).csin).comp_ofReal
  have hc : Continuous (fun u : ℝ => Complex.cos (z * (u : ℂ)) * z) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun u : ℝ => Complex.sin (z * (u : ℂ)))
    (fun u _ => hd u) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const, Complex.ofReal_one, Complex.ofReal_zero, mul_one,
    mul_zero, Complex.sin_zero, sub_zero] at h
  rw [csinc_eq hz, div_eq_iff hz]
  exact h.symm

theorem norm_cos_le (z : ℂ) : ‖Complex.cos z‖ ≤ exp |z.im| := by
  rw [Complex.cos, norm_div, Complex.norm_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    mul_two]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_exp, Complex.mul_I_re, exp_le_exp]
    exact neg_le_abs _
  · rw [Complex.norm_exp, Complex.mul_I_re, Complex.neg_im, neg_neg, exp_le_exp]
    exact le_abs_self _

theorem norm_csinc_le (z : ℂ) : ‖csinc z‖ ≤ exp |z.im| := by
  rw [csinc_integral]
  have h (u : ℝ) (hu : u ∈ uIoc (0 : ℝ) 1) : ‖Complex.cos (z * (u : ℂ))‖ ≤ exp |z.im| := by
    rw [uIoc_of_le zero_le_one] at hu
    refine (norm_cos_le _).trans (exp_le_exp.mpr ?_)
    rw [Complex.im_mul_ofReal, abs_mul, abs_of_pos hu.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hu.2
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const h

theorem norm_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ ‖z‖ * exp |z.im| := by
  rw [sin_eq, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_csinc_le z) (norm_nonneg z)

end Sinc

section Extension

def A (v : ℂ) := 2 * v / (1 + v ^ 2)

def B (v : ℂ) := (1 - v ^ 2) / (1 + v ^ 2)

def rate (v : ℂ) := 2 / (1 + v ^ 2)

def exponent (v : ℂ) (x y : ℝ) := A v ^ 2 * ((-π * (x ^ 2 + y ^ 2) : ℝ) : ℂ)

def phase (v : ℂ) (x y : ℝ) := A v * B v * ((2 * π * x * y : ℝ) : ℂ)

/-- The complex kernel. All factors here are analytic at zero. -/
def K (v : ℂ) (x y : ℝ) :=
  rate v * B v * ((x * y : ℝ) : ℂ) * (Complex.exp (exponent v x y) * csinc (phase v x y))

/-- The additional Gaussian is independent of the integration parameter. -/
def damped (ε z₁ z₂ x y : ℝ) (v : ℂ) :=
  K v x y * (exp (-π * ε * (z₁ ^ 2 + z₂ ^ 2)) : ℂ)

theorem K_quotient {v : ℂ} (hv : v ≠ 0) (x y : ℝ) :
    K v x y = Complex.exp (exponent v x y) * Complex.sin (phase v x y) /
      (2 * (π : ℂ) * v) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hp : phase v x y = (2 * (π : ℂ) * v) * (rate v * B v * ((x * y : ℝ) : ℂ)) := by
    unfold phase A rate
    push_cast
    ring
  rw [K, sin_eq, hp]
  field_simp

theorem A_real (r : ℝ) : A r = (Plackett.A r : ℂ) := by simp [A, Plackett.A]

theorem B_real (r : ℝ) : B r = (Plackett.B r : ℂ) := by simp [B, Plackett.B]

theorem rate_real (r : ℝ) : rate r = (Plackett.rate r : ℂ) := by simp [rate, Plackett.rate]

theorem exponent_real (r x y : ℝ) :
    exponent r x y = ((-π * Plackett.A r ^ 2 * (x ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  rw [exponent, A_real]
  push_cast
  ring

theorem phase_real (r x y : ℝ) : phase r x y = (Plackett.phase r x y : ℂ) := by
  rw [phase, A_real, B_real, Plackett.phase]
  push_cast
  ring

/-- Agreement on every real parameter, with the removable value at zero. -/
theorem K_real (r x y : ℝ) : K r x y = (Plackett.extendedK r x y : ℂ) := by
  rw [K, exponent_real, phase_real, rate_real, B_real, csinc_real,
    ← Complex.ofReal_exp, Plackett.extendedK_eq_sinc, Plackett.envelope]
  simp only [Complex.ofReal_mul]
  ring

theorem hasDerivAt_A {v : ℂ} (hv : 1 + v ^ 2 ≠ 0) :
    HasDerivAt A (rate v * B v) v := by
  have h := ((hasDerivAt_id' v).const_mul 2).div
    (((hasDerivAt_id' v).pow 2).const_add 1) hv
  apply h.congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, rate, B]
  field_simp
  ring

theorem hasDerivAt_B {v : ℂ} (hv : 1 + v ^ 2 ≠ 0) :
    HasDerivAt B (-(rate v * A v)) v := by
  have h := (((hasDerivAt_id' v).pow 2).const_sub 1).div
    (((hasDerivAt_id' v).pow 2).const_add 1) hv
  apply h.congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, rate, A]
  field_simp
  ring

theorem analyticAt_K {v : ℂ} (h : 1 + v ^ 2 ≠ 0) (x y : ℝ) :
    AnalyticAt ℂ (fun z => K z x y) v := by
  unfold K exponent phase A B rate
  fun_prop (disch := assumption)

theorem analyticAt_damped {v : ℂ} (h : 1 + v ^ 2 ≠ 0) (ε z₁ z₂ x y : ℝ) :
    AnalyticAt ℂ (damped ε z₁ z₂ x y) v :=
  (analyticAt_K h x y).fun_mul analyticAt_const

end Extension

/-- Radius of every complex disk used in the quadrature argument. -/
def radius : ℝ := 1 / 2 ^ 12

theorem radius_pos : 0 < radius := by unfold radius; positivity

/-- A point of one of the closed disks centered on the integration interval. -/
structure Near (r : ℝ) (v : ℂ) : Prop where
  center : r ∈ Icc (0 : ℝ) 1
  close : ‖v - (r : ℂ)‖ ≤ radius

namespace Near

variable {r : ℝ} {v : ℂ} (h : Near r v)

theorem of_mem (hr : r ∈ Icc (0 : ℝ) 1) (hv : v ∈ Metric.closedBall (r : ℂ) radius) :
    Near r v := ⟨hr, by simpa only [Metric.mem_closedBall, dist_eq_norm] using hv⟩

include h

private theorem close' : ‖v - (r : ℂ)‖ ≤ 1 / 4096 := by
  simpa only [radius, show (2 : ℝ) ^ 12 = 4096 by norm_num] using h.close

theorem norm_le : ‖v‖ ≤ 11 / 10 := by
  have hd := norm_sub_norm_le v (r : ℂ)
  rw [Complex.norm_of_nonneg h.center.1] at hd
  linarith [h.close', h.center.2]

private theorem plus_le : ‖v + (r : ℂ)‖ ≤ 21 / 10 := by
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_of_nonneg h.center.1]
  linarith [h.norm_le, h.center.2]

omit h in
private theorem real_den (r : ℝ) : 1 ≤ ‖1 + (r : ℂ) ^ 2‖ := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_of_nonneg (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The two poles are avoided quantitatively on the whole closed disk. -/
theorem denominator : 99 / 100 < ‖1 + v ^ 2‖ := by
  have he : ‖(1 + v ^ 2) - (1 + (r : ℂ) ^ 2)‖ ≤ 21 / 10 * (1 / 4096) := by
    rw [add_sub_add_left_eq_sub, sq_sub_sq, norm_mul]
    exact mul_le_mul h.plus_le h.close' (norm_nonneg _) (by norm_num)
  have hd := norm_sub_norm_le (1 + (r : ℂ) ^ 2) (1 + v ^ 2)
  rw [norm_sub_rev] at hd
  linarith [(real_den r)]

theorem den_pos : 0 < ‖1 + v ^ 2‖ :=
  (by norm_num : (0 : ℝ) < 99 / 100).trans h.denominator

theorem den_ne : 1 + v ^ 2 ≠ 0 := norm_pos_iff.mp h.den_pos

theorem norm_rate : ‖rate v‖ ≤ 21 / 10 := by
  rw [rate, norm_div, Complex.norm_two, div_le_iff₀ h.den_pos]
  linarith [h.denominator]

theorem norm_A : ‖A v‖ ≤ 5 / 2 := by
  rw [A, norm_div, norm_mul, Complex.norm_two, div_le_iff₀ h.den_pos]
  linarith [h.denominator, h.norm_le]

theorem norm_B : ‖B v‖ ≤ 5 / 2 := by
  rw [B, norm_div, div_le_iff₀ h.den_pos]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_pow]
  linarith [h.denominator, pow_le_pow_left₀ (norm_nonneg _) h.norm_le 2]

/-- Both derivatives have a common bound on the closed disk. -/
theorem norm_derivatives : ‖deriv A v‖ ≤ 6 ∧ ‖deriv B v‖ ≤ 6 := by
  rw [(hasDerivAt_A h.den_ne).deriv, (hasDerivAt_B h.den_ne).deriv, norm_neg, norm_mul, norm_mul]
  exact ⟨(mul_le_mul h.norm_rate h.norm_B (norm_nonneg _) (by norm_num)).trans (by norm_num),
    (mul_le_mul h.norm_rate h.norm_A (norm_nonneg _) (by norm_num)).trans (by norm_num)⟩

private theorem diff_bound (u : ℂ) (hu : ‖u‖ ≤ 21 / 10) :
    ‖2 * (v - (r : ℂ)) * u / ((1 + v ^ 2) * (1 + (r : ℂ) ^ 2))‖ ≤ 5 / 4096 := by
  have hd : 99 / 100 ≤ ‖(1 + v ^ 2) * (1 + (r : ℂ) ^ 2)‖ := by
    rw [norm_mul]
    exact h.denominator.le.trans (le_mul_of_one_le_right h.den_pos.le (real_den r))
  rw [norm_div, div_le_iff₀ ((by norm_num : (0 : ℝ) < 99 / 100).trans_le hd),
    norm_mul, norm_mul, Complex.norm_two]
  calc
    _ ≤ 2 * (1 / 4096) * (21 / 10 : ℝ) := by gcongr; exact h.close'
    _ ≤ 5 / 4096 * ‖(1 + v ^ 2) * (1 + (r : ℂ) ^ 2)‖ := by linarith

/-- Exact rational difference identities give uniform bounds without
estimating a derivative on paths outside the disk. -/
theorem norm_A_sub : ‖A v - A r‖ ≤ 5 / 4096 := by
  have hr : 1 + (r : ℂ) ^ 2 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (real_den r))
  have he : A v - A r =
      2 * (v - (r : ℂ)) * (1 - v * r) / ((1 + v ^ 2) * (1 + (r : ℂ) ^ 2)) := by
    unfold A
    field_simp [h.den_ne]
    ring
  rw [he]
  apply h.diff_bound
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_of_nonneg h.center.1]
  linarith [h.norm_le, mul_le_of_le_one_right (norm_nonneg v) h.center.2]

theorem norm_B_sub : ‖B v - B r‖ ≤ 5 / 4096 := by
  have hr : 1 + (r : ℂ) ^ 2 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (real_den r))
  have he : B v - B r =
      2 * (v - (r : ℂ)) * (-(v + r)) / ((1 + v ^ 2) * (1 + (r : ℂ) ^ 2)) := by
    unfold B
    field_simp [h.den_ne]
    ring
  rw [he]
  exact h.diff_bound _ (by rw [norm_neg]; exact h.plus_le)

theorem im_A : |(A v).im| ≤ 5 / 4096 := by
  simpa only [Complex.sub_im, A_real, Complex.ofReal_im, sub_zero] using
    (Complex.abs_im_le_norm _).trans h.norm_A_sub

theorem im_B : |(B v).im| ≤ 5 / 4096 := by
  simpa only [Complex.sub_im, B_real, Complex.ofReal_im, sub_zero] using
    (Complex.abs_im_le_norm _).trans h.norm_B_sub

theorem re_A_sq : -(1 / 64) ≤ (A v ^ 2).re := by
  rw [sq, Complex.mul_re]
  have hs := pow_le_pow_left₀ (abs_nonneg _) h.im_A 2
  rw [sq_abs] at hs
  nlinarith [sq_nonneg (A v).re]

theorem im_AB : |(A v * B v).im| ≤ 1 / 64 := by
  have ha := (Complex.abs_re_le_norm (A v)).trans h.norm_A
  have hb := (Complex.abs_re_le_norm (B v)).trans h.norm_B
  rw [Complex.mul_im]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (5 / 2 : ℝ) * (5 / 4096) + (5 / 4096) * (5 / 2) := by
      exact add_le_add (mul_le_mul ha h.im_B (abs_nonneg _) (by norm_num))
        (mul_le_mul h.im_A hb (abs_nonneg _) (by norm_num))
    _ ≤ _ := by norm_num

theorem exponent_le (x y : ℝ) : (exponent v x y).re ≤ π * (x ^ 2 + y ^ 2) / 64 := by
  rw [exponent, Complex.re_mul_ofReal]
  have hp : 0 ≤ π * (x ^ 2 + y ^ 2) := by positivity
  linarith [mul_le_mul_of_nonneg_right h.re_A_sq hp]

end Near

private theorem abs_product_le (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

namespace Near

variable {r : ℝ} {v : ℂ} (h : Near r v)
include h

theorem phase_im_le (x y : ℝ) : |(phase v x y).im| ≤ π * (x ^ 2 + y ^ 2) / 64 := by
  rw [phase, Complex.im_mul_ofReal, abs_mul, mul_assoc (2 * π), abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  calc
    _ ≤ 1 / 64 * (2 * π * ((x ^ 2 + y ^ 2) / 2)) :=
      mul_le_mul h.im_AB (mul_le_mul_of_nonneg_left (abs_product_le x y) (by positivity))
        (by positivity) (by norm_num)
    _ = _ := by ring

/-- The exponential and the entire normalized sine each cost at most
`π (x² + y²) / 64` in the exponent. -/
theorem norm_K_le (x y : ℝ) :
    ‖K v x y‖ ≤ 9 * |x * y| * exp (π * (x ^ 2 + y ^ 2) / 32) := by
  have hc : ‖rate v‖ * ‖B v‖ ≤ 9 :=
    (mul_le_mul h.norm_rate h.norm_B (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have he : (exponent v x y).re + |(phase v x y).im| ≤ π * (x ^ 2 + y ^ 2) / 32 := by
    linarith [h.exponent_le x y, h.phase_im_le x y]
  rw [K, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_mul, Complex.norm_exp]
  apply mul_le_mul (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) _ (by positivity)
    (by positivity)
  refine (mul_le_mul_of_nonneg_left (norm_csinc_le _) (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr he

end Near

section Damping

/-- The Gaussian absorbs the polynomial factor. The stronger constant 54
leaves slack in the single-corner budget of `2^7`. -/
theorem scalar_decay {ε L x y : ℝ} (hε : 2 ≤ ε) (hL : 0 ≤ L)
    (hxy : x ^ 2 + y ^ 2 ≤ 2 * L + 4) :
    9 * |x * y| * exp (π * (x ^ 2 + y ^ 2) / 32) * exp (-π * ε * L) ≤
      54 * exp (-π * L) := by
  have hprod : |x * y| ≤ 2 * exp L := by
    linarith [abs_product_le x y, add_one_le_exp L]
  have hbound : L + π * (x ^ 2 + y ^ 2) / 32 + -π * ε * L ≤ 1 + -π * L := by
    have h₁ := mul_le_mul_of_nonneg_left hxy pi_pos.le
    have h₂ := mul_le_mul_of_nonneg_right hε (show 0 ≤ π * L by positivity)
    have h₃ := mul_le_mul_of_nonneg_right pi_gt_three.le hL
    linarith [pi_lt_four]
  calc
    _ ≤ 9 * (2 * exp L) * exp (π * (x ^ 2 + y ^ 2) / 32) * exp (-π * ε * L) := by
      gcongr
    _ = 18 * exp (L + π * (x ^ 2 + y ^ 2) / 32 + -π * ε * L) := by
      rw [exp_add, exp_add]
      ring
    _ ≤ 18 * exp (1 + -π * L) := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr hbound) (by norm_num)
    _ ≤ 54 * exp (-π * L) := by
      rw [exp_add]
      linarith [mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos (-π * L)).le]

/-- The bound for a single damped kernel, valid on every closed disk
of the indicated radius centered at a real point in the unit interval. -/
theorem damped_bound {ε z₁ z₂ x y r : ℝ} {v : ℂ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Metric.closedBall (r : ℂ) radius) (hε : 2 ≤ ε)
    (hxy : x ^ 2 + y ^ 2 ≤ 2 * (z₁ ^ 2 + z₂ ^ 2) + 4) :
    ‖damped ε z₁ z₂ x y v‖ ≤ 2 ^ 7 * exp (-π * (z₁ ^ 2 + z₂ ^ 2)) := by
  have h := Near.of_mem hr hv
  rw [damped, norm_mul, Complex.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_right (h.norm_K_le x y) (exp_pos _).le).trans ?_
  exact (scalar_decay hε (by positivity) hxy).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le)

theorem analyticOnNhd_damped {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ε z₁ z₂ x y : ℝ) :
    AnalyticOnNhd ℂ (damped ε z₁ z₂ x y) (Metric.closedBall (r : ℂ) radius) :=
  fun _ hv => analyticAt_damped (Near.of_mem hr hv).den_ne _ _ _ _ _

theorem damped_real (ε z₁ z₂ x y r : ℝ) :
    damped ε z₁ z₂ x y r =
      ((Plackett.extendedK r x y * exp (-π * ε * (z₁ ^ 2 + z₂ ^ 2)) : ℝ) : ℂ) := by
  rw [damped, K_real, Complex.ofReal_mul]

end Damping

section Corners

/-- Each endpoint used in one coordinate of a rectangle satisfies this bound. -/
def Admissible (z x : ℝ) : Prop := x ^ 2 ≤ 2 * z ^ 2 + 2

theorem admissible_self (z : ℝ) : Admissible z z := by
  unfold Admissible
  nlinarith [sq_nonneg z]

theorem admissible_sub_one (z : ℝ) : Admissible z (z - 1) := by
  unfold Admissible
  nlinarith [sq_nonneg (z + 1)]

theorem admissible_half (z : ℝ) : Admissible z (z / 2) := by
  unfold Admissible
  nlinarith [sq_nonneg z]

theorem Admissible.pair {z₁ z₂ x y : ℝ} (hx : Admissible z₁ x) (hy : Admissible z₂ y) :
    x ^ 2 + y ^ 2 ≤ 2 * (z₁ ^ 2 + z₂ ^ 2) + 4 := by
  unfold Admissible at hx hy
  linarith

/-- One complex integrand using all four signed corners. -/
def corners (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) (v : ℂ) : ℂ :=
  (damped ε z₁ z₂ x₁ y₁ v - damped ε z₁ z₂ x₁ y₀ v) -
  (damped ε z₁ z₂ x₀ y₁ v - damped ε z₁ z₂ x₀ y₀ v)

/-- The real integrand to which interpolation is applied. -/
def realCorners (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) (v : ℝ) : ℝ :=
  Plackett.cornerKernel x₀ x₁ y₀ y₁ v * exp (-π * ε * (z₁ ^ 2 + z₂ ^ 2))

theorem corners_real (ε z₁ z₂ x₀ x₁ y₀ y₁ r : ℝ) :
    corners ε z₁ z₂ x₀ x₁ y₀ y₁ r = (realCorners ε z₁ z₂ x₀ x₁ y₀ y₁ r : ℂ) := by
  simp only [corners, damped_real, realCorners, Plackett.cornerKernel,
    sub_mul, Complex.ofReal_sub]

theorem integral_realCorners (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) :
    (∫ v in (0 : ℝ)..1, realCorners ε z₁ z₂ x₀ x₁ y₀ y₁ v) =
      (Plackett.Φ x₁ - Plackett.Φ x₀) * (Plackett.Φ y₁ - Plackett.Φ y₀) *
        exp (-π * ε * (z₁ ^ 2 + z₂ ^ 2)) := by
  unfold realCorners
  rw [intervalIntegral.integral_mul_const, Plackett.pair_differences]

theorem analyticAt_corners {v : ℂ} (h : 1 + v ^ 2 ≠ 0) (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) :
    AnalyticAt ℂ (corners ε z₁ z₂ x₀ x₁ y₀ y₁) v := by
  have ha := analyticAt_damped h ε z₁ z₂
  exact ((ha x₁ y₁).fun_sub (ha x₁ y₀)).fun_sub ((ha x₀ y₁).fun_sub (ha x₀ y₀))

theorem analyticOnNhd_corners {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) :
    AnalyticOnNhd ℂ (corners ε z₁ z₂ x₀ x₁ y₀ y₁) (Metric.closedBall (r : ℂ) radius) :=
  fun _ hv => analyticAt_corners (Near.of_mem hr hv).den_ne _ _ _ _ _ _ _

theorem corners_bound {ε z₁ z₂ x₀ x₁ y₀ y₁ r : ℝ} {v : ℂ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hv : v ∈ Metric.closedBall (r : ℂ) radius)
    (hε : 2 ≤ ε) (hx₀ : Admissible z₁ x₀) (hx₁ : Admissible z₁ x₁)
    (hy₀ : Admissible z₂ y₀) (hy₁ : Admissible z₂ y₁) :
    ‖corners ε z₁ z₂ x₀ x₁ y₀ y₁ v‖ ≤ 2 ^ 12 * exp (-π * (z₁ ^ 2 + z₂ ^ 2)) := by
  unfold corners
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
  have h (x y : ℝ) (hx : Admissible z₁ x) (hy : Admissible z₂ y) :=
    damped_bound hr hv hε (hx.pair hy)
  refine (add_le_add (add_le_add (h x₁ y₁ hx₁ hy₁) (h x₁ y₀ hx₁ hy₀))
    (add_le_add (h x₀ y₁ hx₀ hy₁) (h x₀ y₀ hx₀ hy₀))).trans ?_
  linarith [exp_pos (-π * (z₁ ^ 2 + z₂ ^ 2))]

end Corners

section Cauchy

/-- Cauchy's estimate applies on the entire closed disk for every real center. -/
theorem corners_cauchy {ε z₁ z₂ x₀ x₁ y₀ y₁ r : ℝ} (n : ℕ)
    (hr : r ∈ Icc (0 : ℝ) 1) (hε : 2 ≤ ε)
    (hx₀ : Admissible z₁ x₀) (hx₁ : Admissible z₁ x₁)
    (hy₀ : Admissible z₂ y₀) (hy₁ : Admissible z₂ y₁) :
    ‖iteratedDeriv n (corners ε z₁ z₂ x₀ x₁ y₀ y₁) (r : ℂ)‖ ≤
      (n.factorial : ℝ) * (2 ^ 12 * exp (-π * (z₁ ^ 2 + z₂ ^ 2))) / radius ^ n := by
  have ha := analyticOnNhd_corners hr ε z₁ z₂ x₀ x₁ y₀ y₁
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n radius_pos
    (ha.differentiableOn.diffContOnCl_ball (Set.Subset.refl _))
    (fun _ hv => corners_bound hr (Metric.sphere_subset_closedBall hv) hε hx₀ hx₁ hy₀ hy₁)

private theorem analyticAt_real_corners (ε z₁ z₂ x₀ x₁ y₀ y₁ r : ℝ) :
    AnalyticAt ℂ (corners ε z₁ z₂ x₀ x₁ y₀ y₁) (r : ℂ) := by
  apply analyticAt_corners
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.ofReal_ne_zero]
  positivity

private theorem real_restriction (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) :
    realCorners ε z₁ z₂ x₀ x₁ y₀ y₁ =
      fun r : ℝ => (corners ε z₁ z₂ x₀ x₁ y₀ y₁ (r : ℂ)).re := by
  funext r
  rw [corners_real, Complex.ofReal_re]

theorem contDiff_realCorners (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (realCorners ε z₁ z₂ x₀ x₁ y₀ y₁) := by
  rw [real_restriction, contDiff_iff_contDiffAt]
  intro r
  have ha := analyticAt_real_corners ε z₁ z₂ x₀ x₁ y₀ y₁ r
  have hc : ContDiffAt ℝ n (corners ε z₁ z₂ x₀ x₁ y₀ y₁) (r : ℂ) :=
    (ha.contDiffAt (n := n)).restrict_scalars ℝ
  exact Complex.reCLM.contDiff.contDiffAt.comp r
    (hc.comp r Complex.ofRealCLM.contDiff.contDiffAt)

private theorem iterated_real {f : ℂ → ℂ} (ha : ∀ r : ℝ, AnalyticAt ℂ f (r : ℂ)) (n : ℕ) :
    iteratedDeriv n (fun r : ℝ => (f r).re) = fun r : ℝ => (iteratedDeriv n f (r : ℂ)).re := by
  have hall (k : ℕ) (r : ℝ) : AnalyticAt ℂ (iteratedDeriv k f) (r : ℂ) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using ha r
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  induction n with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext r
    exact (hall n r).differentiableAt.hasDerivAt.real_of_complex.deriv

/-- Derivative estimate for the real four-corner function on the integration interval. -/
theorem realCorners_cauchy {ε z₁ z₂ x₀ x₁ y₀ y₁ r : ℝ} (n : ℕ)
    (hr : r ∈ Icc (0 : ℝ) 1) (hε : 2 ≤ ε)
    (hx₀ : Admissible z₁ x₀) (hx₁ : Admissible z₁ x₁)
    (hy₀ : Admissible z₂ y₀) (hy₁ : Admissible z₂ y₁) :
    |iteratedDeriv n (realCorners ε z₁ z₂ x₀ x₁ y₀ y₁) r| ≤
      (n.factorial : ℝ) * (2 ^ 12 * exp (-π * (z₁ ^ 2 + z₂ ^ 2))) / radius ^ n := by
  rw [real_restriction, iterated_real (analyticAt_real_corners ε z₁ z₂ x₀ x₁ y₀ y₁)]
  exact (Complex.abs_re_le_norm _).trans (corners_cauchy n hr hε hx₀ hx₁ hy₀ hy₁)

end Cauchy

section Interpolation

open Polynomial

variable {n : ℕ}

/-- Repeated Rolle on consecutive pairs of distinct ordered zeros. -/
private theorem repeated_rolle {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (u : Fin (n + 1) → ℝ) (hmono : StrictMono u)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hz : ∀ i, f (u i) = 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, iteratedDeriv n f t = 0 := by
  induction n generalizing f with
  | zero => exact ⟨u 0, hu 0, by simpa only [iteratedDeriv_zero] using hz 0⟩
  | succ n ih =>
    have hr (i : Fin (n + 1)) : ∃ t ∈ Ioo (u i.castSucc) (u i.succ), deriv f t = 0 :=
      exists_deriv_eq_zero (hmono Fin.castSucc_lt_succ) hf.continuous.continuousOn
        ((hz _).trans (hz _).symm)
    choose v hv hd using hr
    have hmono' : StrictMono v := by
      intro i j hij
      have hm : i.succ ≤ j.castSucc := hij
      exact (hv i).2.trans_le ((hmono.monotone hm).trans (hv j).1.le)
    have hv' (i : Fin (n + 1)) : v i ∈ Icc (0 : ℝ) 1 :=
      ⟨(hu _).1.trans (hv i).1.le, (hv i).2.le.trans (hu _).2⟩
    rw [iteratedDeriv_succ']
    exact ih hf.deriv' v hmono' hv' hd

private theorem polynomial_smooth (P : ℝ[X]) (n : ℕ) :
    ContDiff ℝ n (fun x => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [eval_add]; exact hP.add hQ
  | monomial i a => simp only [eval_monomial]; fun_prop

private theorem polynomial_iterated (P : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun x => P.eval x) =
      fun x => (Polynomial.derivative^[n] P).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [Function.iterate_succ_apply', Polynomial.deriv]

private theorem iterated_add (P Q : ℝ[X]) (n : ℕ) :
    Polynomial.derivative^[n] (P + Q) =
      Polynomial.derivative^[n] P + Polynomial.derivative^[n] Q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private theorem nodal_iterated (x : Fin n → ℝ) :
    Polynomial.derivative^[n] (Lagrange.nodal Finset.univ x) = C (n.factorial : ℝ) := by
  let W := Lagrange.nodal Finset.univ x
  have hd : W.natDegree = n := by simp [W, Lagrange.natDegree_nodal]
  have hm : W.Monic := Polynomial.monic_prod_X_sub_C x Finset.univ
  have hc : W.coeff n = 1 := hd ▸ hm.coeff_natDegree
  change Polynomial.derivative^[n] W = _
  ext i
  rw [coeff_iterate_derivative]
  by_cases hi : i = 0
  · subst i
    simp [hc, Nat.descFactorial_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < i + n), smul_zero]
    simp [hi]

private theorem interpolation_remainder {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hu : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hne : ∀ i, r ≠ x i) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      f r - (Lagrange.interpolate Finset.univ x (f ∘ x)).eval r =
        iteratedDeriv n f t / (n.factorial : ℝ) * ∏ i, (r - x i) := by
  let P := Lagrange.interpolate Finset.univ x (f ∘ x)
  let W := Lagrange.nodal Finset.univ x
  let a := (f r - P.eval r) / W.eval r
  let Q := P + C a * W
  have hw : W.eval r ≠ 0 := Lagrange.eval_nodal_not_at_node (fun i _ => hne i)
  have hcoeff : a * W.eval r = f r - P.eval r := div_mul_cancel₀ _ hw
  let E := fun z => f z - Q.eval z
  let S := insert r (Finset.univ.image x)
  have hcard : S.card = n + 1 := by
    have hmem : r ∉ Finset.univ.image x := by
      intro h
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
      exact hne i he.symm
    rw [Finset.card_insert_of_notMem hmem, Finset.card_image_of_injective _ hx,
      Finset.card_univ, Fintype.card_fin]
  have hz (z : ℝ) (hz : z ∈ S) : z ∈ Icc (0 : ℝ) 1 ∧ E z = 0 := by
    rcases Finset.mem_insert.mp hz with rfl | h
    · refine ⟨hr, ?_⟩
      unfold E Q
      rw [eval_add, eval_mul, eval_C, hcoeff]
      ring
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      refine ⟨hu i, ?_⟩
      unfold E Q P W
      rw [eval_add, eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ _),
        Lagrange.eval_interpolate_at_node _ hx.injOn (Finset.mem_univ _)]
      simp
  obtain ⟨t, ht, he⟩ := repeated_rolle (f := E) (hf.sub (polynomial_smooth Q n))
    (S.orderEmbOfFin hcard) (S.orderEmbOfFin hcard).strictMono
    (fun i => (hz _ (S.orderEmbOfFin_mem hcard i)).1)
    (fun i => (hz _ (S.orderEmbOfFin_mem hcard i)).2)
  have hdeg : P.degree < n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) (f ∘ x) hx.injOn
  have hQ : Polynomial.derivative^[n] Q = C a * C (n.factorial : ℝ) := by
    unfold Q W
    rw [iterated_add, iterate_derivative_eq_zero_of_degree_lt hdeg, zero_add,
      iterate_derivative_C_mul, nodal_iterated]
  unfold E at he
  rw [iteratedDeriv_fun_sub hf.contDiffAt (polynomial_smooth Q n).contDiffAt,
    polynomial_iterated, hQ] at he
  simp only [eval_mul, eval_C, sub_eq_zero] at he
  refine ⟨t, ht, ?_⟩
  rw [he, mul_div_cancel_right₀ _ (by positivity : (n.factorial : ℝ) ≠ 0),
    ← Lagrange.eval_nodal (s := Finset.univ) (v := x) (x := r)]
  exact hcoeff.symm

/-- Real interpolation at arbitrary distinct nodes inside the unit interval.
The evaluation point may coincide with a node. -/
theorem interpolation_error {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hu : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    {M R D : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (hD : 0 ≤ D) (hdist : ∀ i, |r - x i| ≤ D)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv n f t| ≤ (n.factorial : ℝ) * M / R ^ n) :
    |f r - (Lagrange.interpolate Finset.univ x (f ∘ x)).eval r| ≤ M * (D / R) ^ n := by
  by_cases hn : ∃ i, r = x i
  · obtain ⟨i, rfl⟩ := hn
    rw [Lagrange.eval_interpolate_at_node _ hx.injOn (Finset.mem_univ _),
      Function.comp_apply, sub_self, abs_zero]
    positivity
  push Not at hn
  obtain ⟨t, ht, he⟩ := interpolation_remainder hf hx hu hr hn
  rw [he, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n.factorial),
    Finset.abs_prod]
  have hprod : (∏ i, |r - x i|) ≤ D ^ n := by
    refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hdist i)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_mul (div_le_div_of_nonneg_right (hb t ht) (by positivity)) hprod
    (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans_eq ?_
  rw [div_pow]
  field_simp

end Interpolation

section Quadrature

open Polynomial

/-- The endpoints of the equal subintervals. -/
def endpoint (N k : ℕ) : ℝ := (k : ℝ) / N

/-- Node `i` is the midpoint of the `i`-th small interval in panel `k`. -/
def nodes (N n k : ℕ) (i : Fin n) : ℝ :=
  ((k : ℝ) + ((i.val : ℝ) + 1 / 2) / n) / N

/-- The weight is the exact integral of the corresponding Lagrange basis polynomial. -/
def nodeWeight (N n k : ℕ) (i : Fin n) : ℝ :=
  ∫ t in endpoint N k..endpoint N (k + 1),
    (Lagrange.basis Finset.univ (nodes N n k) i).eval t

/-- The same weights and real abscissas are used for all four corners. -/
def quadrature (N n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, ∑ i : Fin n, nodeWeight N n k i * f (nodes N n k i)

variable {N n k : ℕ}

theorem nodes_strictMono (hN : 0 < N) (n k : ℕ) : StrictMono (nodes N n k) := by
  intro i j hij
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  unfold nodes
  apply (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < N)).mpr
  apply add_lt_add_right
  apply (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n)).mpr
  exact add_lt_add_left (by exact_mod_cast (show i.val < j.val from hij)) _

theorem nodes_mem (hN : 0 < N) (k : ℕ) (i : Fin n) :
    nodes N n k i ∈ Icc (endpoint N k) (endpoint N (k + 1)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  unfold nodes endpoint
  rw [Set.mem_Icc, div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < N),
    div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < N), Nat.cast_add, Nat.cast_one]
  refine ⟨le_add_of_nonneg_right (by positivity), add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
  linarith

theorem endpoint_sub (N k : ℕ) : endpoint N (k + 1) - endpoint N k = 1 / N := by
  unfold endpoint
  rw [Nat.cast_add, Nat.cast_one, ← sub_div]
  ring

theorem panel_subset (hk : k < N) : Icc (endpoint N k) (endpoint N (k + 1)) ⊆
    Icc (0 : ℝ) 1 := by
  have hN : 0 < N := Nat.zero_lt_of_lt hk
  apply Set.Icc_subset_Icc
  · unfold endpoint
    positivity
  · rw [endpoint, div_le_iff₀ (by positivity : (0 : ℝ) < N), one_mul]
    exact_mod_cast hk

private theorem integral_interpolate (N n k : ℕ) (f : ℝ → ℝ) :
    (∫ t in endpoint N k..endpoint N (k + 1),
      (Lagrange.interpolate Finset.univ (nodes N n k) (f ∘ nodes N n k)).eval t) =
    ∑ i : Fin n, nodeWeight N n k i * f (nodes N n k i) := by
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, Function.comp_apply]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul, nodeWeight, mul_comm]
  · intro i _
    exact (continuous_const.mul (polynomial_smooth _ 0).continuous).intervalIntegrable _ _

private theorem panel_error {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (hk : k < N)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv n f t| ≤ (n.factorial : ℝ) * M / R ^ n) :
    |(∫ t in endpoint N k..endpoint N (k + 1), f t) -
      ∑ i : Fin n, nodeWeight N n k i * f (nodes N n k i)| ≤
        M * (1 / N / R) ^ n * (1 / N) := by
  let P := Lagrange.interpolate Finset.univ (nodes N n k) (f ∘ nodes N n k)
  have hN : 0 < N := Nat.zero_lt_of_lt hk
  have he : endpoint N k ≤ endpoint N (k + 1) := by
    rw [← sub_nonneg, endpoint_sub]
    positivity
  have hdist (t : ℝ) (ht : t ∈ Icc (endpoint N k) (endpoint N (k + 1))) (i : Fin n) :
      |t - nodes N n k i| ≤ 1 / N := by
    have hi := nodes_mem hN k i
    rw [← endpoint_sub N k, abs_le]
    constructor <;> linarith [hi.1, hi.2, ht.1, ht.2]
  have herr (t : ℝ) (ht : t ∈ uIoc (endpoint N k) (endpoint N (k + 1))) :
      ‖f t - P.eval t‖ ≤ M * (1 / N / R) ^ n := by
    rw [uIoc_of_le he] at ht
    have ht' := Set.Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs]
    exact interpolation_error hf (nodes_strictMono hN n k).injective
      (fun i => panel_subset hk (nodes_mem hN k i)) (panel_subset hk ht')
      hM hR (by positivity) (hdist t ht') hb
  rw [← integral_interpolate, ← intervalIntegral.integral_sub
    (hf.continuous.intervalIntegrable _ _) ((polynomial_smooth P 0).continuous.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const herr
  rw [abs_of_nonneg (sub_nonneg.mpr he), endpoint_sub] at hbnd
  exact hbnd

/-- Summing the panel widths removes the apparent factor of `N`. -/
theorem quadrature_error {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (hN : 0 < N)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv n f t| ≤ (n.factorial : ℝ) * M / R ^ n) :
    |(∫ t in (0 : ℝ)..1, f t) - quadrature N n f| ≤ M * (1 / N / R) ^ n := by
  have he := intervalIntegral.sum_integral_adjacent_intervals (a := endpoint N) (n := N)
    (μ := MeasureTheory.volume) (fun k _ => hf.continuous.intervalIntegrable _ _)
  have h0 : endpoint N 0 = 0 := by simp [endpoint]
  have h1 : endpoint N N = 1 := by simp [endpoint, hN.ne']
  rw [h0, h1] at he
  rw [← he, quadrature, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k hk =>
    panel_error hf (Finset.mem_range.mp hk) hM hR hb).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

end Quadrature

section PairRule

variable {n N k : ℕ}

/-- The abscissas are positive rationals whenever there is at least one
node in the panel. In particular a node never samples the removable point. -/
def rationalNode (N n k : ℕ) (i : Fin n) : ℚ :=
  ((k : ℚ) + ((i.val : ℚ) + 1 / 2) / n) / N

theorem rationalNode_cast (N n k : ℕ) (i : Fin n) :
    (rationalNode N n k i : ℝ) = nodes N n k i := by
  simp [rationalNode, nodes]

theorem nodes_pos (hN : 0 < N) (k : ℕ) (i : Fin n) : 0 < nodes N n k i := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  unfold nodes
  positivity

/-- The paired rule uses exactly `2^14` panels, with the same `n`-point
midpoint interpolation rule in each. -/
def pairedRule (n : ℕ) (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) : ℝ :=
  quadrature (2 ^ 14) n (realCorners ε z₁ z₂ x₀ x₁ y₀ y₁)

/-- The full paired quadrature error `2^(12-2n) exp(-π(z₁²+z₂²))`.
The factor with a negative exponent is written as a positive integer power of one quarter. -/
theorem pair_quadrature (n : ℕ) {ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ}
    (hε : 2 ≤ ε) (hx₀ : Admissible z₁ x₀) (hx₁ : Admissible z₁ x₁)
    (hy₀ : Admissible z₂ y₀) (hy₁ : Admissible z₂ y₁) :
    |(Plackett.Φ x₁ - Plackett.Φ x₀) * (Plackett.Φ y₁ - Plackett.Φ y₀) *
        exp (-π * ε * (z₁ ^ 2 + z₂ ^ 2)) - pairedRule n ε z₁ z₂ x₀ x₁ y₀ y₁| ≤
      2 ^ 12 * (1 / 4 : ℝ) ^ n * exp (-π * (z₁ ^ 2 + z₂ ^ 2)) := by
  let M := 2 ^ 12 * exp (-π * (z₁ ^ 2 + z₂ ^ 2))
  have h := quadrature_error (n := n) (M := M) (N := 2 ^ 14)
    (contDiff_realCorners ε z₁ z₂ x₀ x₁ y₀ y₁ _) (by positivity)
    (by unfold M; positivity) radius_pos
    (fun _ ht => realCorners_cauchy n ht hε hx₀ hx₁ hy₀ hy₁)
  have hstep : 1 / (((2 ^ 14 : ℕ) : ℝ)) / radius = 1 / 4 := by norm_num [radius]
  rw [hstep, integral_realCorners] at h
  refine h.trans_eq ?_
  unfold M
  ring

end PairRule

end DLog.PairKernel
