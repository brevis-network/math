import DLog.Elementary
import DLog.Polyspace.ModularIntegral

/-!
# Taylor integration and accumulation on a dyadic grid

We bound the truncation error for a complex exponential on the closed
left half-plane. The input to the symbolic face recursion is a quadratic
scaled by a rational approximation to π. We compare the output with the
Lebesgue integral on the unit cube and track the errors of the coefficient
and final grid rounding. All tolerances are absolute complex errors.

The central theorem is response_refines. Given rational data for at most
2^(8ℓ) retained points with the stated geometric bounds, it turns a bound
on the omitted lattice tail into the tolerance for the continuous prefix
solver. The Taylor error and coefficient errors are proved here. The code
uses ModularIntegral.computeTaylor with internal elimination, denominator
selection and binary shifts. Constructing a valid family of points and accounting for the
bit cost of linear algebra are outside this module.
-/

namespace DLog.IntegralError

open Finset MeasureTheory DLog.Precision DLog.RationalInput

variable {N b ℓ : ℕ}

noncomputable section

def partialExp (N : ℕ) (z : ℂ) := ∑ j ∈ range (N+1), z ^ j / j.factorial

private theorem dPartial (z : ℂ) (N : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ =>
      Complex.exp ((1 - (s : ℂ)) * z) * partialExp N (s * z))
      (-(Complex.exp ((1 - (t : ℂ)) * z) * z * (t * z)^N / N.factorial)) t := by
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
  have he := ((hc.const_sub (1 : ℂ)).mul_const z).cexp
  induction N with
  | zero => simpa [partialExp] using he
  | succ N ih =>
    simp only [partialExp, sum_range_succ (n := N+1), mul_add] at *
    have hf := ih.add (he.mul (((hc.mul_const z).pow (N+1)).div_const (↑(N+1).factorial : ℂ)))
    convert hf using 1 <;> try rfl
    simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hp : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    field_simp
    ring

private theorem partial_zero (N : ℕ) : partialExp N 0 = 1 := by
  induction N with
  | zero => simp [partialExp]
  | succ N ih =>
    unfold partialExp at *
    rw [sum_range_succ, ih, zero_pow (by omega : N + 1 ≠ 0), zero_div, add_zero]

/-- Exact integral remainder on the segment from zero to z. -/
theorem remainder (z : ℂ) (N : ℕ) :
    partialExp N z - Complex.exp z =
      ∫ t in (0 : ℝ)..1,
        -(Complex.exp ((1 - (t : ℂ)) * z) * z * (t * z)^N / N.factorial) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => dPartial z N t) (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
  simpa [partial_zero] using h.symm

/-- Left half-plane truncation with no exponential loss in the argument. -/
theorem remainder_bound {z : ℂ} (hz : z.re ≤ 0) (N : ℕ) :
    ‖Complex.exp z - partialExp N z‖ ≤ ‖z‖^(N+1) / (N+1).factorial := by
  rw [norm_sub_rev, remainder]
  let g := fun t : ℝ => ‖z‖^(N+1) / N.factorial * t^N
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le (g := g) zero_le_one
    ?_ (Continuous.intervalIntegrable (by unfold g; fun_prop) _ _)) ?_
  · refine Filter.Eventually.of_forall fun t ht => ?_
    have he : ‖Complex.exp ((1 - (t : ℂ)) * z)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simpa [Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hz
    rw [norm_neg, norm_div, norm_mul, norm_mul, norm_pow, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1, Complex.norm_natCast]
    apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (norm_nonneg z))
        (pow_nonneg (mul_nonneg ht.1.le (norm_nonneg _)) _)) (Nat.cast_nonneg _))
    unfold g
    rw [mul_pow, pow_succ]
    exact le_of_eq (by ring)
  · unfold g
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, one_pow, zero_pow (by omega : N + 1 ≠ 0)]
    exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

/-- A bound valid for every nonnegative x. We apply the termwise bound
for the real exponential at the integer n and use exp(1) < 3. -/
theorem factorial_bound {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (k : ℕ)
    (hk : 3 * (2 : ℝ)^k * x ≤ n) :
    x^n / n.factorial ≤ eps (k*n) := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (3 * (2 : ℝ)^k)^n)).mp
  rw [← mul_div_assoc, ← mul_pow]
  calc
    _ ≤ (n : ℝ)^n / n.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk _) (by positivity)
    _ ≤ Real.exp n := Real.pow_div_factorial_le_exp _ (by positivity) n
    _ = Real.exp 1 ^ n := by simpa only [mul_one] using Real.exp_nat_mul 1 n
    _ ≤ 3 ^ n := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    _ = _ := by
      rw [mul_pow, mul_assoc, ← pow_mul, scale_eps (k := 0) (add_zero _).symm]
      simp [eps]

/-- The adaptive stopping test can use any upper bound for the norm
on the current cube. Here N is the degree and H bounds the unscaled input. -/
theorem adaptive_truncation {z : ℂ} {r H : ℝ} (hz : z.re ≤ 0)
    (hr : 0 ≤ r) (hr' : r ≤ 4) (hH : ‖z‖ ≤ H) (hN : 24 * H ≤ (N : ℝ) + 1) :
    ‖Complex.exp (r*z) - partialExp N (r*z)‖ ≤ eps (N+1) := by
  refine (remainder_bound (z := r*z) ?_ N).trans ?_
  · rw [Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hr hz
  have h := mul_le_mul hr' hH (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  simpa only [one_mul] using factorial_bound (norm_nonneg (r*z)) (N+1) 1 (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    push_cast
    linarith)

/-- The conservative degree in the uniform proof also gives the
stronger two bits per degree bound. -/
theorem uniform_truncation {z : ℂ} {r : ℝ} (hz : z.re ≤ 0)
    (hr : 0 ≤ r) (hr' : r ≤ 4) (hH : ‖z‖ ≤ 16384 * ℓ) (hN : N = 2^20 * ℓ) :
    ‖Complex.exp (r*z) - partialExp N (r*z)‖ ≤
      (65536 * (ℓ : ℝ))^(N+1) / (N+1).factorial ∧
      (65536 * (ℓ : ℝ))^(N+1) / (N+1).factorial < eps (2*N) := by
  constructor
  · refine (remainder_bound (z := r*z) ?_ N).trans ?_
    · rw [Complex.re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hr hz
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    linarith [mul_le_mul hr' hH (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)]
  · apply lt_of_le_of_lt _ (eps_strict (show 2*N < 2*(N+1) by omega))
    refine factorial_bound (by positivity) (N+1) 2 ?_
    rw [hN]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ℓ]

/-- A π approximation needs an extra 16ℓ bits to cover multiplication
by a quadratic of size at most 16384ℓ. -/
theorem argument_error {z : ℂ} {r : ℝ} (hℓ : 0 < ℓ)
    (hz : z.re ≤ 0) (hH : ‖z‖ ≤ 16384 * ℓ)
    (hr : |r - Real.pi| ≤ eps (256*ℓ)) :
    ‖Complex.exp (Real.pi*z) - Complex.exp (r*z)‖ < eps (240*ℓ) := by
  have hn : ‖z‖ < (2 : ℝ)^(15*ℓ) := by
    refine hH.trans_lt ?_
    have hu : (ℓ : ℝ) < 2^ℓ := by exact_mod_cast Nat.lt_two_pow_self
    calc
      _ < 16384 * (2 : ℝ)^ℓ := mul_lt_mul_of_pos_left hu (by norm_num)
      _ = (2 : ℝ)^(14+ℓ) := by rw [pow_add]; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hd : ‖(r : ℂ)*z - (Real.pi : ℂ)*z‖ < eps (241*ℓ) := by
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact ((mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hn (eps_pos _))).trans_eq (scale_eps (by omega))
  have he : ‖Complex.exp (Real.pi*z)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hz
  rw [norm_sub_rev]
  refine (Complex.locally_lipschitz_exp zero_le_one le_rfl _ _
    (hd.trans_le (eps_le_one _))).trans_lt ?_
  rw [one_add_one_eq_two]
  refine ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg _)).trans_lt ?_)
  rw [mul_one]
  exact (mul_lt_mul_of_pos_left hd (by norm_num : (0 : ℝ) < 2)).trans_le
    (by simpa only [pow_one] using scale_eps_le (i := 1) (j := 241*ℓ) (k := 240*ℓ) (by omega))

/-- Two distinct constraints bound the degree. The first controls the
local argument. The second controls absolute accuracy for the final sum. -/
def Degree (ℓ N : ℕ) (H : ℝ) : Prop := 24*H ≤ (N : ℝ) + 1 ∧ 256*ℓ ≤ N+1

theorem uniform_degree (ℓ : ℕ) : Degree ℓ (2^20*ℓ) (16384 * ℓ) := by
  constructor
  · push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  · omega

/-- Bounds for the Taylor value, including the size used to recover its
exact integral from one modular result. -/
theorem pointwise {z : ℂ} {r H : ℝ} (hℓ : 0 < ℓ)
    (hz : z.re ≤ 0) (hH : ‖z‖ ≤ 16384 * ℓ) (hh : ‖z‖ ≤ H)
    (hr : 0 ≤ r) (hr' : r ≤ 4) (he : |r - Real.pi| ≤ eps (256*ℓ))
    (hd : Degree ℓ N H) :
    ‖partialExp N (r*z)‖ ≤ 2 ∧
    ‖Complex.exp (Real.pi*z) - partialExp N (r*z)‖ ≤ eps (240*ℓ) + eps (256*ℓ) := by
  have ht := (adaptive_truncation hz hr hr' hh hd.1).trans (eps_anti hd.2)
  refine ⟨approx_unit_le_two ?_ ht (eps_le_one _), ?_⟩
  · rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hr hz
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (argument_error hℓ hz hH he).le ht)

section Cube

variable {ι : Type*} [Fintype ι]

/-- Integration against the usual Lebesgue measure on the unit cube
preserves a pointwise absolute error bound, also in dimension zero. -/
theorem cube_norm {f : (ι → ℝ) → ℂ} {B : ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, ‖f x‖ ≤ B) :
    ‖∫ x in Set.Icc (0 : ι → ℝ) 1, f x‖ ≤ B := by
  have hv : volume (Set.Icc (0 : ι → ℝ) 1) = 1 := by simp [Real.volume_Icc_pi]
  have hf : volume (Set.Icc (0 : ι → ℝ) 1) < ⊤ := by rw [hv]; simp
  simpa only [measureReal_def, hv, ENNReal.toReal_one, mul_one] using
    norm_setIntegral_le_of_norm_le_const hf h

def integral (q : (ι → ℝ) → ℂ) : ℂ :=
  ∫ x in Set.Icc (0 : ι → ℝ) 1, Complex.exp (Real.pi * q x)

def truncated (N : ℕ) (r : ℝ) (q : (ι → ℝ) → ℂ) : ℂ :=
  ∫ x in Set.Icc (0 : ι → ℝ) 1, partialExp N (r * q x)

/-- The geometric estimates required from the chosen rectangle and reference point. -/
structure Bounds (ℓ : ℕ) (H : ℝ) (q : (ι → ℝ) → ℂ) : Prop where
  re : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, (q x).re ≤ 0
  global : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, ‖q x‖ ≤ 16384 * ℓ
  height : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, ‖q x‖ ≤ H

theorem integral_bound {q : (ι → ℝ) → ℂ} {H : ℝ} (hq : Bounds ℓ H q) :
    ‖integral q‖ ≤ 1 := by
  apply cube_norm
  intro x hx
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.re_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (hq.re x hx)

theorem integral_error {q : (ι → ℝ) → ℂ} {r H : ℝ} (hℓ : 0 < ℓ)
    (hc : Continuous q) (hq : Bounds ℓ H q)
    (hr : 0 ≤ r) (hr' : r ≤ 4) (he : |r - Real.pi| ≤ eps (256*ℓ))
    (hd : Degree ℓ N H) :
    ‖truncated N r q‖ ≤ 2 ∧
    ‖integral q - truncated N r q‖ ≤ eps (240*ℓ) + eps (256*ℓ) := by
  have ht (x) (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) :=
    pointwise hℓ (hq.re x hx) (hq.global x hx) (hq.height x hx) hr hr' he hd
  refine ⟨cube_norm (fun x hx => (ht x hx).1), ?_⟩
  have h₁ : Continuous fun x => Complex.exp (Real.pi * q x) := by fun_prop
  have h₂ : Continuous fun x => partialExp N (r * q x) := by unfold partialExp; fun_prop
  rw [integral, truncated, ← integral_sub h₁.integrableOn_Icc h₂.integrableOn_Icc]
  exact cube_norm (fun x hx => (ht x hx).2)

variable {K : Type*} [Field K] [CharZero K] [DecidableEq ι]

/-- Evaluation of the unscaled quadratic under a complex embedding. -/
def quadratic (φ : K →+* ℂ) (A : Matrix ι ι K) (u : ι → K) (c : K)
    (x : ι → ℝ) : ℂ :=
  (∑ i, (x i : ℂ) * ∑ k, φ (A i k) * (x k : ℂ)) + (∑ i, φ (u i) * (x i : ℂ)) + φ c

omit [Fintype ι] [CharZero K] [DecidableEq ι] in
private theorem scale_symm (r : ℚ) {A : Matrix ι ι K} (hA : A.IsSymm) :
    ((r : K) • A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_smul, hA.eq]

/-- Sum of all root moments in the bounded face recursion. The same
rational multiplier is used for all coefficients of the quadratic. -/
def faceTotal (N : ℕ) (r : ℚ) (A : Matrix ι ι K) (hA : A.IsSymm)
    (u : ι → K) (c : K) : K :=
  ∑ j ∈ range (N+1), FaceMoments.reduce (N + Fintype.card ι) (2*Fintype.card ι + N + 1)
    ((r : K) • A) (scale_symm r hA) ((r : K) • u) ((r : K)*c) j

omit [CharZero K] [DecidableEq ι] in
theorem scaled_quadratic (φ : K →+* ℂ) (r : ℚ) (A : Matrix ι ι K)
    (u : ι → K) (c : K) (x : ι → ℝ) :
    quadratic φ ((r : K) • A) ((r : K) • u) ((r : K)*c) x =
      ((r : ℝ) : ℂ) * quadratic φ A u c x := by
  simp only [quadratic, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    map_mul, map_ratCast, Complex.ofReal_ratCast, mul_add, mul_sum]
  congr 2
  · refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    ring
  · refine sum_congr rfl fun j _ => ?_
    ring

theorem faceTotal_eq (φ : K →+* ℂ) (N : ℕ) (r : ℚ) (A : Matrix ι ι K)
    (hA : A.IsSymm) (u : ι → K) (c : K) :
    φ (faceTotal N r A hA u c) = truncated N r (quadratic φ A u c) := by
  rw [faceTotal, FaceMoments.reduce_integral, truncated]
  congr 1
  funext x
  rw [← scaled_quadratic]
  rfl

end Cube

/-- Nearest-integer grid codes, with real codes for specifications and
rational codes for actual products of rational pairs. -/
def code (n : ℕ) (z : ℂ) : ℤ × ℤ :=
  (round (z.re * 2^n), round (z.im * 2^n))

end

def rationalCode (n : ℕ) (z : ℚ × ℚ) : ℤ × ℤ :=
  (round (z.1 * 2^n), round (z.2 * 2^n))

def rationals (n : ℕ) (a : ℤ × ℤ) : ℚ × ℚ :=
  ((a.1 : ℚ) / 2^n, (a.2 : ℚ) / 2^n)

def roundPair (n : ℕ) (z : ℚ × ℚ) : ℚ × ℚ := rationals n (rationalCode n z)

noncomputable section

def unpack (n : ℕ) (a : ℤ × ℤ) : ℂ := decode n a.1 a.2

theorem code_value (n : ℕ) (z : ℚ × ℚ) :
    code n (value z) = rationalCode n z := by
  simp only [code, rationalCode, value, ← Rat.round_cast (α := ℝ) (z.1 * 2^n),
    ← Rat.round_cast (α := ℝ) (z.2 * 2^n), Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]

theorem unpack_eq (n : ℕ) (a : ℤ × ℤ) : value (rationals n a) = unpack n a := by
  apply Complex.ext <;> simp only [rationals, value, unpack, decode, Complex.add_re,
    Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, zero_add, add_zero, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]

theorem roundPair_eq (n : ℕ) (z : ℚ × ℚ) :
    value (roundPair n z) = unpack n (code n (value z)) := by
  rw [roundPair, unpack_eq, code_value]

theorem component_bound (x : ℝ) (n : ℕ) :
    |x - (round (x * (2 : ℝ)^n) : ℝ) / (2 : ℝ)^n| ≤ eps n / 2 := by
  have hp : (0 : ℝ) < 2^n := by positivity
  calc
    _ = |x * 2^n - (round (x * 2^n) : ℝ)| / 2^n := by
      rw [show x - (round (x * 2^n) : ℝ) / 2^n =
          (x * 2^n - (round (x * 2^n) : ℝ)) / 2^n by
        rw [sub_div, mul_div_cancel_right₀ _ hp.ne'], abs_div, abs_of_pos hp]
    _ ≤ (1/2) / 2^n := div_le_div_of_nonneg_right (abs_sub_round _) hp.le
    _ = _ := by rw [eps, one_div_pow]; ring

/-- Two component errors of half a grid unit cost at most one unit in
complex norm. -/
theorem code_error (n : ℕ) (z : ℂ) : ‖z - unpack n (code n z)‖ ≤ eps n := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simpa only [unpack, code, decode, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, zero_add, add_zero, add_halves] using
    add_le_add (component_bound z.re n) (component_bound z.im n)

theorem unpack_sum {κ : Type*} (n : ℕ) (s : Finset κ) (a : κ → ℤ × ℤ) :
    unpack n (∑ i ∈ s, a i) = ∑ i ∈ s, unpack n (a i) := by
  simp only [unpack, decode, Prod.fst_sum, Prod.snd_sum, sum_add_distrib, Int.cast_sum, sum_div,
    Complex.ofReal_sum, sum_mul]

end

section Coefficients

open DLog.Constants DLog.Exponentials

/-- Both constant approximations are genuine rational computations. -/
def dyadicPi (ℓ : ℕ) : ℚ := (roundPair (256*ℓ) (piApprox (256*ℓ), 0)).1

/-- A negative sign can be incorporated in the rational phase by adding 1/2. -/
def amplitude (R θ : ℚ) (ℓ : ℕ) : ℚ × ℚ :=
  mul (sqrtApprox R (270*ℓ), 0) (unitRoot θ (270*ℓ))

def coefficient (R θ : ℚ) (ℓ : ℕ) : ℚ × ℚ :=
  roundPair (256*ℓ) (amplitude R θ ℓ)

noncomputable section

def exactCoefficient (R θ : ℚ) :=
  (Real.sqrt (R : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

theorem dyadicPi_error (hℓ : 0 < ℓ) :
    0 < (dyadicPi ℓ : ℝ) ∧ (dyadicPi ℓ : ℝ) < 4 ∧
      |(dyadicPi ℓ : ℝ) - Real.pi| ≤ eps (256*ℓ) := by
  let t := 256*ℓ
  have hr : |(dyadicPi ℓ : ℝ) - piApprox t| ≤ eps t / 2 := by
    rw [abs_sub_comm]
    have h := component_bound (piApprox t : ℝ) t
    simpa only [dyadicPi, roundPair, rationals, rationalCode, t, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_ofNat, Rat.cast_pow, ← Rat.round_cast (α := ℝ)
        (piApprox (256*ℓ) * 2^(256*ℓ)), Rat.cast_mul] using h
  have h : |(dyadicPi ℓ : ℝ) - Real.pi| ≤ eps t := by
    refine (abs_sub_le _ _ _).trans ((add_le_add hr (piApprox_guard _)).trans ?_)
    rw [eps, pow_add]
    linarith [show 0 < (1 / 2 : ℝ)^t by positivity]
  have hu : eps t ≤ 1 / 2 := by
    simpa only [eps, pow_one] using eps_anti (show 1 ≤ t by unfold t; omega)
  obtain ⟨h₁, h₂⟩ := abs_le.mp (h.trans hu)
  exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_lt_d2], h⟩

/-- The Euclidean contribution of nearest rounding is below three quarters
of a grid unit. This reserves space for the error of both prior factors. -/
theorem pair_error (n : ℕ) (z : ℚ × ℚ) :
    ‖value z - value (roundPair n z)‖ ≤ 3/4 * eps n := by
  rw [roundPair_eq]
  let w := value z - unpack n (code n (value z))
  have h : |w.re| ≤ eps n / 2 ∧ |w.im| ≤ eps n / 2 := by
    simpa only [w, unpack, code, decode, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, zero_add, add_zero] using
      And.intro (component_bound (value z).re n) (component_bound (value z).im n)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) h.1 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  rw [sq_abs] at h₁ h₂
  have he := eps_pos n
  change ‖w‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (eps n)]

theorem exactCoefficient_norm (R θ : ℚ) : ‖exactCoefficient R θ‖ = Real.sqrt (R : ℝ) := by
  rw [exactCoefficient, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

theorem coefficient_error {R : ℚ} (θ : ℚ) (hℓ : 0 < ℓ)
    (hR : 0 < R) (hC : Real.sqrt (R : ℝ) ≤ 2^(10*ℓ)) :
    ‖exactCoefficient R θ - value (coefficient R θ ℓ)‖ ≤ eps (256*ℓ) := by
  have hx : ‖(Real.sqrt (R : ℝ) : ℂ)‖ ≤ 2^(10*ℓ) := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have he : ‖(Real.sqrt (R : ℝ) : ℂ) - value (sqrtApprox R (270*ℓ), 0)‖ ≤
      eps (270*ℓ) := by
    have hv : value (sqrtApprox R (270*ℓ), 0) = ((sqrtApprox R (270*ℓ) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp only [value, Complex.ofReal_re, Complex.ofReal_im, Rat.cast_zero]
    rw [hv, norm_sub_rev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact sqrtApprox_error hR _
  have hf := unitRoot_error θ (270*ℓ)
  rw [norm_sub_rev] at hf
  have hy := approx_unit_le_two (phase_norm θ).le hf (eps_le_one _)
  have h₁ := scale_eps_le (i := 10*ℓ) (j := 270*ℓ) (k := 256*ℓ+3) (by omega)
  have h₂ : eps (270*ℓ) * 2 ≤ eps (256*ℓ+3) := by
    rw [mul_comm]
    simpa only [pow_one] using scale_eps_le (i := 1) (j := 270*ℓ) (k := 256*ℓ+3) (by omega)
  have h₃ : eps (256*ℓ+3) = eps (256*ℓ) / 8 := by rw [eps, pow_add, eps]; ring
  calc
    _ ≤ ‖exactCoefficient R θ - value (amplitude R θ ℓ)‖ +
        ‖value (amplitude R θ ℓ) - value (coefficient R θ ℓ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ eps (256*ℓ+3) + eps (256*ℓ+3) + 3/4 * eps (256*ℓ) := by
      refine add_le_add ?_ (pair_error _ _)
      rw [amplitude, value_mul, exactCoefficient]
      exact (mul_error hx hy he hf).trans (add_le_add h₁ h₂)
    _ = _ := by rw [h₃]; ring

end

end Coefficients

section RationalQuadratics

/-- Gaussian rationals as concrete pairs, with the generator squaring to -1. -/
abbrev GaussianRat := ModularIntegral.Exact

noncomputable abbrev realize := ModularIntegral.asComplex

/-- A direct model of one retained point. The sign is folded into the phase. -/
structure Leaf where
  dim : ℕ
  A : Matrix (Fin dim) (Fin dim) GaussianRat
  symm : A.IsSymm
  u : Fin dim → GaussianRat
  c : GaussianRat
  square : ℚ
  phase : ℚ
  degree : ℕ

noncomputable section

namespace Leaf

def q (L : Leaf) := quadratic realize L.A L.u L.c

def exact (L : Leaf) := exactCoefficient L.square L.phase * integral L.q

def scaled (L : Leaf) (ℓ : ℕ) :=
  let a := (dyadicPi ℓ : GaussianRat)
  FaceMoments.polynomial (a • L.A) (a • L.u) (a*L.c)

theorem scaled_taylor (L : Leaf) (ℓ : ℕ) (x : Fin L.dim → ℝ) :
    ModularIntegral.taylor (L.scaled ℓ) L.degree x =
      partialExp L.degree ((dyadicPi ℓ : ℝ) * L.q x) := by
  simp only [scaled, ModularIntegral.taylor, FaceMoments.eval_polynomial]
  rw [q, ← scaled_quadratic]
  rfl

/-- Modular evaluation by pivoted elimination. Denominators and binary shifts are internal. -/
def moments (L : Leaf) (ℓ : ℕ) : GaussianRat :=
  let r := dyadicPi ℓ
  ModularIntegral.computeTaylor ((r : GaussianRat) • L.A)
    ((r : GaussianRat) • L.u) ((r : GaussianRat)*L.c)
    L.degree

def product (L : Leaf) (ℓ : ℕ) : ℚ × ℚ :=
  let m := L.moments ℓ
  Exponentials.mul (coefficient L.square L.phase ℓ) (m.re, m.im)

def output (L : Leaf) (ℓ : ℕ) : ℤ × ℤ := rationalCode (128*ℓ) (L.product ℓ)

/-- The only local premises concern the geometric constants and the
degree choice. They do not refer to numerical output or approximation error. -/
structure Valid (L : Leaf) (ℓ : ℕ) : Prop where
  positive : 0 < L.square
  magnitude : Real.sqrt (L.square : ℝ) ≤ 2^(10*ℓ)
  size : ∃ H, Bounds ℓ H L.q ∧ Degree ℓ L.degree H

theorem continuous_q (L : Leaf) : Continuous L.q := by
  unfold q quadratic
  fun_prop

theorem exact_bound {L : Leaf} (h : L.Valid ℓ) : ‖L.exact‖ ≤ 2^(10*ℓ) := by
  obtain ⟨_, hb, _⟩ := h.size
  rw [exact, norm_mul, exactCoefficient_norm]
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (integral_bound hb)).trans h.magnitude

theorem taylor_bound {L : Leaf} (hℓ : 0 < ℓ) (h : L.Valid ℓ)
    (x : Fin L.dim → ℝ) (hx : x ∈ Set.Icc 0 1) :
    ‖ModularIntegral.taylor (L.scaled ℓ) L.degree x‖ ≤ 2 := by
  obtain ⟨H, hq, hN⟩ := h.size
  obtain ⟨h₁, h₂, h₃⟩ := dyadicPi_error hℓ
  rw [scaled_taylor]
  exact (pointwise hℓ (hq.re x hx) (hq.global x hx) (hq.height x hx) h₁.le h₂.le h₃ hN).1

/-- The finite-ring algorithm agrees with the original unscaled path
recursion for the rational Taylor polynomial. -/
theorem moments_eq {L : Leaf} (hℓ : 0 < ℓ) (h : L.Valid ℓ) :
    L.moments ℓ = faceTotal L.degree (dyadicPi ℓ) L.A L.symm L.u L.c := by
  let r := dyadicPi ℓ
  apply realize.injective
  rw [faceTotal_eq]
  have he := ModularIntegral.computeTaylor_eq ((r : GaussianRat) • L.A)
    (scale_symm r L.symm) ((r : GaussianRat) • L.u) ((r : GaussianRat)*L.c)
    L.degree (taylor_bound hℓ h)
  refine he.trans ?_
  congr 1
  exact funext (scaled_taylor L ℓ)

theorem moments_error {L : Leaf} (hℓ : 0 < ℓ) (h : L.Valid ℓ) :
    ‖realize (L.moments ℓ)‖ ≤ 2 ∧
    ‖integral L.q - realize (L.moments ℓ)‖ ≤ eps (240*ℓ) + eps (256*ℓ) := by
  obtain ⟨H, hq, hN⟩ := h.size
  obtain ⟨h₁, h₂, h₃⟩ := dyadicPi_error hℓ
  rw [moments_eq hℓ h, faceTotal_eq]
  exact integral_error hℓ L.continuous_q hq h₁.le h₂.le h₃ hN

theorem valid_uniform {L : Leaf} (hp : 0 < L.square)
    (hC : Real.sqrt (L.square : ℝ) ≤ 2^(10*ℓ))
    (hr : ∀ x ∈ Set.Icc (0 : Fin L.dim → ℝ) 1, (L.q x).re ≤ 0)
    (hb : ∀ x ∈ Set.Icc (0 : Fin L.dim → ℝ) 1, ‖L.q x‖ ≤ 16384 * ℓ)
    (hd : L.degree = 2^20*ℓ) : L.Valid ℓ :=
  ⟨hp, hC, 16384 * ℓ, ⟨hr, hb, hb⟩, hd.symm ▸ uniform_degree ℓ⟩

theorem product_error {L : Leaf} (hℓ : 0 < ℓ) (h : L.Valid ℓ) :
    ‖L.exact - value (L.product ℓ)‖ ≤
      2^(10*ℓ) * (eps (240*ℓ) + eps (256*ℓ)) + eps (256*ℓ)*2 := by
  obtain ⟨ht, he⟩ := moments_error hℓ h
  have hC := (exactCoefficient_norm _ L.phase).le.trans h.magnitude
  simp only [exact, product, Exponentials.value_mul]
  exact mul_error hC ht (coefficient_error L.phase hℓ h.positive h.magnitude) he

theorem output_error {L : Leaf} (hℓ : 0 < ℓ) (h : L.Valid ℓ) :
    ‖L.exact - unpack (128*ℓ) (L.output ℓ)‖ < 2 * eps (128*ℓ) := by
  rw [output, ← code_value]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (value (L.product ℓ)) _).trans_lt
    ((add_le_add (product_error hℓ h) (code_error _ _)).trans_lt ?_)
  have h₁ := scale_eps_le (i := 10*ℓ) (j := 240*ℓ) (k := 128*ℓ+3) (by omega)
  have h₂ := scale_eps_le (i := 10*ℓ) (j := 256*ℓ) (k := 128*ℓ+3) (by omega)
  have h₃ := eps_anti (show 128*ℓ+3 ≤ 256*ℓ by omega)
  have h₄ : eps (128*ℓ+3) = eps (128*ℓ) / 8 := by rw [eps, pow_add, eps]; ring
  rw [mul_add]
  linarith [eps_pos (128*ℓ)]

theorem output_bound {L : Leaf} (hℓ : 0 < ℓ) (h : L.Valid ℓ) :
    ‖unpack (128*ℓ) (L.output ℓ)‖ ≤ 2^(10*ℓ) + 1 := by
  have he := output_error hℓ h
  have hs : eps (128*ℓ) ≤ 1/2 := by
    simpa only [eps, pow_one] using eps_anti (show 1 ≤ 128*ℓ by omega)
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ L.exact).trans
    (by linarith [exact_bound h])

end Leaf

variable {κ : Type*}

/-- Integer-pair accumulation for the entire retained sum. The finite index
may record a choice of integral, a subrectangle and a lattice point. -/
def total (ℓ : ℕ) (s : Finset κ) (f : κ → Leaf) :=
  ∑ i ∈ s, (f i).output ℓ

theorem total_error (hℓ : 0 < ℓ) (s : Finset κ) (f : κ → Leaf)
    (hs : s.card ≤ 2^(8*ℓ)) (hf : ∀ i ∈ s, (f i).Valid ℓ) :
    ‖(∑ i ∈ s, (f i).exact) - unpack (128*ℓ) (total ℓ s f)‖ ≤ 2 * eps (120*ℓ) := by
  rw [total, unpack_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    fun i hi => (Leaf.output_error hℓ (hf i hi)).le).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have hc : (s.card : ℝ) ≤ 2^(8*ℓ) := by exact_mod_cast hs
  refine (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (eps_pos _).le)).trans_eq ?_
  rw [mul_left_comm, scale_eps (by omega : 128*ℓ = 8*ℓ + 120*ℓ)]

theorem total_norm (hℓ : 0 < ℓ) (s : Finset κ) (f : κ → Leaf)
    (hs : s.card ≤ 2^(8*ℓ)) (hf : ∀ i ∈ s, (f i).Valid ℓ) :
    ‖unpack (128*ℓ) (total ℓ s f)‖ ≤ 2^(8*ℓ) * (2^(10*ℓ) + 1) := by
  rw [total, unpack_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    fun i hi => Leaf.output_bound hℓ (hf i hi)).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have hc : (s.card : ℝ) ≤ 2^(8*ℓ) := by exact_mod_cast hs
  exact mul_le_mul_of_nonneg_right hc (by positivity)

private theorem component_size {a : ℤ}
    (h : |(a : ℝ) / 2^(128*ℓ)| ≤ 2^(8*ℓ) * (2^(10*ℓ) + 1)) :
    |a| ≤ (2 : ℤ)^(146*ℓ+1) := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2^(128*ℓ)), div_le_iff₀
    (by positivity : (0 : ℝ) < 2^(128*ℓ))] at h
  have hp : (1 : ℝ) ≤ 2^(10*ℓ) := one_le_pow₀ (by norm_num)
  have h' : |(a : ℝ)| ≤ 2^(146*ℓ+1) := calc
    _ ≤ 2^(8*ℓ) * (2^(10*ℓ) + 1) * 2^(128*ℓ) := h
    _ ≤ 2^(8*ℓ) * (2^(10*ℓ) + 2^(10*ℓ)) * 2^(128*ℓ) := by gcongr
    _ = _ := by
      rw [← two_mul, ← pow_succ', ← pow_add, ← pow_add]
      congr 1
      omega
  exact_mod_cast h'

/-- Every partial sum on the 128ℓ-bit grid has short signed integer
numerators. No cancellation is needed for this bound. -/
theorem accumulator_bound (hℓ : 0 < ℓ) (s : Finset κ) (f : κ → Leaf)
    (hs : s.card ≤ 2^(8*ℓ)) (hf : ∀ i ∈ s, (f i).Valid ℓ) {t : Finset κ} (ht : t ⊆ s) :
    |(total ℓ t f).1| ≤ (2 : ℤ)^(146*ℓ+1) ∧ |(total ℓ t f).2| ≤ (2 : ℤ)^(146*ℓ+1) := by
  have hn := total_norm hℓ t f ((card_le_card ht).trans hs) (fun i hi => hf i (ht hi))
  constructor
  · apply component_size
    simpa only [unpack, decode, Complex.add_re, Complex.mul_I_re,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero] using
      (Complex.abs_re_le_norm _).trans hn
  · apply component_size
    simpa only [unpack, decode, Complex.add_im, Complex.mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_add] using
      (Complex.abs_im_le_norm _).trans hn

/-- The combined budgets, allowing a final optional conversion to the
110ℓ-bit grid used by the surrounding Fourier code. -/
theorem combined_budget (hb : 0 < b) (hbl : b ≤ ℓ) :
    eps (26*b) + 2 * eps (100*ℓ) + 2 * eps (120*ℓ) + eps (110*ℓ) < eps (20*b) := by
  have h₁ : 2 * eps (100*ℓ) ≤ eps (86*ℓ) := by
    simpa only [pow_one] using scale_eps_le (i := 1) (j := 100*ℓ) (k := 86*ℓ) (by omega)
  have h₂ : 2 * eps (120*ℓ) + eps (110*ℓ) ≤ eps (93*ℓ) := by
    have hu := scale_eps_le (i := 2) (j := 110*ℓ) (k := 93*ℓ) (by omega)
    linarith [eps_anti (show 110*ℓ ≤ 120*ℓ by omega), eps_pos (110*ℓ)]
  linarith [budgets_lt hb hbl]

/-- Given the preceding interval and lattice truncation estimates,
the concrete rounded moment sum attains the required Fourier accuracy. -/
theorem accuracy (hb : 0 < b) (hbl : b ≤ ℓ) (s : Finset κ) (f : κ → Leaf)
    (hs : s.card ≤ 2^(8*ℓ)) (hf : ∀ i ∈ s, (f i).Valid ℓ)
    {S W U out : ℂ} (hw : ‖S - W‖ ≤ eps (26*b))
    (hrect : ‖W - U‖ ≤ eps (100*ℓ))
    (hball : ‖U - ∑ i ∈ s, (f i).exact‖ ≤ eps (100*ℓ))
    (hout : ‖unpack (128*ℓ) (total ℓ s f) - out‖ ≤ eps (110*ℓ)) :
    ‖out - S‖ < eps (20*b) := by
  have hℓ := hb.trans_le hbl
  have h₁ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hw hrect)
  have h₂ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hball (total_error hℓ s f hs hf))
  have h₃ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
  rw [norm_sub_rev]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_le_add h₃ hout).trans_lt _)
  linarith [combined_budget hb hbl]

/-- The rational output following the optional final grid conversion. -/
def response (ℓ : ℕ) (s : Finset κ) (f : κ → Leaf) : ℚ × ℚ :=
  roundPair (110*ℓ) (rationals (128*ℓ) (total ℓ s f))

/-- This estimate matches the tolerance used for the positive-frequency
integral in the outer prefix solver, independently of the window error. -/
theorem response_refines (hb : 0 < b) (hbl : b ≤ ℓ) (s : Finset κ) (f : κ → Leaf)
    (hs : s.card ≤ 2^(8*ℓ)) (hf : ∀ i ∈ s, (f i).Valid ℓ)
    {U : ℂ} (hball : ‖U - ∑ i ∈ s, (f i).exact‖ ≤ eps (100*ℓ)) :
    ‖value (response ℓ s f) - U‖ ≤ eps (22*b) := by
  have h₁ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hball (total_error (hb.trans_le hbl) s f hs hf))
  have h₂ : ‖unpack (128*ℓ) (total ℓ s f) - value (response ℓ s f)‖ ≤ eps (110*ℓ) := by
    rw [response, roundPair_eq, unpack_eq]
    exact code_error _ _
  rw [norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have hu := scale_eps_le (i := 2) (j := 100*ℓ) (k := 22*b) (by omega)
  linarith [eps_anti (show 100*ℓ ≤ 120*ℓ by omega), eps_anti (show 100*ℓ ≤ 110*ℓ by omega)]

theorem response_error (hb : 0 < b) (hbl : b ≤ ℓ) (s : Finset κ) (f : κ → Leaf)
    (hs : s.card ≤ 2^(8*ℓ)) (hf : ∀ i ∈ s, (f i).Valid ℓ)
    {S W U : ℂ} (hw : ‖S - W‖ ≤ eps (26*b))
    (hrect : ‖W - U‖ ≤ eps (100*ℓ))
    (hball : ‖U - ∑ i ∈ s, (f i).exact‖ ≤ eps (100*ℓ)) :
    ‖value (response ℓ s f) - S‖ < eps (20*b) := by
  apply accuracy hb hbl s f hs hf hw hrect hball
  rw [response, roundPair_eq, unpack_eq]
  exact code_error _ _

end

end RationalQuadratics

section DegreeChoice

/-- A rational bound for one Gaussian rational coefficient. -/
def weight (z : GaussianRat) : ℚ := |z.re| + |z.im|

def Leaf.height (L : Leaf) : ℚ :=
  (∑ i, ∑ j, weight (L.A i j)) + (∑ i, weight (L.u i)) + weight L.c

def Leaf.limit (L : Leaf) (ℓ : ℕ) : ℚ := min L.height (16384 * ℓ)

def Leaf.adaptiveDegree (L : Leaf) (ℓ : ℕ) : ℕ :=
  max ⌈24 * L.limit ℓ⌉₊ (256*ℓ) - 1

theorem weight_bound (z : GaussianRat) : ‖realize z‖ ≤ (weight z : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
  change |(z.re : ℝ)| + |(z.im : ℝ)| = _
  simp [weight]

theorem Leaf.height_bound (L : Leaf) (x : Fin L.dim → ℝ) (hx : x ∈ Set.Icc 0 1) :
    ‖L.q x‖ ≤ (L.height : ℝ) := by
  have h (i : Fin L.dim) : ‖(x i : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
    exact hx.2 i
  unfold Leaf.q quadratic Leaf.height
  push_cast
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ ?_)) (weight_bound _))
  · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (h i)).trans
      ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h j)).trans (weight_bound _)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h i)).trans (weight_bound _)

theorem Leaf.degree_spec (L : Leaf) (hℓ : 0 < ℓ) :
    Degree ℓ (L.adaptiveDegree ℓ) (L.limit ℓ : ℝ) ∧
      L.adaptiveDegree ℓ ≤ 2^20 * ℓ := by
  have hu : (24 : ℚ) * L.limit ℓ ≤ ((2^20*ℓ : ℕ) : ℚ) := by
    have h : L.limit ℓ ≤ 16384 * ℓ := min_le_right _ _
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) ℓ]
  have h := Nat.ceil_le.mpr hu
  refine ⟨⟨?_, by unfold Leaf.adaptiveDegree; omega⟩,
    by unfold Leaf.adaptiveDegree; omega⟩
  have he : (24 : ℚ) * L.limit ℓ ≤ ((L.adaptiveDegree ℓ + 1 : ℕ) : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold Leaf.adaptiveDegree; omega))
  exact_mod_cast he

/-- The adaptive cutoff and every larger degree meet the analytical target. -/
theorem Leaf.valid_of_degree_ge {L : Leaf} (hℓ : 0 < ℓ) (hp : 0 < L.square)
    (hC : Real.sqrt (L.square : ℝ) ≤ 2^(10*ℓ))
    (hr : ∀ x ∈ Set.Icc (0 : Fin L.dim → ℝ) 1, (L.q x).re ≤ 0)
    (hb : ∀ x ∈ Set.Icc (0 : Fin L.dim → ℝ) 1, ‖L.q x‖ ≤ 16384 * ℓ)
    (hd : L.adaptiveDegree ℓ ≤ L.degree) : L.Valid ℓ := by
  obtain ⟨hh, hN⟩ := (L.degree_spec hℓ).1
  refine ⟨hp, hC, L.limit ℓ, ⟨hr, hb, ?_⟩, hh.trans ?_, hN.trans (by omega)⟩
  · intro x hx
    simp only [Leaf.limit, Rat.cast_min, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    exact le_min (L.height_bound x hx) (hb x hx)
  · exact add_le_add_left (Nat.cast_le.mpr hd) _

/-- The adaptive choice discharges both degree conditions from the same
uniform geometric estimates as the conservative choice. -/
theorem Leaf.valid_adaptive {L : Leaf} (hℓ : 0 < ℓ) (hp : 0 < L.square)
    (hC : Real.sqrt (L.square : ℝ) ≤ 2^(10*ℓ))
    (hr : ∀ x ∈ Set.Icc (0 : Fin L.dim → ℝ) 1, (L.q x).re ≤ 0)
    (hb : ∀ x ∈ Set.Icc (0 : Fin L.dim → ℝ) 1, ‖L.q x‖ ≤ 16384 * ℓ)
    (hd : L.degree = L.adaptiveDegree ℓ) : L.Valid ℓ :=
  L.valid_of_degree_ge hℓ hp hC hr hb hd.ge

end DegreeChoice

end DLog.IntegralError
