import DLog.Constants
import DLog.RationalInput
import DLog.Precision

/-!
# Rational approximations to Gaussian factors and unit roots

A pair of rationals represents a complex number. The Taylor loop keeps
the partial sum and the next term. It uses a linear number of steps in
the requested precision and a bound on the norm of the argument.
-/

namespace DLog.Exponentials

open Finset DLog.Precision DLog.RationalInput DLog.Constants

/-- Exact complex multiplication on rational coordinates. -/
def mul (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Division by a real integer on rational coordinates. -/
def divNat (x : ℚ × ℚ) (n : ℕ) : ℚ × ℚ := (x.1 / n, x.2 / n)

theorem value_add (x y : ℚ × ℚ) : value (x + y) = value x + value y := by
  apply Complex.ext <;> simp [value]

theorem value_mul (x y : ℚ × ℚ) : value (mul x y) = value x * value y := by
  apply Complex.ext <;> simp [value, mul, Complex.mul_re, Complex.mul_im]

theorem value_divNat (x : ℚ × ℚ) (n : ℕ) : value (divNat x n) = value x / n := by
  apply Complex.ext <;> simp [value, divNat]

/-- State after `n` terms, consisting of the sum and the first omitted term. -/
def series (z : ℚ × ℚ) (n : ℕ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  n.fold (fun k _ a => (a.1 + a.2, divNat (mul a.2 z) (k + 1))) ((0, 0), (1, 0))

private theorem series_succ (z : ℚ × ℚ) (n : ℕ) :
    series z (n + 1) = ((series z n).1 + (series z n).2,
      divNat (mul (series z n).2 z) (n + 1)) := by
  rw [series, Nat.fold_succ]
  rfl

theorem series_spec (z : ℚ × ℚ) (n : ℕ) :
    value (series z n).1 = ∑ k ∈ range n, value z ^ k / k.factorial ∧
    value (series z n).2 = value z ^ n / n.factorial := by
  induction n with
  | zero => simp [series, value, Complex.ext_iff]
  | succ n ih =>
    simp only [series_succ, value_add, value_divNat, value_mul, ih.1, ih.2, sum_range_succ,
      pow_succ, Nat.factorial_succ, Nat.cast_mul]
    rw [div_mul_eq_mul_div, div_div, mul_comm (n.factorial : ℂ)]
    simp

/-- The last two terms in the budget cover the geometric tail bound and
the subsequent perturbation of the argument. -/
def terms (M t : ℕ) : ℕ := 4 * M + (t + 2)

def taylor (z : ℚ × ℚ) (M t : ℕ) : ℚ × ℚ := (series z (terms M t)).1

private theorem exp_bound {x : ℂ} {M : ℕ} (hx : ‖x‖ ≤ M) :
    Real.exp (2 * ‖x‖) ≤ (2 : ℝ) ^ (4 * M) := by
  calc
    _ ≤ Real.exp (((2 * M : ℕ) : ℝ) * 1) := by
      rw [Real.exp_le_exp]
      push_cast
      linarith
    _ = Real.exp 1 ^ (2 * M) := Real.exp_nat_mul _ _
    _ ≤ ((2 : ℝ) ^ 2) ^ (2 * M) := by
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
    _ = _ := by rw [← pow_mul, show 2 * (2 * M) = 4 * M by omega]

/-- Bounding the first omitted term at twice the argument removes the
factorial from the final error estimate. -/
theorem truncation {x : ℂ} {M : ℕ} (hx : ‖x‖ ≤ M) (t : ℕ) :
    ‖Complex.exp x - ∑ k ∈ range (terms M t), x ^ k / k.factorial‖ ≤ eps (t + 1) := by
  let n := terms M t
  have hratio : ‖x‖ / (n.succ : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < (n.succ : ℝ))).mpr
    unfold n terms
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) M]
  apply (Complex.exp_bound' hratio).trans
  have hterm : ‖x‖ ^ n / n.factorial ≤ eps (t + 2) := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp
    rw [← mul_div_assoc, ← mul_pow]
    apply (Real.pow_div_factorial_le_exp _ (by positivity) n).trans
    apply (exp_bound hx).trans
    unfold n terms eps
    rw [pow_add, mul_assoc, ← mul_pow]
    norm_num
  apply (mul_le_mul_of_nonneg_right hterm (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [mul_comm]
  exact le_of_eq (by simpa only [pow_one, eps] using
    (scale_eps (i := 1) (j := t + 2) (k := t + 1) (by omega)))

/-- Accuracy under a perturbation of the argument in the closed left half-plane. -/
theorem taylor_error {z : ℚ × ℚ} {x : ℂ} {M t : ℕ}
    (hz : ‖value z‖ ≤ M) (hx : x.re ≤ 0) (hδ : ‖value z - x‖ ≤ eps (t + 2)) :
    ‖value (taylor z M t) - Complex.exp x‖ ≤ eps t := by
  have hsmall : ‖value z - x‖ < 1 :=
    hδ.trans_lt (by simpa [eps] using eps_strict (show 0 < t + 2 by omega))
  have hnorm : ‖Complex.exp x‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    exact hx
  have hpert : ‖Complex.exp (value z) - Complex.exp x‖ ≤ eps (t + 1) := by
    apply (Complex.locally_lipschitz_exp zero_le_one le_rfl x (value z) hsmall).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 1 + 1))
      hδ (norm_nonneg _) (by norm_num)).trans
    simp only [one_add_one_eq_two, mul_one]
    exact le_of_eq (by simpa only [pow_one, eps] using
      (scale_eps (i := 1) (j := t + 2) (k := t + 1) (by omega)))
  have htr : ‖value (taylor z M t) - Complex.exp (value z)‖ ≤ eps (t + 1) := by
    rw [taylor, (series_spec z _).1, norm_sub_rev]
    exact truncation hz t
  have ht := dist_triangle (value (taylor z M t)) (Complex.exp (value z)) (Complex.exp x)
  simp only [dist_eq_norm] at ht
  apply ht.trans
  apply (add_le_add htr hpert).trans
  rw [← two_mul]
  exact le_of_eq (by simpa only [pow_one, eps] using
    (scale_eps (i := 1) (j := t + 1) (k := t) (by omega)))

/-! ## Negative real arguments -/

/-- Bounded Gaussian evaluation. For `w ≤ M` the loop has `16 M + t + 2` steps. -/
def gaussianBounded (w : ℚ) (M t : ℕ) : ℚ :=
  (taylor (-piApprox (Nat.clog 2 M + t) * w, 0) (4 * M) t).1

theorem gaussianBounded_error {w : ℚ} {M : ℕ} (hw : 0 ≤ w) (hM : w ≤ M) (t : ℕ) :
    |(gaussianBounded w M t : ℝ) - Real.exp (-Real.pi * (w : ℝ))| ≤
      (1 / 2 : ℝ) ^ t := by
  let m := Nat.clog 2 M
  let a := piApprox (m + t)
  let z : ℚ × ℚ := (-a * w, 0)
  let x := -Real.pi * (w : ℝ)
  have hw' : (0 : ℝ) ≤ w := by exact_mod_cast hw
  have hM' : (w : ℝ) ≤ M := by exact_mod_cast hM
  have ha : (0 : ℝ) < a := by exact_mod_cast piApprox_pos (m + t)
  have ha' : (a : ℝ) ≤ 4 := by exact_mod_cast piApprox_le_four (m + t)
  have he : value z = ((-(a : ℝ) * (w : ℝ) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [value, z]
  have hz : ‖value z‖ ≤ ((4 * M : ℕ) : ℝ) := by
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ha,
      abs_of_nonneg hw', Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul ha' hM' hw' (by norm_num)
  have hx : (x : ℂ).re ≤ 0 := by
    rw [Complex.ofReal_re]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hw'
  have hδ : ‖value z - (x : ℂ)‖ ≤ eps (t + 2) := by
    have hm : (w : ℝ) ≤ (2 : ℝ) ^ m :=
      hM'.trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) M)
    rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    unfold x
    rw [show -(a : ℝ) * w - -Real.pi * w = -(w * (a - Real.pi)) by ring,
      abs_neg, abs_mul, abs_of_nonneg hw']
    exact (mul_le_mul hm (piApprox_guard (m + t)) (abs_nonneg _) (by positivity)).trans_eq
      (scale_eps (by omega))
  have h := (Complex.abs_re_le_norm _).trans (taylor_error hz hx hδ)
  rw [Complex.sub_re, Complex.exp_ofReal_re] at h
  exact h

/-- Clipping the argument makes the term count uniform even for huge rational `w`. -/
def gaussian (w : ℚ) (t : ℕ) : ℚ :=
  if w ≤ (t : ℚ) then gaussianBounded w ⌈w⌉₊ t else 0

theorem gaussian_error {w : ℚ} (hw : 0 ≤ w) (t : ℕ) :
    |(gaussian w t : ℝ) - Real.exp (-Real.pi * (w : ℝ))| ≤ (1 / 2 : ℝ) ^ t := by
  rw [gaussian]
  split_ifs with h
  · exact gaussianBounded_error hw (Nat.le_ceil w) t
  · have ht : (t : ℝ) ≤ w := by exact_mod_cast (le_of_not_ge h)
    have hw' : (0 : ℝ) ≤ w := by exact_mod_cast hw
    rw [Rat.cast_zero, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-(t : ℝ)) := by
        rw [Real.exp_le_exp]
        nlinarith [Real.pi_gt_three]
      _ ≤ _ := by
        rw [Real.exp_neg, one_div, inv_pow, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
        have he := Real.exp_nat_mul 1 t
        rw [mul_one] at he
        rw [he]
        exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le t

/-- In the nonzero branch the number of evaluated terms is at most linear
in the target precision, independently of the size of the input rational. -/
theorem gaussian_terms_le {w : ℚ} {t : ℕ} (h : w ≤ t) :
    terms (4 * ⌈w⌉₊) t ≤ 17 * t + 2 := by
  have : ⌈w⌉₊ ≤ t := Nat.ceil_le.mpr h
  unfold terms
  omega

/-! ## Complex unit roots -/

/-- Taking the rational fractional part first gives a bounded argument,
including for negative angles. -/
def unitRoot (θ : ℚ) (t : ℕ) : ℚ × ℚ :=
  taylor (0, 2 * piApprox (t + 1) * Int.fract θ) 8 t

theorem exp_fract (θ : ℚ) :
    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((Int.fract θ : ℚ) : ℂ)) := by
  have h := congrArg (fun v : ℚ => (v : ℂ)) (Int.fract_add_floor θ)
  simp only [Rat.cast_add, Rat.cast_intCast] at h
  calc
    _ = Complex.exp (2 * Real.pi * Complex.I * ((Int.fract θ : ℚ) : ℂ) +
        (⌊θ⌋ : ℤ) * (2 * Real.pi * Complex.I)) := by
      congr 1
      rw [mul_comm ((⌊θ⌋ : ℤ) : ℂ), ← mul_add, h]
    _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- After exact reduction modulo one the Taylor loop takes `t + 34` steps. -/
theorem unitRoot_error (θ : ℚ) (t : ℕ) :
    ‖value (unitRoot θ t) - Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ ≤
      (1 / 2 : ℝ) ^ t := by
  let a := piApprox (t + 1)
  let f : ℝ := (Int.fract θ : ℚ)
  let z : ℚ × ℚ := (0, 2 * a * Int.fract θ)
  let x := ((2 * Real.pi * f : ℝ) : ℂ) * Complex.I
  have ha : (0 : ℝ) < a := by exact_mod_cast piApprox_pos (t + 1)
  have ha' : (a : ℝ) ≤ 4 := by exact_mod_cast piApprox_le_four (t + 1)
  have hf : 0 ≤ f := by unfold f; exact_mod_cast Int.fract_nonneg θ
  have hf' : f ≤ 1 := by unfold f; exact_mod_cast (Int.fract_lt_one θ).le
  have he : value z = ((2 * (a : ℝ) * f : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [value, z, f]
  have hz : ‖value z‖ ≤ ((8 : ℕ) : ℝ) := by
    rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 * (a : ℝ) * f), Nat.cast_ofNat]
    apply (mul_le_of_le_one_right (by positivity : 0 ≤ 2 * (a : ℝ)) hf').trans
    linarith
  have hx : x.re ≤ 0 := by simp [x]
  have hδ : ‖value z - x‖ ≤ eps (t + 2) := by
    rw [he]
    unfold x
    rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, ← sub_mul, ← mul_sub, abs_mul,
      abs_of_nonneg hf, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (mul_le_of_le_one_right (by positivity) hf').trans
    apply (mul_le_mul_of_nonneg_left (piApprox_guard (t + 1)) (by norm_num : (0 : ℝ) ≤ 2)).trans
    exact le_of_eq (by simpa only [pow_one, eps] using
      (scale_eps (i := 1) (j := t + 1 + 2) (k := t + 2) (by omega)))
  have he' : 2 * Real.pi * Complex.I * ((Int.fract θ : ℚ) : ℂ) = x := by
    unfold x f
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_ratCast]
    ring
  rw [exp_fract, he']
  exact taylor_error hz hx hδ

/-- The negative roots used to form the frequency weights in the solver. -/
def negativeRoot (p r t s : ℕ) : ℚ × ℚ :=
  unitRoot ((t : ℚ) / ((r - 1 : ℕ) : ℚ) * (0 - s)) (24 * Auxiliary.bits p r)

theorem negativeRoot_error (p r t s : ℕ) :
    ‖value (negativeRoot p r t s) - Fourier.term (r - 1) 0 s t‖ ≤
      ((2 : ℝ) ^ (24 * Auxiliary.bits p r))⁻¹ := by
  simpa only [negativeRoot, Fourier.term, Rat.cast_mul, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_sub, Rat.cast_zero, Nat.cast_zero, one_div, inv_pow] using
      unitRoot_error ((t : ℚ) / ((r - 1 : ℕ) : ℚ) * (0 - s)) (24 * Auxiliary.bits p r)

/-- The negative transform is fully specified by the rational algorithm.
Only the positive box sum estimates are inputs to this version of the solver. -/
theorem solve_correct {p d : ℕ} [Fact p.Prime] (g h : (ZMod p)ˣ) (hd : 0 < d)
    {T : ℕ → ℕ → Fin d × Fin d → ℕ → ℚ × ℚ}
    (hT : ∀ U < p, ∀ r ∈ PrimeTable.table g h d, ∀ k ∈ Recover.indices p d U,
      ∀ t ∈ range (r - 1),
        ‖value (T U r k t) - Pipeline.rationalBox g h U r k t‖ ≤ Recover.tolerance p r) :
    match RationalInput.solve g h d (RationalInput.transform (negativeRoot p)) T with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  RationalInput.solve_rational_correct g h hd
    (fun r _ t _ s _ => negativeRoot_error p r t s) hT

/-! ## Three approximations at each lattice point -/

theorem invSqrt_complex_error {q : ℚ} (hq : 0 < q) (t : ℕ) :
    ‖(((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) - (invSqrtApprox q t : ℂ)‖ ≤ eps t := by
  rw [norm_sub_rev, ← Complex.ofReal_ratCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact invSqrtApprox_error hq t

theorem gaussian_complex_error {w : ℚ} (hw : 0 ≤ w) (t : ℕ) :
    ‖(Real.exp (-Real.pi * (w : ℝ)) : ℂ) - (gaussian w t : ℂ)‖ ≤ eps t := by
  rw [norm_sub_rev, ← Complex.ofReal_ratCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact gaussian_error hw t

theorem phase_norm (θ : ℚ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

end DLog.Exponentials
