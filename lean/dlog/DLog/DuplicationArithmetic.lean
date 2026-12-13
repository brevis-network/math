import DLog.DuplicationSeries
import DLog.Gaussian

/-!
# Gaussian weights and unit phases on a dyadic grid

The same small-argument estimate handles negative real exponents and
pure imaginary exponents. A Gaussian outside the precision cutoff is
replaced by zero before the Taylor loop.
-/

namespace DLog.DuplicationTable

open DLog.Precision (eps eps_pos)
open DLog.RationalInput (value)
open DLog.Constants (piApprox)

/-- Divide by at least `8*(p+2)` before evaluating the exponential. -/
def levels (p : ℕ) : ℕ := Nat.clog 2 (8 * (p + 2))

def constant (p : ℕ) : ℚ := piApprox (guard p (levels p))

def argument (p : ℕ) (a : ℚ) : ℚ := constant p * (a / 2 ^ levels p)

private theorem argument_bounds {p : ℕ} {a : ℚ} (ha : 0 ≤ a) (hu : a ≤ (p : ℚ) + 2) :
    0 ≤ (argument p a : ℝ) ∧ (argument p a : ℝ) ≤ 1 / 2 ∧
    |(argument p a : ℝ) - Real.pi * ((a : ℝ) / 2 ^ levels p)| ≤ eps (guard p (levels p) + 2) := by
  let k := levels p
  let g := guard p k
  have h₀ : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have h₁ : (a : ℝ) ≤ p + 2 := by exact_mod_cast hu
  have h₂ : (8 : ℝ) * (p + 2) ≤ 2 ^ k := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) (8 * (p+2)))
  have h₃ : (a : ℝ) / 2 ^ k ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h₄ : 0 ≤ (a : ℝ) / 2 ^ k := by positivity
  have h₅ : 0 ≤ (piApprox g : ℝ) := by exact_mod_cast (Constants.piApprox_pos g).le
  have h₆ : (piApprox g : ℝ) ≤ 4 := by exact_mod_cast Constants.piApprox_le_four g
  rw [argument, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  refine ⟨mul_nonneg h₅ h₄, (mul_le_mul h₆ h₃ h₄ (by norm_num)).trans (by norm_num), ?_⟩
  rw [← sub_mul, abs_mul, abs_of_nonneg h₄]
  exact (mul_le_of_le_one_right (abs_nonneg _) (h₃.trans (by norm_num))).trans
    (Constants.piApprox_guard g)

private theorem real_scaled {p : ℕ} {a : ℚ} (ha : 0 ≤ a) (hu : a ≤ (p : ℚ) + 2) :
    |Real.exp (-Real.pi * (a : ℝ)) -
      ((scaledExp p (levels p) (-argument p a, 0)).1 : ℝ)| ≤ eps p := by
  let k := levels p
  let y := Real.pi * ((a : ℝ) / 2 ^ k)
  let z : Pair := (-argument p a, 0)
  have hv : value z = ((-(argument p a : ℝ) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [z, value]
  obtain ⟨h₀, h₁, h₂⟩ := argument_bounds ha hu
  have hz : ‖value z‖ ≤ 1 / 2 := by
    rw [hv, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg h₀]
    exact h₁
  have hx : ((-y : ℝ) : ℂ).re ≤ 0 := by
    rw [Complex.ofReal_re]
    have : (0 : ℝ) ≤ a := by exact_mod_cast ha
    unfold y
    exact neg_nonpos.mpr (by positivity)
  have he : ‖value z - ((-y : ℝ) : ℂ)‖ ≤ eps (guard p k + 2) := by
    rw [hv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      neg_sub_neg, abs_sub_comm]
    exact h₂
  have hs : (2 : ℂ) ^ k * ((-y : ℝ) : ℂ) = ((-Real.pi * (a : ℝ) : ℝ) : ℂ) := by
    unfold y
    push_cast
    field_simp
  have h := scaledExp_error p k hz hx he
  rw [hs] at h
  have hr := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, Complex.exp_ofReal_re] at hr
  exact hr

/-- Exact cutoff at the requested number of bits. -/
def rawFactorWith (p : ℕ) (c a : ℚ) : ℚ :=
  if a = 0 then 1 else if (p : ℚ) ≤ a then 0 else
    (scaledExp p (levels p) (-(c * (a / 2 ^ levels p)), 0)).1

def rawFactor (p : ℕ) (a : ℚ) : ℚ := rawFactorWith p (constant p) a

theorem rawFactor_error (p : ℕ) {a : ℚ} (ha : 0 ≤ a) :
    |Real.exp (-Real.pi * (a : ℝ)) - (rawFactor p a : ℝ)| ≤ eps p := by
  rw [rawFactor, rawFactorWith]
  split
  · rename_i h
    simp [h, (eps_pos p).le]
  split
  · rename_i h
    have h₀ : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have h₁ : (p : ℝ) ≤ a := by exact_mod_cast h
    rw [Rat.cast_zero, sub_zero, abs_of_pos (Real.exp_pos _), neg_mul, eps, one_div, inv_pow]
    exact Gaussian.exp_neg_le_two_pow_inv
      (h₁.trans (le_mul_of_one_le_left h₀ (by linarith [Real.pi_gt_three])))
  · rename_i h
    exact real_scaled ha (by linarith)

def factor (p : ℕ) (a : ℚ) : ℚ := max 0 (min 1 (rawFactor p a))

theorem factor_mem (p : ℕ) (a : ℚ) : (factor p a : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [factor]
  push_cast
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clip_unit_error {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    |x - max 0 (min 1 y)| ≤ |x - y| := by
  rcases le_total y 0 with hy | hy
  · rw [max_eq_left ((min_le_right _ _).trans hy), sub_zero,
      abs_of_nonneg hx.1, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx.1))]
    linarith
  rw [max_eq_right (le_min zero_le_one hy)]
  rcases le_total y 1 with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr hx.2),
      abs_of_nonpos (sub_nonpos.mpr (hx.2.trans h))]
    linarith

theorem factor_error (p : ℕ) {a : ℚ} (ha : 0 ≤ a) :
    |Real.exp (-Real.pi * (a : ℝ)) - (factor p a : ℝ)| ≤ eps p := by
  have hx : Real.exp (-Real.pi * (a : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr Real.pi_pos.le) (by exact_mod_cast ha))⟩
  rw [factor]
  push_cast
  exact (clip_unit_error hx _).trans (rawFactor_error p ha)

/-- Exact reduction of the rational phase modulo one bounds the number
of squarings independently of the integer part. -/
def unitWith (p : ℕ) (c θ : ℚ) : Pair :=
  let a := 2 * Int.fract θ
  if a = 0 then (1, 0) else scaledExp p (levels p) (0, c * (a / 2 ^ levels p))

def unit (p : ℕ) (θ : ℚ) : Pair := unitWith p (constant p) θ

private theorem imag_scaled {p : ℕ} {a : ℚ} (ha : 0 ≤ a) (hu : a ≤ (p : ℚ) + 2) :
    ‖Complex.exp (Real.pi * (a : ℂ) * Complex.I) -
      value (scaledExp p (levels p) (0, argument p a))‖ ≤ eps p := by
  let k := levels p
  let y := Real.pi * ((a : ℝ) / 2 ^ k)
  let z : Pair := (0, argument p a)
  have hv : value z = ((argument p a : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z, value]
  obtain ⟨h₀, h₁, h₂⟩ := argument_bounds ha hu
  have hz : ‖value z‖ ≤ 1 / 2 := by
    rw [hv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h₀]
    exact h₁
  have hx : ((y : ℂ) * Complex.I).re ≤ 0 := by simp
  have he : ‖value z - (y : ℂ) * Complex.I‖ ≤ eps (guard p k + 2) := by
    rw [hv, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact h₂
  have hs : (2 : ℂ) ^ k * ((y : ℂ) * Complex.I) = Real.pi * (a : ℂ) * Complex.I := by
    unfold y
    push_cast
    field_simp
  have h := scaledExp_error p k hz hx he
  rwa [hs] at h

theorem unit_error (p : ℕ) (θ : ℚ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - value (unit p θ)‖ ≤ eps p := by
  let a := 2 * Int.fract θ
  have he : 2 * Real.pi * Complex.I * ((Int.fract θ : ℚ) : ℂ) =
      Real.pi * (a : ℂ) * Complex.I := by
    unfold a
    push_cast
    ring
  rw [Exponentials.exp_fract, he]
  change ‖_ - value (if a = 0 then (1, 0) else scaledExp p (levels p) (0, argument p a))‖ ≤ _
  split
  · rename_i h
    have hv : value (1, 0) = 1 := by apply Complex.ext <;> simp [value]
    simp [h, hv, (eps_pos p).le]
  · have h₀ := Int.fract_nonneg θ
    have h₁ := Int.fract_lt_one θ
    unfold a
    exact imag_scaled (by positivity) (by linarith [Nat.cast_nonneg (α := ℚ) p])

end DLog.DuplicationTable
