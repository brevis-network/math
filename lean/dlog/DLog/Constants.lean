import Mathlib

/-!
# Rational approximations to constants

The functions below use rational arithmetic, finite sums and integer square roots.
Real functions occur only in the specifications and their proofs.
-/

namespace DLog.Constants

open Real

/-- First `N` Taylor terms for the inverse tangent. -/
def atanPartial (q : ℚ) (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range N, (-1) ^ n * q ^ (2 * n + 1) / (↑(2 * n + 1 : ℕ) : ℚ)

private theorem atanTerm_bound {x : ℝ} (hx : |x| ≤ 1 / 2) (N j : ℕ) :
    ‖(-1 : ℝ) ^ (j + N) * x ^ (2 * (j + N) + 1) / ↑(2 * (j + N) + 1 : ℕ)‖ ≤
      (1 / 2 : ℝ) ^ (2 * N + 1) * (1 / 2 : ℝ) ^ j := by
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2 * (j + N) + 1)), ← pow_add]
  refine (div_le_self (by positivity) ?_).trans ((pow_le_pow_left₀ (abs_nonneg _) hx _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
  exact_mod_cast (show 1 ≤ 2 * (j + N) + 1 by omega)

/-- Uniform error estimate for arguments of absolute value at most one half. -/
theorem atanPartial_error {q : ℚ} (hq : |(q : ℝ)| ≤ 1 / 2) (N : ℕ) :
    |(atanPartial q N : ℝ) - arctan (q : ℝ)| ≤ (1 / 2 : ℝ) ^ (2 * N) := by
  let f (n : ℕ) := (-1 : ℝ) ^ n * (q : ℝ) ^ (2 * n + 1) / ↑(2 * n + 1 : ℕ)
  have hs : HasSum f (arctan (q : ℝ)) :=
    Real.hasSum_arctan (by rw [Real.norm_eq_abs]; linarith)
  have ht : Summable (fun j : ℕ => f (j + N)) := (summable_nat_add_iff N).mpr hs.summable
  have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left ((1 / 2 : ℝ) ^ (2 * N + 1))
  have hcast : (atanPartial q N : ℝ) = ∑ n ∈ Finset.range N, f n := by
    unfold atanPartial f
    push_cast
    rfl
  rw [hcast, ← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add N, sub_add_cancel_left,
    abs_neg, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ht.norm).trans
    ((ht.norm.tsum_le_tsum (atanTerm_bound hq N) hg).trans ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
  exact le_of_eq (by ring)

/-- Enough terms to compensate for both inverse tangents and the factor four,
with two guard bits left over. -/
def piTerms (t : ℕ) : ℕ := (t + 6) / 2

theorem piTerms_bounds (t : ℕ) : t + 5 ≤ 2 * piTerms t ∧ 2 * piTerms t ≤ t + 6 := by
  unfold piTerms
  omega

/-- Machin-type formula with arguments `1/2` and `1/3`. -/
def piApprox (t : ℕ) : ℚ :=
  4 * (atanPartial (1 / 2) (piTerms t) + atanPartial (1 / 3) (piTerms t))

theorem piApprox_guard (t : ℕ) : |(piApprox t : ℝ) - π| ≤ (1 / 2 : ℝ) ^ (t + 2) := by
  have h₁ := atanPartial_error (q := 1 / 2) (by norm_num) (piTerms t)
  have h₂ := atanPartial_error (q := 1 / 3) (by norm_num) (piTerms t)
  have hπ : arctan (↑((1 : ℚ) / 2) : ℝ) + arctan (↑((1 : ℚ) / 3) : ℝ) = π / 4 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_inv, one_div] using
      Real.arctan_inv_2_add_arctan_inv_3
  have hpow : (1 / 2 : ℝ) ^ (2 * piTerms t) ≤ (1 / 2 : ℝ) ^ (t + 5) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (piTerms_bounds t).1
  have h₁' := abs_le.mp (h₁.trans hpow)
  have h₂' := abs_le.mp (h₂.trans hpow)
  rw [piApprox, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add]
  rw [pow_add] at h₁' h₂' ⊢
  apply abs_le.mpr
  constructor <;> linarith

theorem piApprox_error (t : ℕ) : |(piApprox t : ℝ) - π| ≤ (1 / 2 : ℝ) ^ t :=
  (piApprox_guard t).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

theorem piApprox_pos (t : ℕ) : 0 < piApprox t := by
  apply (Rat.cast_pos (K := ℝ)).mp
  have h := (abs_le.mp (piApprox_error t)).1
  linarith [pi_gt_three, pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := t)]

theorem piApprox_le_four (t : ℕ) : piApprox t ≤ 4 := by
  have h := (abs_le.mp (piApprox_guard t)).2
  have h' : (1 / 2 : ℝ) ^ (t + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact_mod_cast (show (piApprox t : ℝ) ≤ 4 by linarith [pi_lt_d2])

/-- One rational floor followed by one natural square root. -/
def sqrtIndex (q : ℚ) (t : ℕ) : ℕ := Nat.sqrt ⌊q * (2 ^ t : ℚ) ^ 2⌋₊

theorem sqrtIndex_spec {q : ℚ} (hq : 0 ≤ q) (t : ℕ) :
    (sqrtIndex q t : ℚ) ^ 2 ≤ q * (2 ^ t : ℚ) ^ 2 ∧
    q * (2 ^ t : ℚ) ^ 2 < ((sqrtIndex q t : ℚ) + 1) ^ 2 := by
  let a := q * (2 ^ t : ℚ) ^ 2
  have ha : 0 ≤ a := by unfold a; positivity
  constructor
  · have h : ((Nat.sqrt ⌊a⌋₊ : ℚ)) ^ 2 ≤ (⌊a⌋₊ : ℚ) := by
      exact_mod_cast Nat.sqrt_le' ⌊a⌋₊
    exact h.trans (Nat.floor_le ha)
  · have h := Nat.lt_of_floor_lt (a := a) (Nat.lt_succ_sqrt' ⌊a⌋₊)
    push_cast at h
    exact h

/-- Use the upper endpoint of the dyadic cell so the approximation stays
positive even when the argument is arbitrarily close to zero. -/
def sqrtApprox (q : ℚ) (t : ℕ) : ℚ := ((sqrtIndex q t : ℚ) + 1) / 2 ^ t

theorem sqrtIndex_bounds {q : ℚ} (hq : 0 ≤ q) (t : ℕ) :
    (sqrtIndex q t : ℝ) ≤ √(q : ℝ) * 2 ^ t ∧
    √(q : ℝ) * 2 ^ t < (sqrtIndex q t : ℝ) + 1 := by
  have hq' : (0 : ℝ) ≤ q := Rat.cast_nonneg.mpr hq
  have hs := sqrtIndex_spec hq t
  have h₁ := (Rat.cast_le (K := ℝ)).mpr hs.1
  have h₂ := (Rat.cast_lt (K := ℝ)).mpr hs.2
  push_cast at h₁ h₂
  rw [← sqrt_sq (show (0 : ℝ) ≤ 2 ^ t by positivity), ← sqrt_mul hq']
  exact ⟨(Real.le_sqrt (by positivity) (by positivity)).mpr h₁,
    (Real.sqrt_lt (by positivity) (by positivity)).mpr h₂⟩

theorem sqrtApprox_bounds {q : ℚ} (hq : 0 ≤ q) (t : ℕ) :
    √(q : ℝ) < (sqrtApprox q t : ℝ) ∧
    (sqrtApprox q t : ℝ) ≤ √(q : ℝ) + (1 / 2 : ℝ) ^ t := by
  have h := sqrtIndex_bounds hq t
  have h2 : (0 : ℝ) < 2 ^ t := by positivity
  unfold sqrtApprox
  push_cast
  rw [lt_div_iff₀ h2, div_le_iff₀ h2, div_pow, one_pow, add_mul, div_mul_cancel₀ _ h2.ne']
  exact ⟨h.2, add_le_add_left h.1 _⟩

theorem sqrtApprox_pos {q : ℚ} (hq : 0 < q) (t : ℕ) : 0 < sqrtApprox q t :=
  (Rat.cast_pos (K := ℝ)).mp ((sqrt_nonneg _).trans_lt (sqrtApprox_bounds hq.le t).1)

theorem sqrtApprox_error {q : ℚ} (hq : 0 < q) (t : ℕ) :
    |(sqrtApprox q t : ℝ) - √(q : ℝ)| ≤ (1 / 2 : ℝ) ^ t := by
  have h := sqrtApprox_bounds hq.le t
  rw [abs_of_pos (sub_pos.mpr h.1)]
  linarith [h.2]

/-- Applying the same procedure to the reciprocal avoids loss of precision
from inverting an approximate square root. -/
def invSqrtApprox (q : ℚ) (t : ℕ) : ℚ := sqrtApprox q⁻¹ t

theorem invSqrtApprox_pos {q : ℚ} (hq : 0 < q) (t : ℕ) : 0 < invSqrtApprox q t :=
  sqrtApprox_pos (inv_pos.mpr hq) t

theorem invSqrtApprox_bounds {q : ℚ} (hq : 0 < q) (t : ℕ) :
    (√(q : ℝ))⁻¹ < (invSqrtApprox q t : ℝ) ∧
    (invSqrtApprox q t : ℝ) ≤ (√(q : ℝ))⁻¹ + (1 / 2 : ℝ) ^ t := by
  simpa only [invSqrtApprox, Rat.cast_inv, sqrt_inv] using
    sqrtApprox_bounds (inv_pos.mpr hq).le t

theorem invSqrtApprox_error {q : ℚ} (hq : 0 < q) (t : ℕ) :
    |(invSqrtApprox q t : ℝ) - (√(q : ℝ))⁻¹| ≤ (1 / 2 : ℝ) ^ t := by
  simpa only [invSqrtApprox, Rat.cast_inv, sqrt_inv] using
    sqrtApprox_error (inv_pos.mpr hq) t

end DLog.Constants
