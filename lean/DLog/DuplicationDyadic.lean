import DLog.Elementary
import DLog.DuplicationError

/-!
# Dyadic arithmetic for normalized theta duplication

Rational pairs represent complex numbers. Nearest rounding in both coordinates
costs at most three quarters of a grid unit in complex norm. Squaring and division
use these bounds for intermediate and final roundings.
-/

namespace DLog.DuplicationTable

open DLog.Precision (eps eps_pos)
open DLog.RationalInput (value)

abbrev Pair := ℚ × ℚ

def times (a : ℚ) (z : Pair) : Pair := (a * z.1, a * z.2)

def quotient (z : Pair) (a : ℚ) : Pair := (z.1 / a, z.2 / a)

theorem value_times (a : ℚ) (z : Pair) :
    value (times a z) = ((a : ℝ) : ℂ) * value z := by
  apply Complex.ext <;> simp [times, value]

theorem value_quotient (z : Pair) (a : ℚ) :
    value (quotient z a) = value z / ((a : ℝ) : ℂ) := by
  rw [Complex.div_ofReal]
  apply Complex.ext <;> simp [quotient, value]

theorem value_sum {ι : Type*} (s : Finset ι) (z : ι → Pair) :
    value (∑ i ∈ s, z i) = ∑ i ∈ s, value (z i) := by
  apply Complex.ext <;>
    simp only [value, Prod.fst_sum, Prod.snd_sum, Rat.cast_sum, Complex.re_sum, Complex.im_sum]

/-- Nearest dyadic with denominator `2^p`. -/
def grid (p : ℕ) (a : ℚ) : ℚ := (round (a * 2 ^ p) : ℚ) / 2 ^ p

def roundPair (p : ℕ) (z : Pair) : Pair := (grid p z.1, grid p z.2)

theorem eps_add (p k : ℕ) : eps (p + k) = eps p / 2 ^ k := by
  rw [eps, eps, pow_add, div_pow, div_pow, one_pow, one_pow]
  ring

theorem grid_error (p : ℕ) (a : ℚ) :
    |(a : ℝ) - (grid p a : ℝ)| ≤ eps p / 2 := by
  have h : 0 < (2 : ℝ) ^ p := by positivity
  rw [grid, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat,
    ← Rat.round_cast (α := ℝ), Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
    sub_div' h.ne', abs_div, abs_of_pos h]
  calc
    _ ≤ (1 / 2 : ℝ) / 2 ^ p := div_le_div_of_nonneg_right (abs_sub_round _) h.le
    _ = _ := by rw [eps, div_pow, one_pow]; ring

private theorem pair_bound {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hx : |z.re| ≤ r / 2)
    (hy : |z.im| ≤ r / 2) : ‖z‖ ≤ 3 / 4 * r := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hx' hy'
  nlinarith [sq_nonneg r]

theorem roundPair_error (p : ℕ) (z : Pair) :
    ‖value z - value (roundPair p z)‖ ≤ 3 / 4 * eps p := by
  apply pair_bound (eps_pos p).le
  · exact grid_error p z.1
  · exact grid_error p z.2

/-- Integer square root of a scaled rational floor. Negative inputs
are treated as zero, consistently with `Real.sqrt`. -/
def root (p : ℕ) (q : ℚ) : ℚ :=
  (Constants.sqrtIndex (max q 0) p : ℚ) / 2 ^ p

theorem root_error (p : ℕ) (q : ℚ) :
    |(root p q : ℝ) - Real.sqrt (q : ℝ)| ≤ eps p := by
  have hs : Real.sqrt (q : ℝ) = Real.sqrt ((max q 0 : ℚ) : ℝ) := by
    rcases le_total q 0 with h | h
    · rw [max_eq_right h, Rat.cast_zero, Real.sqrt_zero,
        Real.sqrt_eq_zero_of_nonpos (by exact_mod_cast h)]
    · rw [max_eq_left h]
  obtain ⟨hlo, hhi⟩ := Constants.sqrtIndex_bounds (le_max_right q 0) p
  have h : 0 < (2 : ℝ) ^ p := by positivity
  rw [hs, root]
  push_cast at hlo hhi ⊢
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ h).mpr hlo)), neg_sub, eps,
    div_pow, one_pow, sub_le_iff_le_add, ← add_div, le_div_iff₀ h, add_comm]
  exact hhi.le

def clipMass (u : ℕ) (a : ℚ) : ℚ := max 1 (min (2 ^ u) a)

theorem clipMass_cast (u : ℕ) (a : ℚ) :
    (clipMass u a : ℝ) = DuplicationError.clip (2 ^ u) (a : ℝ) := by
  simp [clipMass, DuplicationError.clip]

end DLog.DuplicationTable
