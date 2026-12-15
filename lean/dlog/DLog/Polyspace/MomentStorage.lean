import DLog.Polyspace.MomentSplit

/-!
# Sizes of intermediate integers in binary splitting

Every contiguous subinterval of the moment vector satisfies the same
bound, independent of its position or of the order of the splits.
It controls the numerators, the power of the scalar numerator and the
denominator multiplier held by the evaluator.
-/

namespace DLog.MomentStorage

open ModularIntegral IntegralError MomentSplit MomentDenominator
open MomentTable (modulusBits guardFactor encoding_size)

structure Bounded (K : ℕ) (x : Segment) : Prop where
  num : ‖asComplex (whole x.num)‖ ≤ 2^K
  gain : |(x.gain : ℝ)| ≤ 2^K
  align : (x.align : ℝ) ≤ 2^K

theorem combine {K L : ℕ} {x y : Segment} (hx : Bounded K x) (hy : Bounded L y) :
    Bounded (K+L+1) (join x y) := by
  constructor
  · simp only [join, map_add, map_mul, map_natCast, map_intCast]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_intCast,
      pow_succ, mul_two, pow_add]
    refine add_le_add (mul_le_mul hx.num hy.align (by positivity) (by positivity)) ?_
    rw [mul_comm]
    exact mul_le_mul hx.gain hy.num (by positivity) (by positivity)
  · simp only [join, Int.cast_mul, abs_mul]
    rw [pow_succ, pow_add]
    exact (mul_le_mul hx.gain hy.gain (by positivity) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (by norm_num))
  · simp only [join, Nat.cast_mul]
    rw [pow_succ, pow_add]
    exact (mul_le_mul hx.align hy.align (by positivity) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (by norm_num))

theorem intervals {N L : ℕ} {t : ℕ → Segment} (h : ∀ j < N, Bounded L (t j))
    (lo n : ℕ) (hn : lo+n ≤ N) : Bounded (n*(L+1)) (MomentSplit.split t lo n) := by
  rw [split_eq]
  induction n with
  | zero =>
    rw [linear]
    constructor <;> simp [empty]
  | succ n ih =>
    rw [linear, Nat.succ_mul, ← Nat.add_assoc]
    exact combine (ih (by omega)) (h _ (by omega))

def encoded (p : Leaf) : ℕ → Whole :=
  rows (MomentTable.compute p) (coefficientDen p) (axisDen p.degree ^ p.dim)

theorem encoded_bound (p : Leaf) {j : ℕ} (hj : j ≤ p.degree) :
    ‖asComplex (whole (encoded p j))‖ ≤ 2^modulusBits p := by
  let D := axisDen p.degree ^ p.dim
  let S := coefficientDen p
  have hrow : D * S^j * j.factorial ≤ shared p :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (coefficientDen_pos p) hj))
      (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_dvd_factorial hj))
  have hr : ((D : ℝ) * S^j * j.factorial) * guardFactor p ≤ 2^modulusBits p := by
    exact_mod_cast (Nat.mul_le_mul_right (guardFactor p) hrow).trans (encoding_size p)
  rw [encoded, rows_eq p (dvd_refl _) (dvd_refl _) hj, map_mul, norm_mul]
  simp only [map_mul, map_natCast, map_pow, norm_mul, norm_pow, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (MomentTable.moment_bound p hj) (by positivity)).trans hr

theorem input_size (p : Leaf) {r : ℚ} {L : ℕ} (ha : |r.num| ≤ (2:ℤ)^L)
    (hb : r.den ≤ 2^L) {j : ℕ} (hj : j ≤ p.degree) :
    Bounded (p.degree + modulusBits p + L)
      (entry (encoded p) r.num r.den (coefficientDen p) j) := by
  constructor
  · exact (encoded_bound p hj).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · have h : |(r.num : ℝ)| ≤ 2^L := by exact_mod_cast ha
    exact h.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · by_cases hz : j = 0
    · simp [entry, hz]
    have h₁ : coefficientDen p ≤ shared p := by
      refine (Nat.le_self_pow (show p.degree ≠ 0 by omega) _).trans ?_
      exact (Nat.le_mul_of_pos_left _
        (pow_pos (axisDen_pos p.degree) p.dim)).trans (Nat.le_mul_of_pos_right _
          (Nat.factorial_pos _))
    have h₂ : coefficientDen p ≤ 2^modulusBits p :=
      h₁.trans ((Nat.le_mul_of_pos_right _ (show 0 < guardFactor p by
        unfold guardFactor; positivity)).trans (encoding_size p))
    have h₃ : j * coefficientDen p * r.den ≤ 2^(p.degree + modulusBits p + L) := by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (hj.trans Nat.lt_two_pow_self.le) h₂) hb
    change ((j * coefficientDen p * r.den : ℕ) : ℝ) ≤ _
    exact_mod_cast h₃

/-- Includes every internal node, including the two halves of an odd
segment. The size bound is linear in the number of its rows. -/
theorem main (p : Leaf) {ℓ : ℕ} (hℓ : 0 < ℓ) (lo n : ℕ) (hn : lo+n ≤ p.degree+1) :
    let r := dyadicPi ℓ
    Bounded (n * (p.degree + modulusBits p + 2*(256*ℓ) + 1))
      (MomentSplit.split (entry (encoded p) r.num r.den (coefficientDen p)) lo n) := by
  intro r
  have h := (FaceHeight.pi_height hℓ).within
  have hr : ((dyadicPi ℓ : Exact)).re = dyadicPi ℓ := by
    have H := congrArg Complex.re (map_ratCast asComplex (dyadicPi ℓ))
    rw [Complex.ratCast_re] at H
    exact Rat.cast_injective (α := ℝ) H
  have ha := h.2.1
  have hb := h.1.1
  rw [hr] at ha hb
  exact intervals (fun _ hj => input_size p (r := r) ha hb (Nat.le_of_lt_succ hj)) lo n hn

end DLog.MomentStorage
