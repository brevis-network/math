import Mathlib.Algebra.Polynomial.Expand

/-!
# Separating the low base-r digit of a polynomial exponent

The block indexed by u consists of the coefficients at k r + u.
Both the decomposition and the degree bounds hold over any commutative
semiring and require no hypothesis on the characteristic.
-/

noncomputable section

namespace BinaryHermite

open Polynomial Finset

variable {K : Type*} [CommSemiring K] {r u t : ℕ}

/-- The u-th coefficient polynomial in the variable X^r. -/
def block (r u : ℕ) (P : K[X]) : K[X] :=
  ∑ k ∈ range (P.natDegree + 1), monomial k (P.coeff (k*r+u))

theorem block_coeff (hr : 0 < r) (u k : ℕ) (P : K[X]) :
    (block r u P).coeff k = P.coeff (k*r + u) := by
  simp only [block, finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range]
  split
  · rfl
  · symm
    apply coeff_eq_zero_of_natDegree_lt
    have := Nat.le_mul_of_pos_right k hr
    omega

/-- Vanishing of high coefficients of the input transfers to each block. -/
theorem block_degree (hr : 0 < r) (u : ℕ) {P : K[X]} (hP : P.natDegree < t*r) :
    (block r u P).natDegree < t := by
  have ht := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hP)
  have hb : (block r u P).natDegree ≤ t-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [block_coeff hr]
    exact coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le hP ((Nat.mul_le_mul_right r (show t ≤ k by omega)).trans (Nat.le_add_right _ _)))
  omega

/-- Equality of polynomials, not just equality of their evaluations. -/
theorem block_decomp (hr : 0 < r) (P : K[X]) :
    P = ∑ u ∈ range r, expand K r (block r u P) * X^u := by
  ext n
  rw [finsetSum_coeff, sum_eq_single_of_mem (n%r) (mem_range.mpr (Nat.mod_lt _ hr))]
  · have hd : n - n%r = n/r*r := by
      rw [mul_comm]
      have := Nat.div_add_mod n r
      omega
    rw [coeff_mul_X_pow', if_pos (Nat.mod_le _ _), hd, coeff_expand_mul hr,
      block_coeff hr, mul_comm (n/r), Nat.div_add_mod]
  · intro i hi hne
    rw [coeff_mul_X_pow']
    split
    · rename_i hin
      have hn : ¬ r ∣ n-i := by
        rintro ⟨k,hk⟩
        have h : n = r*k+i := by omega
        apply hne
        rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hi)]
      rw [coeff_expand hr, if_neg hn]
    · rfl

theorem block_eval (hr : 0 < r) (P : K[X]) (z : K) :
    P.eval z = ∑ u ∈ range r, (block r u P).eval (z^r) * z^u := by
  conv_lhs => rw [block_decomp hr P]
  simp only [eval_finsetSum, eval_mul, expand_eval, eval_pow, eval_X]

/-- A common factor in the blocks lifts by substituting X^r. -/
theorem block_dvd (hr : 0 < r) {B P : K[X]}
    (h : ∀ u < r, B ∣ block r u P) : expand K r B ∣ P := by
  rw [block_decomp hr P]
  apply Finset.dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_left (map_dvd (expand K r) (h i (mem_range.mp hi))) _

end BinaryHermite
