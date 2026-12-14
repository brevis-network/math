import BinaryHermite.Fold

/-!
# Complementary powers and the trace-weighted product

The polynomial H contains the high digits, and its complementary
product J clears a denominator by multiplication. The polynomial B
already includes the leading X from the folded high trace. The second
shift by X^Q matches the normalization used for U.
-/

noncomputable section

namespace BinaryHermite.Product

open Polynomial Finset

variable {K : Type*} [Field K] {d r Q h : ℕ} {μ : Finset K}

/-- Multiplication by the complementary powers clears H. -/
theorem powers_mul (_p : Size d r Q h) (b : Fin d → K) (y : Fin d → ℕ)
    (hy : ∀ i, y i < Q) :
    powers b y * powers b (fun i => Q-y i) = F b ^ Q := by
  rw [powers,powers,F,← prod_mul_distrib,← prod_pow]
  exact prod_congr rfl fun i _ => by rw [← pow_add,Nat.add_sub_of_le (hy i).le]

theorem factor_degree (a : K) : (factor a).natDegree ≤ 1 := by
  unfold factor
  exact (natDegree_add_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

theorem powers_degree_of_le (b : Fin d → K) (y : Fin d → ℕ) (hy : ∀ i, y i ≤ Q) :
    (powers b y).natDegree ≤ d*Q := by
  refine (natDegree_prod_le _ _).trans ?_
  have hp (i : Fin d) : (factor (b i) ^ y i).natDegree ≤ Q := by
    refine natDegree_pow_le.trans ?_
    exact (Nat.mul_le_mul (hy i) (factor_degree _)).trans_eq (Nat.mul_one _)
  exact (sum_le_card_nsmul univ _ Q (fun i _ => hp i)).trans_eq
    (by rw [card_univ,Fintype.card_fin,smul_eq_mul])

theorem powers_degree (_p : Size d r Q h) (b : Fin d → K) (y : Fin d → ℕ)
    (hy : ∀ i, y i < Q) : (powers b y).natDegree ≤ d*Q :=
  powers_degree_of_le b y fun i => (hy i).le

theorem complement_degree (_p : Size d r Q h) (b : Fin d → K) (y : Fin d → ℕ)
    (_hy : ∀ i, y i < Q) :
    (powers b (fun i => Q-y i)).natDegree ≤ d*Q :=
  powers_degree_of_le b _ fun _ => Nat.sub_le _ _

/-- The translated low trace has no exponent greater than 2Q. -/
theorem U_degree (Q : ℕ) (η c : K) : (U Q η c).natDegree ≤ 2*Q := by
  unfold U
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    omega
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    have hQ : Q ≠ 0 := by
      intro h
      subst Q
      simp at hi
    have hb : 2^i ≤ Q :=
      (Nat.pow_le_pow_right (by decide) (mem_range.mp hi).le).trans (Nat.log2_self_le hQ)
    apply (natDegree_add_le _ _).trans
    apply max_le
    · rw [natDegree_X_pow]
      omega
    · apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_X_pow]
      exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left Q (by decide))

theorem G_degree_of_le (p : Size d r Q h) (η c : K) (H A B : K[X])
    (hH : H.natDegree ≤ d*Q) (hA : A.natDegree ≤ (r-1)*Q+2*d-1)
    (hB : B.natDegree ≤ (r-1)*Q+2*d+1) :
    (H * (U Q η c * (X*A) + X^Q*B)).natDegree ≤ r*Q+2*d*Q+Q := by
  have hU := U_degree Q η c
  have hd := p.hd
  have hr : 0 < r := by have := p.hr; omega
  have hQ : 2*d+1 ≤ Q := by have := p.hQ; omega
  have hrq : (r-1)*Q+Q=r*Q := by
    rw [← Nat.succ_mul,show (r-1).succ = r by omega]
  have hdq : Q ≤ d*Q := Nat.le_mul_of_pos_left _ (by omega)
  have h₁ : (U Q η c*(X*A)).natDegree ≤ r*Q+Q+2*d := by
    refine natDegree_mul_le.trans ((Nat.add_le_add hU natDegree_mul_le).trans ?_)
    rw [natDegree_X]
    omega
  have h₂ : (X^Q*B).natDegree ≤ r*Q+2*d+1 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    omega
  refine natDegree_mul_le.trans ((Nat.add_le_add hH
    ((natDegree_add_le _ _).trans (max_le_max h₁ h₂))).trans ?_)
  rw [Nat.mul_assoc 2 d Q]
  omega

/-- Degree estimate in the notation of the isolated coefficient block. -/
theorem G_degree (p : Size d r Q h) (b : Fin d → K) (y : Fin d → ℕ)
    (hy : ∀ i, y i < Q) (η c : K) (A B : K[X])
    (hA : A.natDegree ≤ (r-1)*Q+2*d-1) (hB : B.natDegree ≤ (r-1)*Q+2*d+1) :
    (powers b y * (U Q η c * (X*A) + X^Q*B)).natDegree ≤ r*Q+2*d*Q+Q :=
  G_degree_of_le p η c _ A B (powers_degree p b y hy) hA hB

/-- The sparse product identity is only needed at the points where
the shifted trace does not vanish. -/
theorem G_eval (M : UnitsAt (r*Q) μ) (η c : K) (H A B D : K[X])
    (hB : ∀ z : K, z ≠ 0 → z^(r*Q) = z →
      B.eval z = (V r Q c).eval z * (z*A.eval z))
    (hD : ∀ z ∈ μ, (U Q η c).eval z + z^Q*(V r Q c).eval z ≠ 0 →
      D.eval z = H.eval z * A.eval z) :
    ∀ z ∈ μ, (H * (U Q η c * (X*A) + X^Q*B)).eval z =
      ((U Q η c).eval z + z^Q*(V r Q c).eval z) * z * D.eval z := by
  intro z hz
  have he : (H * (U Q η c * (X*A) + X^Q*B)).eval z =
      ((U Q η c).eval z + z^Q*(V r Q c).eval z) * z * (H.eval z * A.eval z) := by
    rw [eval_mul,eval_add,eval_mul,eval_mul,eval_X,eval_mul,eval_pow,eval_X,
      hB z (M.nz z hz) (M.fixed z hz)]
    ring
  rw [he]
  by_cases hm : (U Q η c).eval z + z^Q*(V r Q c).eval z = 0
  · rw [hm,zero_mul,zero_mul,zero_mul]
  · rw [hD z hz hm]

end BinaryHermite.Product
