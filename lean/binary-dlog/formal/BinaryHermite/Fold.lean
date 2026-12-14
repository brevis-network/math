import BinaryHermite.Basic
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.OrderOfElement

/-!
# Folding the high trace powers against a sparse polynomial

Use the polynomial representative of the high trace in which the negative
powers have already been shifted by q−1. The product V(X) X A(X) is then
an ordinary polynomial. Reducing each exponent modulo q−1 requires at
most one subtraction. That subtraction increases its residue modulo Q
by one, which yields the required sparse support and degree bound.
-/

noncomputable section

namespace BinaryHermite.Fold

open Polynomial Finset

variable {K : Type*} [Field K] {r Q d q n k M : ℕ} {A V P R : K[X]}

/-- Fold every monomial, allowing contributions to cancel. -/
def reduce (M : ℕ) (P : K[X]) : K[X] :=
  ∑ i ∈ P.support, C (P.coeff i) * X^(i%M)

theorem reduce_eval (P : K[X]) {z : K} (hz : z^M=1) :
    (reduce M P).eval z = P.eval z := by
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [reduce,eval_finsetSum,eval_finsetSum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [eval_mul,eval_mul,eval_pow,eval_pow,eval_X,pow_eq_pow_of_modEq (Nat.mod_modEq i M) hz]

theorem reduce_support (hn : n ∈ (reduce M P).support) :
    ∃ i ∈ P.support, n = i%M := by
  rw [mem_support_iff,reduce,finsetSum_coeff] at hn
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact ⟨i,hi,mem_support_C_mul_X_pow (mem_support_iff.mpr hne)⟩

theorem mul_support (hn : n ∈ (P*R).support) :
    ∃ i ∈ P.support, ∃ j ∈ R.support, i+j=n := by
  rw [mem_support_iff,coeff_mul] at hn
  obtain ⟨⟨i,j⟩,hij,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact ⟨i,mem_support_iff.mpr (left_ne_zero_of_mul hne),
    j,mem_support_iff.mpr (right_ne_zero_of_mul hne),mem_antidiagonal.mp hij⟩

private theorem add_one_mod (x : ℕ) (hx : x%Q+1 < Q) :
    (x+1)%Q = x%Q+1 := by
  rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt hx]

/-- At positive high shifts the low exponent increases by one.
At the chosen representatives of negative shifts it stays unchanged. -/
theorem shifted_low (hQ : 2*d+2 ≤ Q) (hn : n%Q < 2*d)
    (hk : Q ∣ k ∨ Q ∣ k+1) : (k+(1+n))%Q < 2*d+1 := by
  rcases hk with hk|hk
  · have he := (Nat.modEq_zero_iff_dvd.mpr hk).add_right (1+n)
    rw [Nat.ModEq,zero_add] at he
    rw [he,Nat.add_comm 1 n,add_one_mod _ (by omega)]
    omega
  · have he := (Nat.modEq_zero_iff_dvd.mpr hk).add_right n
    rw [Nat.ModEq,zero_add,Nat.add_assoc] at he
    rw [he]
    omega

/-- Exactly one wrap is possible. Since Q divides q, subtracting
q−1 shifts the low residue up by one. -/
theorem wrapped_low {e : ℕ} (hq : Q ∣ q) (hQ : 2*d+2 ≤ Q)
    (he : e < 2*(q-1)) (hlo : e%Q < 2*d+1) :
    (e%(q-1))%Q < 2*d+2 := by
  by_cases h : e < q-1
  · rw [Nat.mod_eq_of_lt h]
    omega
  have heq := (Nat.modEq_zero_iff_dvd.mpr hq).add_left (e-(q-1))
  rw [Nat.ModEq,add_zero,show e-(q-1)+q=e+1 by omega] at heq
  rw [Nat.mod_eq_sub_mod (by omega : e ≥ q-1),
    Nat.mod_eq_of_lt (by omega : e-(q-1) < q-1),← heq,add_one_mod _ (by omega)]
  omega

/-- The sparse high powers may include both signs. -/
def High (q Q : ℕ) (V : K[X]) : Prop :=
  ∀ k ∈ V.support, k ≤ q-1 ∧ (Q ∣ k ∨ Q ∣ k+1)

/-- The folded product already includes the leading X. -/
def product (q : ℕ) (V A : K[X]) := reduce (q-1) (V*(X*A))

theorem product_eval (V A : K[X]) {z : K} (hz : z^(q-1)=1) :
    (product q V A).eval z = V.eval z * (z*A.eval z) := by
  rw [product,reduce_eval _ hz,eval_mul,eval_mul,eval_X]

theorem product_support (hr : 0 < r) (hq : q=r*Q) (hQ : 2*d+2 ≤ Q)
    (hV : High q Q V) (hA : ∀ i ∈ A.support, i%Q < 2*d)
    (hd : A.natDegree ≤ (r-1)*Q+2*d-1) (hn : n ∈ (product q V A).support) :
    n%Q < 2*d+2 ∧ n ≤ (r-1)*Q+2*d+1 := by
  obtain ⟨e,he,hn'⟩ := reduce_support hn
  obtain ⟨k,hk,j,hj,he'⟩ := mul_support he
  obtain ⟨u,hu,i,hi,hj'⟩ := mul_support hj
  rw [support_X,mem_singleton] at hu
  subst u j e n
  obtain ⟨hk₁,hk₂⟩ := hV k hk
  have hi' := (le_natDegree_of_mem_supp _ hi).trans hd
  have hqr : (r-1)*Q+Q = q := by rw [← Nat.succ_mul,show (r-1).succ = r by omega,hq]
  have hdiv : Q ∣ q := hq ▸ dvd_mul_left _ _
  have hrange := hA i hi
  have hlo := wrapped_low (e := k+(1+i)) hdiv hQ (by omega) (shifted_low hQ hrange hk₂)
  refine ⟨hlo,?_⟩
  let t := (k+(1+i))%(q-1)
  have ht : t < q-1 := Nat.mod_lt _ (by omega)
  have hm : t/Q < r := (Nat.div_lt_iff_lt_mul (by omega : 0 < Q)).mpr (by omega)
  have hh := Nat.mul_le_mul_right Q (by omega : t/Q ≤ r-1)
  rw [Nat.mul_comm (t/Q) Q] at hh
  have := Nat.div_add_mod t Q
  change t%Q < 2*d+2 at hlo
  change t ≤ (r-1)*Q+2*d+1
  omega

theorem product_degree (hr : 0 < r) (hq : q=r*Q) (hQ : 2*d+2 ≤ Q)
    (hV : High q Q V) (hA : ∀ i ∈ A.support, i%Q < 2*d)
    (hd : A.natDegree ≤ (r-1)*Q+2*d-1) :
    (product q V A).natDegree ≤ (r-1)*Q+2*d+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra h
  exact hn.not_ge (product_support hr hq hQ hV hA hd (mem_support_iff.mpr h)).2

/-- The sparse exponents of both halves of the high trace. -/
theorem high_V (hr : 0 < r) (hQ : 0 < Q) (c : K) :
    High (r*Q) Q (BinaryHermite.V r Q c) := by
  intro k hk
  rw [mem_support_iff,BinaryHermite.V,finsetSum_coeff] at hk
  obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hpow : 2^i < r :=
    (Nat.pow_lt_pow_right (by decide : (1:ℕ) < 2) (mem_range.mp hi)).trans_le
      (Nat.log2_self_le hr.ne')
  have hb : 2^i*Q < r*Q := Nat.mul_lt_mul_of_pos_right hpow hQ
  by_cases h : k = 2^i*Q
  · subst k
    exact ⟨by omega,Or.inl (dvd_mul_left Q _)⟩
  have hn : k = r*Q-1-2^i*Q := by
    by_contra h'
    rw [coeff_add,coeff_C_mul_X_pow,if_neg h'] at hi'
    simp [coeff_X_pow,h] at hi'
  refine ⟨by omega,Or.inr ?_⟩
  rw [show k+1 = r*Q-2^i*Q by omega]
  exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)

variable {h : ℕ}

/-- The representative used in the isolation argument. -/
def B (r Q : ℕ) (c : K) (A : K[X]) : K[X] :=
  product (r*Q) (BinaryHermite.V r Q c) A

theorem B_spec (p : Size d r Q h) (c : K) (A : K[X])
    (hW : W Q (2*d) A) (hdeg : A.natDegree ≤ (r-1)*Q+2*d-1) :
    W Q h (B r Q c A) ∧ (B r Q c A).natDegree ≤ (r-1)*Q+2*d+1 ∧
      ∀ z : K, z ≠ 0 → z^(r*Q) = z →
        (B r Q c A).eval z = (BinaryHermite.V r Q c).eval z * (z*A.eval z) := by
  have hd := p.hd
  have hr : 0 < r := by have := p.hr; omega
  have hQ : 2*d+2 ≤ Q := by have := p.hQ; omega
  have hA : ∀ i ∈ A.support, i%Q < 2*d :=
    fun i hi => hW i (mem_support_iff.mp hi)
  have hv := high_V hr (by omega : 0 < Q) c
  refine ⟨?_,product_degree hr rfl hQ hv hA hdeg,?_⟩
  · intro n hn
    exact (product_support hr rfl hQ hv hA hdeg (mem_support_iff.mpr hn)).1.trans_le p.low
  · intro z hz he
    have hp : z^(r*Q-1) = 1 := by
      apply mul_right_cancel₀ hz
      rw [← pow_succ,Nat.sub_add_cancel (Nat.mul_pos hr (by omega : 0 < Q)),he,one_mul]
    exact product_eval _ _ hp

theorem exists_B (p : Size d r Q h) (c : K) (A : K[X])
    (hW : W Q (2*d) A) (hdeg : A.natDegree ≤ (r-1)*Q+2*d-1) :
    ∃ B : K[X], W Q h B ∧ B.natDegree ≤ (r-1)*Q+2*d+1 ∧
      ∀ z : K, z ≠ 0 → z^(r*Q) = z →
        B.eval z = (BinaryHermite.V r Q c).eval z * (z*A.eval z) :=
  ⟨B r Q c A,B_spec p c A hW hdeg⟩

end BinaryHermite.Fold
