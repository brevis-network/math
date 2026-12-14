import BinaryTwo.Basic
import BinaryHermite.Isolation

/-!
# Quarter-period isolation for the two-polynomial system

The expansion and root-of-unity coefficient argument do not depend
on the larger constants in the Hermite method. The degree bounds
here are those of the two-polynomial method. Both sides use the
common shift by s to avoid Laurent polynomials.
-/

namespace BinaryTwo.Isolation

open Polynomial Finset
open BinaryHermite (U V UnitsAt)
open BinaryHermite.Isolation (expanded expanded_degree expanded_eval coeff_of_values)

variable {K : Type*} [Field K] {d s : ℕ} {μ : Finset K}

private theorem dyadic (hs : ∃ a : ℕ, s=2^a) : s=2^s.log2 := by
  obtain ⟨a,rfl⟩ := hs
  rw [Nat.log2_two_pow]

private theorem low (hs : ∃ a : ℕ, s=2^a) (η c : K) {z : K} (hz : z≠0) :
    (U s η c).eval z = z^s * (η + ∑ i ∈ range s.log2, (z^(2^i)+(c/z)^(2^i))) := by
  rw [U,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_finsetSum,mul_add,Finset.mul_sum]
  congr 1
  · rw [mul_comm]
  · apply sum_congr rfl
    intro i hi
    have hb : 2^i ≤ s :=
      (Nat.pow_le_pow_right (by decide : 0<2) (mem_range.mp hi).le).trans (dyadic hs).ge
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]
    rw [pow_sub₀ z hz hb,pow_add,div_pow]
    ring

private theorem high (hs : ∃ a : ℕ, s=2^a) (c : K) {z : K} (hz : z≠0)
    (hp : z^(s*s-1)=1) :
    (V s s c).eval z =
      ∑ i ∈ range s.log2, (z^(2^(s.log2+i))+(c/z)^(2^(s.log2+i))) := by
  rw [V,eval_finsetSum]
  apply sum_congr rfl
  intro i hi
  have ht : 2^i < s :=
    (Nat.pow_lt_pow_right (by decide : 1<2) (mem_range.mp hi)).trans_eq (dyadic hs).symm
  have hb : 2^i*s ≤ s*s-1 :=
    Nat.le_sub_one_of_lt (Nat.mul_lt_mul_of_pos_right ht (Nat.zero_lt_of_lt ht))
  have he : 2^(s.log2+i) = 2^i*s := by rw [pow_add,← dyadic hs,mul_comm]
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,he]
  rw [pow_sub₀ z hz hb,hp,div_pow]
  ring

/-- Shifted trace evaluation with the common radix s for the two
halves. This equality needs no restriction on η or c. -/
theorem trace_eval (hs : ∃ a : ℕ, s=2^a) (η c : K) {z : K} (hz : z≠0)
    (hp : z^(s*s-1)=1) :
    ((U s η c).eval z + z^s*(V s s c).eval z) * z =
      z^(s+1) * (η + ∑ i ∈ range (s.log2+s.log2), (z^(2^i)+(c/z)^(2^i))) := by
  rw [low hs η c hz,high hs c hz hp,Finset.sum_range_add,pow_succ]
  ring

section Separation

variable {q m Q n : ℕ} {D : K[X]}

private theorem half_bound (hm : q=2^m) {i : ℕ} (hi : i<m) : 2^i ≤ q/2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
  rw [← pow_succ,hm]
  exact Nat.pow_le_pow_right (by decide) hi

private theorem degree_shift (a : ℕ) (D : K[X]) :
    (X^a * D).natDegree ≤ a+D.natDegree := by
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]

private theorem power_quotient (hm : q=2^m) {j : ℕ} (hj : j≤m) :
    2^(m-j)=q/2^j := by
  symm
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  rw [← pow_add,Nat.sub_add_cancel hj,hm]

private theorem shift_zero {a : ℕ} (h : a+D.natDegree < n ∨ n < a) :
    (X^a*D).coeff n=0 := by
  rcases h with h|h
  · exact coeff_eq_zero_of_natDegree_lt ((degree_shift _ _).trans_lt h)
  · rw [coeff_X_pow_mul',if_neg h.not_ge]

/-- Before comparing functions, only the quarter-period term in the
expanded trace can have support in this band. -/
theorem separated_coeff (hm : q=2^m) (hq : 16 ≤ q) (η c : K)
    (lo : Q+q/8+1+D.natDegree < n) (hi : n < Q+q/2) :
    (expanded q m Q η c D).coeff n = (X^(Q+q/4+1)*D).coeff n := by
  have hm₀ : 4≤m := by
    by_contra! hb
    have ht : 2^m ≤ (2:ℕ)^3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have he₂ : 2^(m-1) = q/2 := power_quotient hm (by omega)
  have he₄ : 2^(m-2) = q/4 := power_quotient hm (by omega)
  have he₈ : 2^(m-3) = q/8 := power_quotient hm (by omega)
  have hneg (i : ℕ) (hi : i<m) :
      (C (c^(2^i)) * (X^(Q+(q-1-2^i)+1)*D)).coeff n = 0 := by
    have hb := half_bound hm hi
    rw [coeff_C_mul,shift_zero (Or.inr (by omega)),mul_zero]
  have he : (X^(Q+1)*D).coeff n = 0 := shift_zero (Or.inl (by omega))
  rw [expanded,coeff_add,coeff_C_mul,he,mul_zero,zero_add,finsetSum_coeff,
    sum_eq_single_of_mem (m-2) (mem_range.mpr (by omega))]
  · rw [coeff_add,hneg _ (by omega),add_zero,he₄]
  · intro i hmi hne
    rw [coeff_add,hneg _ (mem_range.mp hmi),add_zero]
    apply shift_zero
    rcases lt_or_gt_of_ne hne with h|h
    · have ht : 2^i ≤ (2:ℕ)^(m-3) := Nat.pow_le_pow_right (by decide) (by omega)
      exact Or.inl (by omega)
    · have ht : 2^(m-1) ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
      exact Or.inr (by omega)

end Separation

/-- The trace interval extends from one above the last possible
contribution at q/8 through one below the first negative contribution. -/
theorem isolate (p : Size d s)
    (M : UnitsAt (s*s) μ) (η c : K) (Z W : K[X])
    (hZ : Z.natDegree ≤ s*s+2*s) (hW : W.natDegree ≤ 2*d*s)
    (he : ∀ z∈μ, Z.eval z = ((U s η c).eval z + z^s*(V s s c).eval z) * z * W.eval z)
    (i : ℕ) (lo : s+s*s/8+2*d*s+2 ≤ i) (hi : i ≤ s+s*s/2-1) :
    Z.coeff i = (X^(s+s*s/4+1)*W).coeff i := by
  obtain ⟨hd,hs,hp⟩ := p
  have hm : s*s = 2^(s.log2+s.log2) := by rw [pow_add,← dyadic hp]
  have hb := Nat.mul_le_mul_right s hs
  have hds := Nat.mul_le_mul_right s hd
  rw [Nat.mul_assoc] at hb hW lo
  have hF := expanded_degree hm s η c W
  have hpow (z : K) (hz : z∈μ) : z^(s*s-1)=1 := by
    apply mul_right_cancel₀ (M.nz _ hz)
    rw [← pow_succ,Nat.sub_add_cancel (by omega),M.fixed z hz,one_mul]
  have hval (z : K) (hz : z∈μ) :
      Z.eval z=(expanded (s*s) (s.log2+s.log2) s η c W).eval z := by
    rw [he z hz,trace_eval hp η c (M.nz _ hz) (hpow z hz),
      expanded_eval hm _ _ _ _ (M.nz _ hz) (hpow z hz)]
  exact (coeff_of_values μ id (fun _ _ _ _ e => e) M.card hpow hval
    (show i < s*s-1 by omega) (by omega) (by omega)).trans
      (separated_coeff hm (by omega) η c (by omega) (by omega))

end BinaryTwo.Isolation
