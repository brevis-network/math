import BinaryHermite.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Isolating the quarter-period coefficient block

Normalize negative exponents on the nonzero base field by replacing
T^(-b) with T^(q-1-b). Multiply both sides by the common shift T^Q.
The quarter-period term of the trace is isolated from the other
positive and negative powers, and a multiple of T^(q-1)-1 has zero
coefficients in the interior band under the given degree bounds.
-/

noncomputable section

namespace BinaryHermite.Isolation

open Polynomial Finset

variable {K : Type*} [Field K] {N q m r Q d n : ℕ} {G F D : K[X]}

/-- Equality on N distinct roots of unity gives equality of any
coefficient with no wraparound from above or below. -/
theorem coeff_of_values {ι : Type*} (s : Finset ι) (v : ι → K)
    (hi : Set.InjOn v s) (hc : s.card=N) (hp : ∀ i ∈ s, (v i)^N=1)
    (he : ∀ i ∈ s, G.eval (v i) = F.eval (v i)) (hn : n<N)
    (hG : G.natDegree < N+n) (hF : F.natDegree < N+n) :
    G.coeff n = F.coeff n := by
  let A : K[X] := X^N - C 1
  have hm : A.Monic := monic_X_pow_sub_C _ (by omega)
  have hdeg : A.degree = N := degree_X_pow_sub_C (by omega) _
  have hdvd : A ∣ G-F := by
    apply (modByMonic_eq_zero_iff_dvd hm).mp
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero s hi ?_ ?_
    · rw [hc,← hdeg]
      exact degree_modByMonic_lt _ hm
    · intro i hi'
      have ha : A.eval (v i)=0 := by unfold A; rw [eval_sub,eval_pow,eval_X,eval_C,hp i hi',sub_self]
      have h := congrArg (eval (v i)) (modByMonic_add_div (G-F) A)
      rwa [eval_add,eval_mul,ha,zero_mul,add_zero,eval_sub,he i hi',sub_self] at h
  obtain ⟨P,hP⟩ := hdvd
  rw [← sub_eq_zero,← coeff_sub,hP]
  by_cases hz : P=0
  · rw [hz,mul_zero,coeff_zero]
  have ht : (G-F).natDegree < N+n :=
    (natDegree_sub_le _ _).trans_lt (max_lt hG hF)
  rw [hP,natDegree_mul hm.ne_zero hz,show A.natDegree = N from natDegree_X_pow_sub_C] at ht
  unfold A
  rw [sub_mul,coeff_sub,coeff_X_pow_mul',if_neg (by omega),coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<n),mul_zero,sub_zero]

/-- The trace-weighted right-hand side with nonnegative exponents. -/
def expanded (q m Q : ℕ) (η c : K) (D : K[X]) : K[X] :=
  C η * (X^(Q+1)*D) + ∑ i ∈ range m,
    (X^(Q+2^i+1)*D + C (c^(2^i)) * (X^(Q+(q-1-2^i)+1)*D))

private theorem half_bound (hm : q=2^m) {i : ℕ} (hi : i<m) : 2^i ≤ q/2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
  rw [← pow_succ,hm]
  exact Nat.pow_le_pow_right (by decide) hi

private theorem degree_shift (a : ℕ) (D : K[X]) :
    (X^a * D).natDegree ≤ a+D.natDegree := by
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]

private theorem degree_scale (a : K) (P : K[X]) :
    (C a * P).natDegree ≤ P.natDegree := by
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]

theorem expanded_degree (hm : q=2^m) (Q : ℕ) (η c : K) (D : K[X]) :
    (expanded q m Q η c D).natDegree ≤ q+Q+D.natDegree := by
  have hq : 0<q := by rw [hm]; positivity
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact (degree_scale _ _).trans ((degree_shift _ _).trans (by omega))
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    have hb := half_bound hm (mem_range.mp hi)
    have hb₀ : 0 < (2:ℕ)^i := by positivity
    apply (natDegree_add_le _ _).trans
    exact max_le ((degree_shift _ _).trans (by omega))
      ((degree_scale _ _).trans ((degree_shift _ _).trans (by omega)))

private theorem negative_value {x : K} (hx : x≠0) (hp : x^(q-1)=1)
    {b : ℕ} (hb : b ≤ q-1) (c : K) : c^b*x^(q-1-b)=(c/x)^b := by
  rw [div_pow,eq_div_iff (pow_ne_zero _ hx),mul_assoc,← pow_add,
    Nat.sub_add_cancel hb,hp,mul_one]

theorem expanded_eval (hm : q=2^m) (Q : ℕ) (η c : K) (D : K[X])
    {x : K} (hx : x≠0) (hp : x^(q-1)=1) :
    (expanded q m Q η c D).eval x =
      x^(Q+1) * (η + ∑ i ∈ range m, (x^(2^i)+(c/x)^(2^i))) * D.eval x := by
  rw [expanded,eval_add,eval_finsetSum,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · rw [eval_mul,eval_C,eval_mul,eval_pow,eval_X]
    ring
  · apply sum_congr rfl
    intro i hi
    have hb := half_bound hm (mem_range.mp hi)
    have hb₀ : 0 < (2:ℕ)^i := by positivity
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,pow_add]
    rw [← negative_value hx hp (by omega : 2^i≤q-1) c]
    ring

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
theorem expanded_coeff (hm : q=2^m) (hq : 16 ≤ q) (η c : K)
    (hD : D.natDegree+1 < q/16)
    (lo : 3*q/16+Q ≤ n) (hi : n ≤ 5*q/16+Q) :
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

omit [Field K] in
private theorem scale_bounds {h : ℕ} (p : Size d r Q h) :
    1024*(d*Q) ≤ r*Q ∧ 1 ≤ Q ∧ Q ≤ d*Q ∧ 2*d ≤ d*Q := by
  have hd := p.hd
  have hQ := p.hQ
  refine ⟨?_,by omega,?_,?_⟩
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right Q p.hr
  · simpa using Nat.mul_le_mul_right Q (show 1 ≤ d by omega)
  · rw [Nat.mul_comm 2 d]
    exact Nat.mul_le_mul_left d (by omega)

variable {h : ℕ} {μ : Finset K}

/-- Evaluation of the full trace sum, with either trace bit permitted
and without assumptions on the values of G outside the base field. -/
theorem isolate_trace (p : Size d r Q h) (M : UnitsAt (r*Q) μ) (hm : r*Q=2^m)
    (η c : K) (G D : K[X]) (hG : G.natDegree ≤ r*Q+2*d*Q+Q)
    (hD : D.natDegree ≤ d*Q+2*d)
    (he : ∀ z∈μ, G.eval z =
      z^(Q+1) * (η + ∑ i ∈ range m, (z^(2^i)+(c/z)^(2^i))) * D.eval z)
    (n : ℕ) (lo : 3*(r*Q)/16+Q ≤ n) (hi : n ≤ 5*(r*Q)/16+Q) :
    G.coeff n = (X^(Q+r*Q/4+1)*D).coeff n := by
  obtain ⟨hb,hQ,hQd,h2d⟩ := scale_bounds p
  rw [Nat.mul_assoc 2 d Q] at hG
  have hpow : ∀ z∈μ, z^(r*Q-1)=1 := by
    intro z hz
    apply mul_right_cancel₀ (M.nz _ hz)
    rw [← pow_succ,Nat.sub_add_cancel (by omega),M.fixed z hz,one_mul]
  have hF := expanded_degree hm Q η c D
  have hval (z : K) (hz : z∈μ) :
      G.eval z=(expanded (r*Q) m Q η c D).eval z :=
    (he z hz).trans (expanded_eval hm Q η c D (M.nz _ hz) (hpow _ hz)).symm
  exact (coeff_of_values μ id (fun _ _ _ _ e => e) M.card hpow hval
    (show n < r*Q-1 by omega) (by omega) (by omega)).trans
      (expanded_coeff hm (by omega) η c (by omega) lo hi)

private theorem log_power {s : ℕ} (hs : ∃ j : ℕ, s=2^j) : s=2^s.log2 := by
  obtain ⟨j,rfl⟩ := hs
  rw [Nat.log2_two_pow]

private theorem low_negative {z : K} (hz : z ≠ 0) (c : K) {b : ℕ} (hb : b≤Q) :
    c^b*z^(Q-b)=z^Q*(c/z)^b := by
  rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ hz),mul_assoc,← pow_add,Nat.sub_add_cancel hb,mul_comm]

theorem low_eval (p : Size d r Q h) (η c : K) {z : K} (hz : z ≠ 0) :
    (U Q η c).eval z =
      z^Q * (η + ∑ i ∈ range Q.log2, (z^(2^i) + (c/z)^(2^i))) := by
  rw [U,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_finsetSum,mul_add,Finset.mul_sum]
  congr 1
  · rw [mul_comm]
  · apply sum_congr rfl
    intro i hi
    have hb := half_bound (log_power p.Qpow) (mem_range.mp hi)
    simp only [eval_add,eval_pow,eval_X,eval_mul,eval_C]
    rw [mul_add,pow_add,low_negative hz c (by omega : 2^i≤Q)]

theorem high_eval (p : Size d r Q h) (c : K) {z : K} (hz : z ≠ 0)
    (hp : z^(r*Q-1)=1) :
    (V r Q c).eval z =
      ∑ i ∈ range r.log2, (z^(2^(Q.log2+i)) + (c/z)^(2^(Q.log2+i))) := by
  rw [V,eval_finsetSum]
  apply sum_congr rfl
  intro i hi
  have hb : 2^i * Q ≤ r*Q-1 := by
    have ht := half_bound (log_power p.rpow) (mem_range.mp hi)
    have hr := p.hr
    have hd := p.hd
    have hQ := p.hQ
    have hw := Nat.mul_lt_mul_of_pos_right (show 2^i<r by omega) (show 0<Q by omega)
    omega
  have he : 2^(Q.log2+i) = 2^i*Q := by
    rw [pow_add,← log_power p.Qpow,mul_comm]
  simp only [eval_add,eval_pow,eval_X,eval_mul,eval_C,he,negative_value hz hp hb]

/-- Join the shifted low powers and the wrapped high powers before
isolating a coefficient. -/
theorem split_eval (p : Size d r Q h) (η c : K) {z : K} (hz : z ≠ 0)
    (hp : z^(r*Q-1)=1) :
    ((U Q η c).eval z + z^Q*(V r Q c).eval z) * z =
      z^(Q+1) * (η + ∑ i ∈ range (Q.log2+r.log2), (z^(2^i)+(c/z)^(2^i))) := by
  rw [low_eval p η c hz,high_eval p c hz hp,Finset.sum_range_add,pow_succ]
  ring

/-- Isolation for the polynomial notation of the Hermite proof. -/
theorem isolate (p : Size d r Q h) (M : UnitsAt (r*Q) μ)
    (η c : K) (G D : K[X]) (hG : G.natDegree ≤ r*Q+2*d*Q+Q)
    (hD : D.natDegree ≤ d*Q+2*d)
    (he : ∀ z∈μ, G.eval z =
      ((U Q η c).eval z + z^Q*(V r Q c).eval z) * z * D.eval z)
    (n : ℕ) (lo : 3*(r*Q)/16+Q ≤ n) (hi : n ≤ 5*(r*Q)/16+Q) :
    G.coeff n = (X^(Q+r*Q/4+1)*D).coeff n := by
  have hm : r*Q = 2^(Q.log2+r.log2) := by
    rw [pow_add,← log_power p.Qpow,← log_power p.rpow,Nat.mul_comm]
  refine isolate_trace p M hm η c G D hG hD ?_ n lo hi
  intro z hz
  have hpow : z^(r*Q-1)=1 := by
    obtain ⟨hb,hQ,hQd,_⟩ := scale_bounds p
    apply mul_right_cancel₀ (M.nz _ hz)
    rw [← pow_succ,Nat.sub_add_cancel (by omega),M.fixed z hz,one_mul]
  rw [he _ hz,split_eval p η c (M.nz _ hz) hpow]

end BinaryHermite.Isolation
