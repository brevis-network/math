import BinaryHermite.Basic
import BinaryHermite.TraceCard
import Mathlib.Data.Nat.Log

/-!
# The binary trace mask

The polynomial U already includes the factor X^Q. For V the negative
exponents have been reduced modulo rQ-1. Consequently the sum of their
evaluations, with the second one multiplied by T^Q, is precisely T^Q
times the trace indicator. Its support is the r-th power image of Ω.
-/

namespace BinaryHermite

open Finset Polynomial BinaryHecke.Orbit

variable {K : Type*} [Field K] {μ : Finset K} {q d r Q h : ℕ} {z T η c : K}

/-- A set of q-1 distinct nonzero elements fixed by the q-th power
contains every nonzero fixed element. -/
theorem UnitsAt.complete (hμ : UnitsAt q μ) (hq : 1 < q) (hn : z ≠ 0) (hz : z^q=z) :
    z ∈ μ := by
  classical
  by_contra h
  let P := (X : K[X])^(q-1) - C 1
  have hne : P ≠ 0 := X_pow_sub_C_ne_zero (by omega) _
  have hs : (insert z μ).val ⊆ P.roots := by
    intro t ht
    have he : t ≠ 0 ∧ t^q = t := by
      rcases mem_insert.mp ht with rfl|ht
      · exact ⟨hn,hz⟩
      · exact ⟨hμ.nz _ ht,hμ.fixed _ ht⟩
    apply (mem_roots hne).mpr
    rw [IsRoot,show P = X^(q-1) - C 1 from rfl,eval_sub,eval_pow,eval_X,eval_C,
      TraceCard.period (by omega) he.1 he.2,sub_self]
  have hh := card_le_degree_of_subset_roots hs
  unfold P at hh
  rw [natDegree_X_pow_sub_C,card_insert_of_notMem h,hμ.card] at hh
  omega

/-- The embedded multiplicative group of a finite field supplies μ. -/
theorem unitsAt_image {k : Type*} [Field k] [Fintype k] [DecidableEq k] [DecidableEq K]
    (e : k →+* K) (hk : Fintype.card k = q) :
    UnitsAt q ((univ.erase 0).image e) where
  card := by rw [card_image_of_injective _ e.injective,card_erase_of_mem (mem_univ _),
    card_univ,hk]
  nz := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact (map_ne_zero_iff _ e.injective).mpr (mem_erase.mp ht).1
  fixed := by
    intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    rw [← map_pow,← hk,FiniteField.pow_card]

namespace Mask

theorem power (h : ∃ m : ℕ, q = 2^m) : q = 2^q.log2 := by
  obtain ⟨m,rfl⟩ := h
  rw [Nat.log2_two_pow]

theorem power_q (hs : Size d r Q h) : r*Q = 2^(r*Q).log2 := by
  obtain ⟨a,ha⟩ := hs.rpow
  obtain ⟨b,hb⟩ := hs.Qpow
  rw [ha,hb,← pow_add,Nat.log2_two_pow]

theorem q_large (hs : Size d r Q h) : 4 ≤ r*Q := by
  have := hs.hd
  have := hs.hr
  have := hs.hQ
  exact (show 4*1 ≤ r*Q from Nat.mul_le_mul (by omega) (by omega))

variable [CharP K 2]

/-- Evaluation of the low terms, including the shift by Q. -/
theorem eval_U (hs : Size d r Q h) (hn : T ≠ 0) (η c : K) :
    (U Q η c).eval T = T^Q * (η + tr Q.log2 (T+c/T)) := by
  rw [U,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_finsetSum,mul_add,
    mul_comm η,tr,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' : 2^i ≤ Q :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_range.mp hi).le).trans
      (power hs.Qpow).ge
  rw [eval_add,eval_pow,eval_X,eval_mul,eval_C,eval_pow,eval_X,add_pow_char_pow,
    div_pow,pow_sub₀ T hn hi',pow_add,div_eq_mul_inv]
  ring

/-- Evaluation of the high terms using T^(rQ-1)=1. -/
theorem eval_V (hs : Size d r Q h) (hn : T ≠ 0) (ht : T^(r*Q)=T) (c : K) :
    (V r Q c).eval T = tr r.log2 ((T+c/T)^Q) := by
  have hq := q_large hs
  have hper := TraceCard.period (by omega) hn ht
  rw [V,eval_finsetSum,tr]
  apply sum_congr rfl
  intro i hi
  have hi' : 2^i < r :=
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (mem_range.mp hi)).trans_eq
      (power hs.rpow).symm
  have hQ : 0 < Q := by have := hs.hd; have := hs.hQ; omega
  have hle : 2^i*Q ≤ r*Q-1 := Nat.le_sub_one_of_lt (Nat.mul_lt_mul_of_pos_right hi' hQ)
  rw [eval_add,eval_pow,eval_X,eval_mul,eval_C,eval_pow,eval_X,
    pow_sub₀ T hn hle,hper,one_mul,← pow_mul,Nat.mul_comm Q (2^i)]
  obtain ⟨b,hb⟩ := hs.Qpow
  rw [hb,← pow_add,add_pow_char_pow,div_pow,div_eq_mul_inv]

theorem eval_sum (hs : Size d r Q h) (hn : T ≠ 0) (ht : T^(r*Q)=T) (η c : K) :
    (U Q η c).eval T + T^Q * (V r Q c).eval T =
      T^Q * (η + tr (r*Q).log2 (T+c/T)) := by
  have hlog : (r*Q).log2 = Q.log2 + r.log2 := by
    obtain ⟨a,ha⟩ := hs.rpow
    obtain ⟨b,hb⟩ := hs.Qpow
    rw [ha,hb,← pow_add,Nat.log2_two_pow,Nat.log2_two_pow,Nat.log2_two_pow,add_comm]
  rw [eval_U hs hn,eval_V hs hn ht,hlog,tr_extend,← power hs.Qpow,← mul_add,add_assoc]

theorem tr_power (m i : ℕ) (x : K) : tr m (x^(2^i)) = (tr m x)^(2^i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,pow_mul,pow_mul,← tr_sq,ih]

variable [DecidableEq K]

/-- The original sample positions, before raising them to the r-th power. -/
def omega (q : ℕ) (μ : Finset K) (η c : K) : Finset K :=
  μ.filter fun z => η + tr q.log2 (z+c/z) = 1

theorem omega_card (hs : Size d r Q h) (hμ : UnitsAt (r*Q) μ)
    (hη : η = 0 ∨ η = 1) (hc : c^(r*Q)=c) :
    2*d*r < (omega (r*Q) μ η c).card := by
  have h := TraceCard.lower_bound μ (power_q hs) (q_large hs) hμ.card
    (fun t ht => ⟨hμ.nz t ht,hμ.fixed t ht⟩) hη hc
  have hsize : 256*(d*r) ≤ r*Q := by
    rw [← Nat.mul_assoc,Nat.mul_comm]
    exact Nat.mul_le_mul_left r hs.hQ
  have hr : 0 < r := by have := hs.hd; have := hs.hr; omega
  have hp : 0 < d*r := Nat.mul_pos (by have := hs.hd; omega) hr
  apply lt_of_lt_of_le _ h
  rw [Nat.mul_assoc]
  omega

/-- At each T in μ the polynomial evaluates either to zero or to T^Q,
according to membership of its inverse Frobenius image in Ω. -/
theorem eval_indicator (hs : Size d r Q h) (hμ : UnitsAt (r*Q) μ)
    (hη : η = 0 ∨ η = 1) (hc : c^(r*Q)=c) (ht : T ∈ μ) :
    (U Q η (c^r)).eval T + T^Q * (V r Q (c^r)).eval T =
      if T^Q ∈ omega (r*Q) μ η c then T^Q else 0 := by
  have hn := hμ.nz _ ht
  have htq := hμ.fixed _ ht
  have hq := q_large hs
  have hfix : (T^Q)^(r*Q)=T^Q := by rw [pow_right_comm,htq]
  have hmem := hμ.complete (by omega) (pow_ne_zero _ hn) hfix
  have hpow : (T^Q)^r=T := by rw [← pow_mul,Nat.mul_comm,htq]
  have htr : tr (r*Q).log2 (T+c^r/T) =
      (tr (r*Q).log2 (T^Q+c/T^Q))^r := by
    obtain ⟨a,ha⟩ := hs.rpow
    have hh := tr_power (r*Q).log2 a (T^Q+c/T^Q)
    rw [add_pow_char_pow,div_pow,← ha,hpow] at hh
    exact hh
  have hbase : (T^Q+c/T^Q)^(2^(r*Q).log2) = T^Q+c/T^Q := by
    rw [add_pow_char_pow,div_pow,← power_q hs,hfix,hc]
  have hr : 0 < r := by have := hs.hd; have := hs.hr; omega
  rw [eval_sum hs hn htq,htr,omega]
  rcases hη with hη|hη <;> rcases tr_bit hbase with hb|hb <;>
    simp [hη,hb,hmem,zero_pow hr.ne',CharTwo.add_self_eq_zero]

theorem omega_spec (hs : Size d r Q h) (hμ : UnitsAt (r*Q) μ)
    (hη : η = 0 ∨ η = 1) (hc : c^(r*Q)=c) :
    omega (r*Q) μ η c ⊆ μ ∧ 2*d*r < (omega (r*Q) μ η c).card ∧
    ∀ T ∈ μ, (U Q η (c^r)).eval T + T^Q*(V r Q (c^r)).eval T ≠ 0 →
      ∃ z ∈ omega (r*Q) μ η c, T=z^r := by
  refine ⟨filter_subset _ _,omega_card hs hμ hη hc,?_⟩
  intro T ht he
  rw [eval_indicator hs hμ hη hc ht] at he
  refine ⟨T^Q,?_,by rw [← pow_mul,Nat.mul_comm,hμ.fixed _ ht]⟩
  by_contra h
  exact he (if_neg h)

end Mask

end BinaryHermite
