import BinaryHecke.OrbitBasic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# Size of the trace-one sample set

Multiplying the trace indicator by X^(q/4) and reducing the single
exponent -q/2 modulo q-1 gives a polynomial with unique leading term
X^(3q/4). Thus the sample count needs only a polynomial root bound.
-/

namespace BinaryHermite.TraceCard

open Finset Polynomial BinaryHecke.Orbit

variable {K : Type*} [Field K] {m q k : ℕ} {η c z : K}

private noncomputable def lower (k : ℕ) (η c : K) : K[X] :=
  C η * X^(2^k) +
    (∑ i ∈ range (k+1), (X^(2^k+2^i) + C (c^(2^i))*X^(2^k-2^i))) +
    C (c^(2^(k+1))) * X^(3*2^k-1)

private noncomputable def polynomial (k : ℕ) (η c : K) : K[X] :=
  X^(3*2^k) + lower k η c

private theorem degree (k : ℕ) (η c : K) :
    (polynomial k η c).natDegree = 3*2^k := by
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  have hlow : (lower k η c).natDegree ≤ 3*2^k-1 := by
    unfold lower
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · apply (natDegree_C_mul_le _ _).trans
        rw [natDegree_X_pow]
        omega
      apply natDegree_sum_le_of_forall_le
      intro i hi
      have hi' : 2^i ≤ 2^k := Nat.pow_le_pow_right (by decide)
        (Nat.le_of_lt_succ (mem_range.mp hi))
      apply (natDegree_add_le _ _).trans
      rw [natDegree_X_pow]
      apply max_le (by omega)
      apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_X_pow]
      exact (Nat.sub_le _ _).trans (by omega)
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le
  unfold polynomial
  rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  omega

theorem period (hq : 0 < q) (hn : z ≠ 0) (hz : z^q = z) : z^(q-1) = 1 := by
  apply mul_right_cancel₀ hn
  rw [← pow_succ,Nat.sub_add_cancel hq,hz,one_mul]

variable [CharP K 2]

private theorem eval_low (k : ℕ) (hn : z ≠ 0) (c : K) :
    eval z (∑ i ∈ range (k+1),
      ((X : K[X])^(2^k+2^i) + C (c^(2^i))*X^(2^k-2^i))) =
      z^(2^k) * tr (k+1) (z+c/z) := by
  rw [eval_finsetSum,tr,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : 2^i ≤ 2^k := Nat.pow_le_pow_right (by decide)
    (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [eval_add,eval_pow,eval_X,eval_mul,eval_C,eval_pow,eval_X,add_pow_char_pow,
    div_pow,pow_sub₀ z hn hi',pow_add,div_eq_mul_inv]
  ring

private theorem eval_shift (k : ℕ) (hn : z ≠ 0) (hz : z^(2^(k+2))=z) (η c : K) :
    (polynomial k η c).eval z = z^(2^k) * (η + tr (k+2) (z+c/z)) := by
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  have he : z^(3*2^k-1) = z^(2^k) * (z^(2^(k+1)))⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ hn),← pow_add]
    have hpow : (3*2^k-1)+2^(k+1) = 2^(k+2)-1+2^k := by
      rw [pow_succ _ (k+1),pow_succ _ k]
      omega
    rw [hpow,pow_add,period (Nat.pow_pos (by decide)) hn hz,one_mul]
  have hs : tr (k+2) (z+c/z) = tr (k+1) (z+c/z) + (z+c/z)^(2^(k+1)) :=
    sum_range_succ _ _
  rw [polynomial,lower,eval_add,eval_add,eval_add,eval_low k hn,
    eval_pow,eval_X,eval_mul,eval_C,eval_pow,eval_X,eval_mul,eval_C,eval_pow,eval_X,
    he,hs,add_pow_char_pow,div_pow,div_eq_mul_inv,
    show 3*2^k = 2^k + 2^(k+1) by rw [pow_succ]; omega,pow_add z]
  ring

theorem bit (hη : η = 0 ∨ η = 1) (hc : c^(2^m)=c) (hz : z^(2^m)=z) :
    η + tr m (z+c/z) = 0 ∨ η + tr m (z+c/z) = 1 := by
  have ht := tr_bit (k:=m) (x:=z+c/z) (by rw [add_pow_char_pow,div_pow,hz,hc])
  rcases hη with hη|hη <;> rcases ht with ht|ht <;>
    simp [hη,ht,CharTwo.add_self_eq_zero]

variable [DecidableEq K]

/-- At least q/4-1 samples survive, independently of the trace twist. -/
theorem lower_bound (μ : Finset K) (hq : q = 2^m) (hq4 : 4 ≤ q)
    (hcard : μ.card = q-1) (hμ : ∀ z ∈ μ, z ≠ 0 ∧ z^q=z)
    (hη : η = 0 ∨ η = 1) (hc : c^q = c) :
    q/4-1 ≤ (μ.filter fun z => η + tr m (z+c/z) = 1).card := by
  have hm : 2 ≤ m := by
    by_contra! ht
    interval_cases m <;> norm_num at hq <;> omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  have hq' : q = 4*2^k := by rw [hq,pow_add]; ring
  have hn : polynomial k η c ≠ 0 := by
    intro h
    have hd := degree k η c
    rw [h,natDegree_zero] at hd
    omega
  let p (z : K) := η + tr (k+2) (z+c/z) = 1
  have hroot : (μ.filter fun z => ¬p z).val ⊆ (polynomial k η c).roots := by
    intro z hz
    obtain ⟨hmem,hnot⟩ := mem_filter.mp hz
    obtain ⟨hz0,hzq⟩ := hμ z hmem
    rw [hq] at hzq
    have hb := (bit hη (hq ▸ hc) hzq).resolve_right hnot
    exact (mem_roots hn).mpr (by rw [IsRoot,eval_shift _ hz0 hzq,hb,mul_zero])
  have hle := card_le_degree_of_subset_roots hroot
  rw [degree] at hle
  have hsum := card_filter_add_card_filter_not (s:=μ) p
  change _ ≤ (μ.filter p).card
  omega

end BinaryHermite.TraceCard
