import BinaryHecke.EvenCoordinates
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The odd component of a binary quotient

For a subgroup of odd order, t lists the distinct nonzero abscissae up
to sign. The geometric inputs are that the two-torsion translates C/t
do not meet this list and that the abscissa sum vanishes there. The
latter comes from invariance under translating the whole subgroup.
Interpolation in the squared variable identifies the product expression
and yields the target Weierstrass coefficients.
-/

namespace BinaryHecke.OddCoordinates

open Polynomial Finset BinaryHecke.EvenCoordinates

variable {ι K : Type*} [Field K] [CharP K 2] [Fintype ι]

private noncomputable def factors (t : ι → K) (s : Finset ι) : K[X] :=
  ∏ i ∈ s, (X + C ((t i)^2))

omit [CharP K 2] [Fintype ι] in
private theorem factors_degree (t : ι → K) (s : Finset ι) :
    IsMonicOfDegree (factors t s) s.card := by
  unfold factors
  constructor
  · rw [natDegree_prod_of_monic _ _ (by intro i _; exact monic_X_add_C _)]
    simp only [natDegree_X_add_C, Finset.sum_const,smul_eq_mul,mul_one]
  · exact monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)

omit [Fintype ι] in
private theorem factors_eval (t : ι → K) (s : Finset ι) (x : K) :
    (factors t s).eval (x^2) = ∏ i ∈ s, (x+t i)^2 := by
  simp only [factors, eval_prod,eval_add,eval_X,eval_C,CharTwo.add_sq]

section Cleared

variable [DecidableEq ι]

private noncomputable def cleared (t : ι → K) : K[X] :=
  factors t univ + ∑ i, C (t i) * factors t (univ.erase i)

omit [CharP K 2] in
private theorem cleared_degree (t : ι → K) (hn : 0 < Fintype.card ι) :
    IsMonicOfDegree (cleared t) (Fintype.card ι) := by
  have hh : IsMonicOfDegree (factors t univ) (Fintype.card ι) := by
    simpa only [Finset.card_univ] using factors_degree t univ
  apply hh.add_right
  apply lt_of_le_of_lt _ (Nat.sub_lt hn (show 0 < 1 by decide))
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply le_trans (natDegree_C_mul_le _ _)
  rw [(factors_degree _ _).natDegree_eq,card_erase_of_mem hi,card_univ]

private theorem cleared_eval (t : ι → K) (x : K) (hx : ∀ i, x+t i ≠ 0) :
    x * (cleared t).eval (x^2) = sumX t x * ∏ i, (x+t i)^2 := by
  simp only [cleared,eval_add,eval_finsetSum,eval_mul,eval_C,factors_eval,sumX]
  rw [mul_add,Finset.mul_sum,add_mul,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_prod_erase _ (fun j => (x+t j)^2) hi,← mul_assoc (t i*x/(x+t i)^2),
    div_mul_cancel₀ _ (pow_ne_zero _ (hx i))]
  ring

private theorem cleared_identify (t : ι → K) {c : K}
    (hn : 0 < Fintype.card ι) (hc : c ≠ 0) (ht : ∀ i, t i ≠ 0)
    (ht' : Function.Injective t) (hd : ∀ i j, c/t i + t j ≠ 0)
    (hz : ∀ i, sumX t (c/t i) = 0) :
    cleared t = factors (fun i => c/t i) univ := by
  let r := fun i => (c/t i)^2
  have hr : Function.Injective r := by
    intro i j h
    have he : c/t i = c/t j := frobenius_inj K 2 h
    exact ht' ((mul_left_cancel₀ hc ((div_eq_div_iff (ht i) (ht j)).mp he)).symm)
  rw [← sub_eq_zero]
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hr
  · intro i
    have hh := cleared_eval t (c/t i) (hd i)
    rw [hz i,zero_mul] at hh
    have h₁ := (mul_eq_zero.mp hh).resolve_left (div_ne_zero hc (ht i))
    rw [eval_sub,show r i = (c/t i)^2 from rfl,h₁,factors_eval]
    rw [Finset.prod_eq_zero (mem_univ i),sub_zero]
    rw [CharTwo.add_self_eq_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  · have hh : IsMonicOfDegree (factors (fun i => c/t i) univ) (Fintype.card ι) := by
      simpa only [card_univ] using factors_degree (fun i => c/t i) univ
    exact IsMonicOfDegree.natDegree_sub_lt hn.ne' (cleared_degree t hn) hh

end Cleared

/-- Distinct translated roots suffice to turn the entire sum into a
single product, including the order-one kernel case. -/
theorem sumX_eq_productX (t : ι → K) {c x : K} (hc : c ≠ 0) (ht : ∀ i, t i ≠ 0)
    (ht' : Function.Injective t) (hd : ∀ i j, c/t i + t j ≠ 0)
    (hz : ∀ i, sumX t (c/t i) = 0) (hx : ∀ i, x+t i ≠ 0) :
    sumX t x = productX t c x := by
  classical
  by_cases hn : 0 < Fintype.card ι
  · have hh := cleared_eval t x hx
    rw [cleared_identify t hn hc ht ht' hd hz,factors_eval] at hh
    unfold productX
    simp only [div_pow,Finset.prod_div_distrib]
    rw [← mul_div_assoc, eq_div_iff, ← hh]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hx i))
  · have hi : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
    simp [sumX,productX]

/-- Coordinates after the odd component of the quotient. -/
theorem quotient_curve (t : ι → K) {A c x y : K}
    (h : onCurve A c x y) (hc : c ≠ 0) (hn : x ≠ 0) (ht : ∀ i, t i ≠ 0)
    (ht' : Function.Injective t) (hd : ∀ i j, c/t i + t j ≠ 0)
    (hz : ∀ i, sumX t (c/t i) = 0)
    (hx : ∀ i, x+t i ≠ 0) (hx' : ∀ i, c/x+t i ≠ 0) :
    let u := sumX t x
    let c' := c * ∏ i, c^2/(t i)^4
    onCurve A c' u (u * ((y+c)/x + correction t x + correction t (c/x)) + c') := by
  apply odd_step t hn h
  rw [sumX_eq_productX t hc ht ht' hd hz hx, sumX_eq_productX t hc ht ht' hd hz hx']
  exact product_reciprocal t hn ht hx hx'

end BinaryHecke.OddCoordinates
