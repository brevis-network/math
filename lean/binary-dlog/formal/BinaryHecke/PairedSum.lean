import BinaryHecke.KummerLaw
import BinaryHecke.FibrePolynomial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin

/-!
# Horizontal coordinate of the cyclic quotient

All statements here are on Mathlib's group of points for the ordinary
binary curve. The hypotheses are an exact order 2n for Q, a point P
outside its cyclic subgroup, and, for the marked fibre only, a finite
base field with rational Q and a Lang equation. No isogeny formula is
assumed. The abscissa of the image is defined by the sum of translates.
-/

namespace BinaryHecke.PairedSum

open BinaryHecke.Model BinaryHecke.EvenCoordinates BinaryHecke.FibrePolynomial Finset

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A C : k} {n : ℕ}

section Pairing

variable {E M : Type*} [AddCommGroup E] [AddCommGroup M]

def cosetSum (f : E → M) (d : ℕ) (Q P : E) : M :=
  ∑ i ∈ range d, f (P + i • Q)

theorem cosetSum_add {d : ℕ} (f : E → M) (Q P : E) (hQ : addOrderOf Q = d) :
    cosetSum f d Q (P+Q) = cosetSum f d Q P := by
  have hd : d • Q = 0 := by rw [← hQ]; exact addOrderOf_nsmul_eq_zero Q
  have h := sum_range_succ' (fun i => f (P + i • Q)) d
  rw [sum_range_succ,hd,zero_smul] at h
  have he := add_right_cancel h
  unfold cosetSum
  rw [he]
  apply sum_congr rfl
  intro i _
  rw [succ_nsmul, ← add_assoc,add_right_comm]

theorem cosetSum_shift {d : ℕ} (f : E → M) (Q P : E) (hQ : addOrderOf Q = d) (i : ℕ) :
    cosetSum f d Q (P+i • Q) = cosetSum f d Q P := by
  induction i with
  | zero => rw [zero_smul,add_zero]
  | succ j ih => rw [succ_nsmul,← add_assoc,cosetSum_add f Q _ hQ,ih]

theorem cosetSum_pairs (f : E → M) (Q P : E) (hn : 0 < n) (hQ : addOrderOf Q = 2*n) :
    cosetSum f (2*n) Q P = f P + f (P+n • Q) +
      ∑ i : Fin (n-1), (f (P+(i.val+1) • Q) + f (P-(i.val+1) • Q)) := by
  have hd : (2*n) • Q = 0 := by rw [← hQ]; exact addOrderOf_nsmul_eq_zero Q
  have h1 := sum_range_succ' (fun i => f (P+i • Q)) (n-1)
  have h2 := sum_range_succ' (fun i => f (P+(n+i) • Q)) (n-1)
  rw [Nat.sub_add_cancel hn,zero_smul,add_zero] at h1
  rw [Nat.sub_add_cancel hn,add_zero,← sum_range_reflect _ (n-1)] at h2
  have hs : (∑ i ∈ range (n-1), f (P+(n+(n-1-1-i+1)) • Q)) =
      ∑ i ∈ range (n-1), f (P-(i+1) • Q) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he : (n+(n-1-1-i+1)) • Q = -((i+1) • Q) := by
      rw [← add_eq_zero_iff_eq_neg,← add_nsmul,show n+(n-1-1-i+1)+(i+1)=2*n by omega,hd]
    rw [he,sub_eq_add_neg]
  rw [hs] at h2
  unfold cosetSum
  rw [two_mul,sum_range_add,h1,h2,sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun i => f (P+(i+1) • Q)),
    Fin.sum_univ_eq_sum_range (fun i => f (P-(i+1) • Q))]
  ac_rfl

end Pairing

def abscissa (Q : Point K A C) (n : ℕ) (i : Fin (n-1)) : K := x ((i.val+1) • Q)

variable (Q P : Point K A C) (hn : 0 < n) (hQ : addOrderOf Q = 2*n)

include hQ in
omit [CharP K 2] in
theorem multiple_ne {j : ℕ} (hj : 0 < j) (hj' : j < 2*n) : j • Q ≠ 0 := by
  intro hz
  have hh := addOrderOf_dvd_of_nsmul_eq_zero hz
  rw [hQ] at hh
  exact hj'.not_ge (Nat.le_of_dvd hj hh)

include hQ in
theorem abscissa_ne (i : Fin (n-1)) : abscissa Q n i ≠ 0 := by
  rw [abscissa,ne_eq,x_eq_zero_iff,← mul_nsmul]
  exact multiple_ne Q hQ (by omega) (by omega)

include hQ in
omit [CharP K 2] in
theorem abscissa_injective : Function.Injective (abscissa Q n) := by
  intro i j he
  rcases Model.pair _ _ (multiple_ne Q hQ (j:=i.val+1) (by omega) (by omega))
    (multiple_ne Q hQ (j:=j.val+1) (by omega) (by omega)) he with h|h
  · have hm := nsmul_eq_nsmul_iff_modEq.mp h
    rw [hQ] at hm
    have he' := hm.eq_of_lt_of_lt (by omega) (by omega)
    exact Fin.ext (by omega)
  · have hz : (i.val+1+(j.val+1)) • Q = 0 := by rw [add_nsmul,h,neg_add_cancel]
    exact (multiple_ne Q hQ (by omega) (by omega) hz).elim

include hn hQ in
theorem midpoint :
    n • Q ≠ 0 ∧ x (n • Q) = 0 ∧ y (n • Q) = algebraMap k K C := by
  have hz := multiple_ne Q hQ hn (by omega)
  have hx : x (n • Q) = 0 := by
    rw [x_eq_zero_iff,← mul_nsmul,mul_comm,← hQ,addOrderOf_nsmul_eq_zero]
  have hy := affine _ hz
  unfold Kloosterman.eqn at hy
  simp only [hx,zero_mul,zero_pow (by decide : (3:ℕ) ≠ 0),zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,zero_add,add_zero,sq_eq_sq_iff_eq_or_eq_neg,CharTwo.neg_eq,or_self] at hy
  exact ⟨hz,hx,hy⟩

include hn hQ in
theorem midpoint_translate (hp : P ≠ 0) (hx : x P ≠ 0) :
    x (P+n • Q) = algebraMap k K C / x P := by
  obtain ⟨hz,hz',hy⟩ := midpoint Q hn hQ
  have he := (secant P _ hp hz (by rw [hz',add_zero]; exact hx)).2
  rw [hz',hy,add_zero,add_zero] at he
  exact torsion_abscissa hx (affine P hp) he

include hn hQ in
theorem coordinate (hp : P ≠ 0) (hx : x P ≠ 0)
    (ht : ∀ i, x P + abscissa Q n i ≠ 0) :
    cosetSum x (2*n) Q P = sumX (abscissa Q n) (x P) + algebraMap k K C / x P := by
  rw [cosetSum_pairs x Q P hn hQ,midpoint_translate Q P hn hQ hp hx,sumX,add_right_comm]
  congr 1
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_diff P _ hp (multiple_ne Q hQ (by omega) (by omega)) (ht i),mul_comm (x P)]
  rfl


include hQ in
omit [CharP K 2] in
theorem no_kernel_match (hp : ∀ i : ℕ, P+i • Q ≠ 0) {j : ℕ} (hj : 0 < j) (hj' : j < 2*n) :
    x P ≠ x (j • Q) := by
  have hp' : P ≠ 0 := by simpa using hp 0
  intro he
  rcases Model.pair _ _ hp' (multiple_ne Q hQ hj hj') he with h|h
  · apply hp (2*n-j)
    rw [h,← add_nsmul,Nat.add_sub_cancel' hj'.le,← hQ,addOrderOf_nsmul_eq_zero]
  · exact hp j (by rw [h,neg_add_cancel])

include hn hQ in
theorem outside (hp : ∀ i : ℕ, P+i • Q ≠ 0) :
    x P ≠ 0 ∧ (∀ i, x P + abscissa Q n i ≠ 0) ∧
      cosetSum x (2*n) Q P = sumX (abscissa Q n) (x P) + algebraMap k K C / x P := by
  have hx : x P ≠ 0 := by
    rw [← (midpoint Q hn hQ).2.1]
    exact no_kernel_match Q P hQ hp hn (by omega)
  have ht : ∀ i, x P + abscissa Q n i ≠ 0 := by
    intro i he
    exact no_kernel_match Q P hQ hp (j:=i.val+1) (by omega) (by omega)
      (CharTwo.add_eq_zero.mp he)
  exact ⟨hx,ht,coordinate Q P hn hQ (by simpa using hp 0) hx ht⟩

include hn hQ in
theorem root_shift (hp : ∀ i : ℕ, P+i • Q ≠ 0) (i : ℕ) :
    (fibre (abscissa Q n) (algebraMap k K C) (cosetSum x (2*n) Q P)).eval
      (x (P+i • Q)) = 0 := by
  have hp' : ∀ j : ℕ, P+i • Q+j • Q ≠ 0 := by
    intro j
    rw [add_assoc,← add_nsmul]
    exact hp _
  obtain ⟨hx,ht,he⟩ := outside Q _ hn hQ hp'
  rw [fibre_root _ hx ht,← he,cosetSum_shift x Q P hQ]

open Polynomial

include hn hQ in
theorem fibre_orbit (hp : ∀ i : ℕ, P+i • Q ≠ 0)
    (hinj : Function.Injective (fun i : Fin (2*n) => x (P+i.val • Q))) :
    fibre (abscissa Q n) (algebraMap k K C) (cosetSum x (2*n) Q P) =
      ∏ i : Fin (2*n), (X - Polynomial.C (x (P+i.val • Q))) := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
  · intro i
    rw [eval_sub,root_shift Q P hn hQ hp,eval_prod,prod_eq_zero (mem_univ i),sub_zero]
    rw [eval_sub,eval_X,eval_C,sub_self]
  · rw [Fintype.card_fin]
    have hdeg := fibre_degree (abscissa Q n) (algebraMap k K C) (cosetSum x (2*n) Q P)
    rw [Fintype.card_fin, show (n-1)*2+2=2*n by omega] at hdeg
    apply Polynomial.IsMonicOfDegree.natDegree_sub_lt (by omega) hdeg
    constructor
    · rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp
    · exact monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)

variable [Fintype k]

include hQ in
/-- Exact factorization of the marked fibre into its distinct conjugates,
directly from the Lang equation on Mathlib's group of elliptic points. -/
theorem marked_fibre (hd : 2 < 2*n) (hfix : π K A C Q = Q) (hlang : π K A C P = P+Q) :
    fibre (abscissa Q n) (algebraMap k K C) (cosetSum x (2*n) Q P) =
      ∏ i : Fin (2*n), (X - Polynomial.C (x P ^ (Fintype.card k ^ i.val))) := by
  let D := Model.data rfl hd Q P hQ hfix hlang
  have hpow (i : Fin (2*n)) : x P ^ (Fintype.card k ^ i.val) = x (P+i.val • Q) :=
    D.orbit_power _
  have hinj : Function.Injective (fun i : Fin (2*n) => x (P+i.val • Q)) := by
    intro i j he
    exact Fin.ext ((D.orbit_injective i.val j.val he).eq_of_lt_of_lt i.isLt j.isLt)
  rw [fibre_orbit Q P (by omega) hQ D.orbit_nonzero hinj]
  exact prod_congr rfl (fun i _ => by rw [hpow])

end BinaryHecke.PairedSum
