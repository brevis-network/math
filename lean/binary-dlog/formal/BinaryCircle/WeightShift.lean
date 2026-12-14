import BinaryCircle.WeightRegular
import BinaryHecke.Torsion

/-!
# Recovering translation at the omitted point

Suppose a family of functions has degree-zero divisors with point
sum zero, and translation preserves orders whenever both points are
affine. To transport the order at infinity, first compare any two
nonzero shifts using their difference. The discrepancy at the point
mapping to infinity is independent of the shift. The point sum forces
this discrepancy to annihilate every point, hence it vanishes.

For an ordinary binary curve over an algebraically closed field,
iterated halving of a point of order two gives unbounded exponent.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open FreeAbelianGroup

variable {E F : Type*} [AddCommGroup E]

/-- Translation of the support in the pullback direction. -/
def shifted (Q : E) : FreeAbelianGroup E →+ FreeAbelianGroup E :=
  FreeAbelianGroup.map (fun U => U-Q)

theorem shifted_point (Q U : E) : shifted Q (of U) = of (U-Q) := map_of_apply _

theorem shifted_degree (Q : E) (Z : FreeAbelianGroup E) : deg₁ E (shifted Q Z) = deg₁ E Z := by
  have he : (deg₁ E).comp (shifted Q) = deg₁ E := by
    apply lift_ext
    intro x
    rw [AddMonoidHom.comp_apply,shifted_point,deg₁,lift_apply_of,lift_apply_of]
  exact DFunLike.congr_fun he Z

theorem shifted_class (Q : E) (Z : FreeAbelianGroup E) :
    cls₁ E (shifted Q Z) = cls₁ E Z - deg₁ E Z • Q := by
  induction Z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of U => rw [shifted_point,cls₁,deg₁,lift_apply_of,lift_apply_of,lift_apply_of,one_smul]; rfl
  | neg U ih => rw [map_neg,map_neg,ih,map_neg,map_neg,neg_smul]; abel
  | add X Y ih ik => rw [map_add,map_add,ih,ik,map_add,map_add,add_smul]; abel

theorem shifted_coeff (Q U : E) (Z : FreeAbelianGroup E) :
    coeff U (shifted Q Z) = coeff (U+Q) Z := by
  classical
  have he : (coeff U).comp (shifted Q) = coeff (U+Q) := by
    apply lift_ext
    intro x
    rw [AddMonoidHom.comp_apply,shifted_point,coeff_point,coeff_point,eq_sub_iff_add_eq]
  exact DFunLike.congr_fun he Z

theorem class_at_one_point (R : E) (Z : FreeAbelianGroup E)
    (h : ∀ P, P ≠ 0 → P ≠ R → coeff P Z = 0) :
    cls₁ E Z = coeff R Z • R := by
  classical
  conv_lhs => rw [Z.eq_sum_support_coeff_smul_of,map_sum]
  rw [Finset.sum_eq_single R]
  · rw [map_zsmul,cls₁,lift_apply_of]
    rfl
  · intro P _ hp
    rw [map_zsmul,cls₁,lift_apply_of,id_eq]
    by_cases he : P = 0
    · rw [he,smul_zero]
    · rw [h _ he hp,zero_smul]
  · intro hr
    rw [not_iff_not.mpr (mem_support_iff _ _), not_not] at hr
    rw [hr,zero_smul,map_zero]

theorem equal_if_degree {X Y : FreeAbelianGroup E} (hd : deg₁ E X = deg₁ E Y)
    (he : ∀ P, P ≠ 0 → coeff P X = coeff P Y) : X = Y := by
  let Z := X-Y
  have hs : ∀ P ∈ Z.support, P = 0 := by
    intro P hp
    by_contra hn
    exact (mem_support_iff _ _).mp hp ((map_sub (coeff P) X Y).trans (sub_eq_zero.mpr (he P hn)))
  have hh : Z = deg₁ E Z • of (0 : E) := by
    conv_lhs => rw [Z.eq_sum_support_coeff_smul_of]
    conv_rhs => rw [Z.eq_sum_support_coeff_smul_of,map_sum,Finset.sum_smul]
    refine Finset.sum_congr rfl fun P hp => ?_
    rw [map_zsmul,deg₁,lift_apply_of,smul_eq_mul,mul_one,hs P hp]
  unfold Z at hh
  rw [map_sub,hd,sub_self,zero_smul] at hh
  exact sub_eq_zero.mp hh

variable (τ : E → F → F) (D : F → FreeAbelianGroup E)
  (law : ∀ Q R f, τ Q (τ R f) = τ (Q+R) f)
  (aff : ∀ Q P f, P ≠ 0 → P+Q ≠ 0 → coeff P (D (τ Q f)) = coeff (P+Q) (D f))
  (deg : ∀ f, deg₁ E (D f) = 0) (cl : ∀ f, cls₁ E (D f) = 0)

include law aff in
theorem common_origin {Q R : E} (hq : Q ≠ 0) (hr : R ≠ 0) (f : F) :
    coeff (-Q) (D (τ Q f)) = coeff (-R) (D (τ R f)) := by
  have he : -Q+(Q-R) = -R := by abel
  have h := aff (Q-R) (-Q) (τ R f) (neg_ne_zero.mpr hq)
    (by rw [he]; exact neg_ne_zero.mpr hr)
  rw [law,sub_add_cancel,he] at h
  exact h

include aff deg cl in
theorem origin_annihilates (Q : E) (f : F) :
    (coeff (-Q) (D (τ Q f)) - coeff 0 (D f)) • Q = 0 := by
  let Z := D (τ Q f) - shifted Q (D f)
  have hh : ∀ P, P ≠ 0 → P ≠ -Q → coeff P Z = 0 := by
    intro P hp hn
    unfold Z
    rw [map_sub,shifted_coeff,aff Q _ f hp (by rwa [Ne,add_eq_zero_iff_eq_neg]),sub_self]
  have hc := class_at_one_point (-Q) Z hh
  unfold Z at hc
  rw [map_sub,cl,shifted_class,cl,deg,zero_smul,sub_zero,sub_zero,map_sub,shifted_coeff,
    neg_add_cancel,smul_neg,zero_eq_neg] at hc
  exact hc

include law aff deg cl in
theorem all_shifted (unbounded : ∀ n : ℤ, (∀ R : E, n • R = 0) → n = 0)
    (Q : E) (f : F) : D (τ Q f) = shifted Q (D f) := by
  apply equal_if_degree (by rw [shifted_degree,deg,deg])
  intro P hp
  rw [shifted_coeff]
  by_cases hn : P+Q = 0
  · rw [hn]
    have hq : Q ≠ 0 := by rintro rfl; exact hp (by simpa using hn)
    rw [add_eq_zero_iff_eq_neg.mp hn]
    apply sub_eq_zero.mp
    apply unbounded
    intro R
    by_cases hr : R = 0
    · rw [hr,smul_zero]
    · rw [common_origin τ D law aff hq hr]
      exact origin_annihilates τ D aff deg cl R f
  exact aff Q P f hp hn

section Binary

open BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  [CharP k 2] [CharP K 2] [DecidableEq K] [IsAlgClosed K]
  {A C : k}

theorem high_order (hc : C ≠ 0) (m : ℕ) : ∃ P : Point K A C, addOrderOf P = 2^(m+1) := by
  obtain ⟨Z,hz,hx,_⟩ := realize (A:=A) hc (0:K) (algebraMap k K C)
    (by simp [BinaryHecke.Kloosterman.eqn])
  have h₂ := (x_eq_zero_iff Z).mp hx
  have hpow : ∀ j : ℕ, ∃ P : Point K A C, 2^j • P = Z := by
    intro j
    induction j with
    | zero => exact ⟨Z,by simp⟩
    | succ i ih =>
      obtain ⟨Q,hq⟩ := ih
      have hq' : Q ≠ 0 := by intro h; simp [h] at hq; exact hz hq.symm
      obtain ⟨P,hp⟩ := half_point hc Q hq'
      exact ⟨P,by rw [pow_succ,mul_smul,hp,hq]⟩
  obtain ⟨P,hp⟩ := hpow m
  refine ⟨P,addOrderOf_eq_prime_pow ?_ ?_⟩
  · rwa [hp]
  · rw [pow_succ',mul_smul,hp,h₂]

theorem unbounded (hc : C ≠ 0) (n : ℤ) (hn : ∀ P : Point K A C, n • P = 0) : n = 0 := by
  by_contra h
  obtain ⟨P,hP⟩ := high_order (A := A) (K := K) hc n.natAbs
  have hh : n.natAbs • P = 0 := by
    rcases le_total 0 n with h₁|h₁
    · rw [← natCast_zsmul, Int.natCast_natAbs, abs_of_nonneg h₁,hn]
    · rw [← natCast_zsmul, Int.natCast_natAbs, abs_of_nonpos h₁,neg_smul,hn,neg_zero]
  have he := Nat.le_of_dvd (Int.natAbs_pos.mpr h) (addOrderOf_dvd_of_nsmul_eq_zero hh)
  rw [hP] at he
  exact (Nat.lt_two_pow_self (n := n.natAbs+1)).not_ge (by omega)

end Binary

end BinaryCircle.Weight.Divisors.Weierstrass
