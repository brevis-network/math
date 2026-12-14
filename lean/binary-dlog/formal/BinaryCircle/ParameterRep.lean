import BinaryCircle.ParameterOrder
import BinaryCircle.WeightPrincipal

/-!
# Exact divisors from parameter orders

On a Weierstrass curve over an algebraically closed field the order
read from any normalized parameter equals the coefficient in the
divisor. Checking all affine points is sufficient for the converse
because the prescribed divisor has degree zero.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine FreeAbelianGroup

theorem coeff_point {E : Type*} [DecidableEq E] (P Q : E) :
    coeff P (of Q) = if P = Q then 1 else 0 := by
  simp [coeff,Finsupp.single_apply,eq_comm]

variable {K : Type*} [Field K] [DecidableEq K] {W : Affine K}

theorem finiteDiv_coeff (s : Multiset W.Point) (P : W.Point) :
    coeff P (finiteDiv s) = s.count P := by
  induction s using Multiset.induction_on with
  | empty => simp [finiteDiv]
  | cons Q s ih =>
    rw [finiteDiv,Multiset.map_cons,Multiset.sum_cons,map_add,coeff_point]
    unfold finiteDiv at ih
    rw [ih]
    by_cases he : P = Q
    · subst Q
      rw [Multiset.count_cons_self,if_pos rfl]
      omega
    · rw [Multiset.count_cons_of_ne he,if_neg he,zero_add]

theorem degree_ext {Z Z' : FreeAbelianGroup W.Point} (hd : deg₁ W.Point Z = deg₁ W.Point Z')
    (hc : ∀ P : W.Point, P ≠ 0 → coeff P Z = coeff P Z') : Z = Z' := by
  let T := Z-Z'
  have hz : deg₁ W.Point T = 0 := by rw [show T = _ from rfl,map_sub,hd,sub_self]
  have hs (P : W.Point) (hp : P ∈ T.support) : P = 0 := by
    by_contra hn
    apply (mem_support_iff _ _).mp hp
    rw [show T = _ from rfl,map_sub,hc P hn,sub_self]
  have he : T = deg₁ W.Point T • of (0 : W.Point) := by
    conv_lhs => rw [T.eq_sum_support_coeff_smul_of]
    conv_rhs => rw [T.eq_sum_support_coeff_smul_of,map_sum,Finset.sum_smul]
    refine Finset.sum_congr rfl fun P hp => ?_
    rw [map_zsmul,deg₁,lift_apply_of,smul_eq_mul,mul_one,hs P hp]
  rw [hz,zero_smul] at he
  exact sub_eq_zero.mp he

variable [IsAlgClosed K] [W.IsElliptic]

theorem Parameter.order_divisor {P : W.Point} {hP : P ≠ 0} (t : Parameter P hP)
    (f : W.FunctionFieldˣ) : SeriesOrder (t.field f.val) (coeff P (divisor f)) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := fraction f
  obtain ⟨s,_,hs⟩ := factor_ideal W (Ideal.span {a}) (mt Ideal.span_singleton_eq_bot.mp ha)
  obtain ⟨r,_,hr⟩ := factor_ideal W (Ideal.span {b}) (mt Ideal.span_singleton_eq_bot.mp hb)
  rw [divisor_div,(finite_rep a ha s hs).complete.divisor_eq,
    (finite_rep b hb r hr).complete.divisor_eq,Units.val_div_eq_div_val]
  simp only [map_sub,map_zsmul,finiteDiv_coeff,coeff_point,if_neg hP,smul_zero,sub_zero]
  exact t.order_ratio hs hr

theorem parameter_criterion (t : ∀ P : W.Point, ∀ hP : P ≠ 0, Parameter P hP)
    (f : W.FunctionFieldˣ) (Z : FreeAbelianGroup W.Point) :
    Rep f Z ↔ deg₁ W.Point Z = 0 ∧
      ∀ P hP, SeriesOrder ((t P hP).field f.val) (coeff P Z) := by
  constructor
  · intro h
    rw [← h.divisor_eq]
    exact ⟨(rep_divisor f).2,fun P hP => (t P hP).order_divisor f⟩
  · rintro ⟨hd,hc⟩
    have he : Z = divisor f := degree_ext (hd.trans (rep_divisor f).2.symm)
      (fun P hP => (hc P hP).unique ((t P hP).order_divisor f))
    rw [he]
    exact rep_divisor f

end BinaryCircle.Weight.Divisors.Weierstrass
