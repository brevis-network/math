import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar identities in the small-subfield selection argument.
The character bounds and the geometric arguments are external inputs. -/
namespace ECIdentity.SubfieldSelection

section Algebra
variable {F : Type*} [Field F]

theorem cross_step (v w u t L : F)
    (hc : L*(v-t)*(w-u)=(v-u)*(w-t)) :
    ((1-L)*(v-u)+L*(t-u))*(w-t)=L*(t-u)*((v-u)-(t-u)) := by
  linear_combination -hc

theorem step_det (L v : F) :
    L*v*(L*v)-(-L*v^2)*(1-L)=L*v^2 := by ring

theorem step_sign (L v : F) :
    L*(-v)= -(L*v) ∧ -L*(-v)^2= -L*v^2 := by
  constructor <;> ring

theorem root_split (P H c : F) (e : P^2-4*c=H^2) :
    (P-H)*(P+H)=4*c := by linear_combination e

theorem ratio_factor (a b c : F)
    (hb : a+b ≠ 0) (hc : b+c ≠ 0) (ha : a ≠ 0) (h : b ≠ 0) :
    (1-(1+c/b))/((1+b/a)*(1+c/b))= -(a*c)/((a+b)*(b+c)) := by
  field_simp
  ring

theorem square_chart (a A l : F)
    (hl : l=a-A) (ha : a ≠ 0) (hb : 1-a ≠ 0) :
    ((-A+l)/(-a))^2-1= -4*A*l/a^2 ∧
    ((1-A+l)/(1-a))^2-1=4*(1-A)*l/(1-a)^2 := by
  rw [hl]
  constructor <;> field_simp <;> ring

theorem prescribed_ratio (L a A : F)
    (h : A*(L*a^2-(1-a)^2)=L*a^2) :
    A*(1-a)^2=L*a^2*(A-1) := by
  linear_combination -h

theorem inv_det (a A : F) :
    A*(-A)-(a^2-2*a*A)*1= -((a-A)^2) := by ring

theorem trace_zero (a b c d : F) (tr : a+d=0) :
    a*a+b*c= -(a*d-b*c) ∧ a*b+b*d=0 ∧
    c*a+d*c=0 ∧ c*b+d*d= -(a*d-b*c) := by
  obtain rfl : d = -a := by linear_combination tr
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem double_return (A B C D : F) (tr : A+D=0)
    (det : A*D-B*C ≠ 0) (x y z : F)
    (h : y*(C*x+D)=A*x+B)
    (g : z*(C*y+D)=A*y+B) : z=x := by
  apply mul_left_cancel₀ det
  linear_combination (z*C-A)*h - (C*x+D)*g +
    (z*(C*x+D)-A*x-B)*tr

theorem power_ratio (v w t u x y : F) (e d : ℕ)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : v=x^2 * t^(2*e) * u^(2*d))
    (g : w=y^2) :
    v/w=((x/y)*t^e*u^d)^2 := by
  rw [h,g,mul_pow,mul_pow,div_pow,mul_comm 2 e,mul_comm 2 d,pow_mul,pow_mul]
  field_simp

end Algebra

section Budget

theorem majorant {I : Type*} (U B : Finset I) (f : I → I)
    (hf : ∀ i ∈ B, f i ∈ U)
    (hi : ∀ x ∈ B, ∀ y ∈ B, f x=f y → x=y) :
    B.card ≤ U.card := by
  exact Finset.card_le_card_of_injOn f hf hi

theorem split_budget {I : Type*} (S : Finset I)
    (h f : I → ℝ) (bad : I → Prop) [DecidablePred bad] (m M e : ℝ)
    (hp : ∀ i ∈ S, 0 ≤ h i)
    (hm : ∀ i ∈ S, h i ≤ m)
    (hM : ∑ i ∈ S, h i ≤ M) (he : 0 ≤ e)
    (hf : ∀ i ∈ S, f i ≤ 1)
    (ht : ∀ i ∈ S, ¬bad i → f i ≤ e) :
    ∑ i ∈ S, h i*f i ≤ (S.filter bad).card*m+e*M := by
  have h0 : ∀ i ∈ S, h i*f i ≤ (if bad i then m else 0)+e*h i := by
    intro i hi
    by_cases hb : bad i
    · rw [if_pos hb]
      calc
        _ ≤ h i*1 := mul_le_mul_of_nonneg_left (hf i hi) (hp i hi)
        _ ≤ _ := by rw [mul_one]; exact (hm i hi).trans
                        (le_add_of_nonneg_right (mul_nonneg he (hp i hi)))
    · rw [if_neg hb, zero_add,mul_comm]
      exact mul_le_mul_of_nonneg_right (ht i hi hb) (hp i hi)
  refine (Finset.sum_le_sum h0).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hM he) _

#print axioms majorant
#print axioms split_budget
end Budget

#print axioms cross_step
#print axioms step_det
#print axioms step_sign
#print axioms root_split
#print axioms ratio_factor
#print axioms square_chart
#print axioms prescribed_ratio
#print axioms inv_det
#print axioms trace_zero
#print axioms double_return
#print axioms power_ratio

end ECIdentity.SubfieldSelection
