import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic identities for pullback, the parity character, first jets
and the limitation of paths made of balanced increments. -/
namespace ECIdentity.ThetaProjection
open Finset

section Polarization
variable {R : Type*} [CommRing R] {ι : Type*}

theorem expand_pullback (I : Finset ι) (b v : ι → R) (t : R) :
    ∑ j ∈ I, (b j*t+v j)^2 =
      (∑ j ∈ I, b j^2)*t^2+2*(∑ j ∈ I, b j*v j)*t+∑ j ∈ I, v j^2 := by
  simp only [sum_mul,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem orthogonal (I : Finset ι) (b v : ι → R) (t M : R)
    (hs : ∑ j ∈ I, b j^2=M) (hk : ∑ j ∈ I, b j*v j=0) :
    ∑ j ∈ I, (b j*t+v j)^2 = M*t^2+∑ j ∈ I, v j^2 := by
  rw [expand_pullback,hs,hk,mul_zero,zero_mul,add_zero]

theorem orthogonal_kernel (I : Finset ι) (b : ι → R) (w M : R)
    (hm : ∑ i ∈ I, b i^2=M) :
    (∑ i ∈ I, b i * (-(b i*w))) = -M*w := by
  rw [←hm,neg_mul,sum_mul,←sum_neg_distrib]
  simp only [← mul_assoc,mul_neg,pow_two]

theorem character (a : R) (h : a^2=1) (j : ℕ) (hM : a^(2*j+1)=1) :
    a=1 := by
  rw [pow_succ,pow_mul,h,one_pow,one_mul] at hM
  exact hM

theorem scale_change (u : R) (j m : ℕ) (h : u^m=1) :
    u^(j^2*m)=1 := by
  rw [Nat.mul_comm,pow_mul,h,one_pow]

theorem sum_nonzero (I : Finset ι) (v : ι → R) (h : ∑ i ∈ I, v i≠0) :
    ∃ i ∈ I, v i≠0 := by
  by_contra! h0
  exact h (sum_eq_zero h0)

end Polarization

section Algebra
variable {R : Type*} [CommRing R]

theorem half_square (x a e : R) :
    (3*x^2+a)^2-4*(2*x+e)*(x^3+a*x-e^3-a*e) =
     ((x-e)^2-(3*e^2+a))^2 := by ring

theorem quartic_value (x h c : R) :
    (x*h^2)^2-c*h^4=(x^2-c)*h^4 := by ring

theorem tangent_point (x y a d v : R) (he : y^2=x^3+a*x+d) :
    2*y*(-(3*x^2+a)*v) - (3*x^2+a)*(-2*y*v) = 0 ∧
       y^2-x^3-a*x=d := by
  constructor
  · ring
  · linear_combination he

theorem shifted_product (a b c d t : R) (ht : t^2=0) :
    (a+b*t)*(c+d*t)=a*c+(b*c+a*d)*t := by
  linear_combination b*d*ht

theorem derivative_scale (z l : R) :
    l*z-l^2*z=(l-l^2)*z := by ring

theorem odd_subtraction (c d t : R) :
    (c+d*t)-(c+d*(-t))=2*d*t := by ring

theorem telescoping_ratio (a b c d : R) :
    (a*d-b*c)*c + b*(c^2-d^2) = d*(a*c-b*d) := by ring

end Algebra

section Width

theorem small_orthogonal (m t : ℤ) (h : m ∣ t) (hlo : -m<t) (hhi : t<m) :
    t=0 := by
  obtain ⟨k,hk⟩:=h
  have hm : 0<m := by omega
  by_cases hneg : k<0
  · have hle:=mul_le_mul_of_nonneg_left (show k≤-1 by omega) hm.le
    nlinarith
  · by_cases hpos : 0<k
    · have hge:=mul_le_mul_of_nonneg_left (show 1≤k by omega) hm.le
      nlinarith
    · rw [hk,show k=0 by omega,mul_zero]

theorem path_norm {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (e : ι → ℤ) (b : κ → ℤ) (r : κ → ι → ℤ)
    (h : ∀ i ∈ I, e i=∑ k ∈ J, b k*r k i) :
    (∑ i ∈ I, e i^2)=∑ k ∈ J, b k*(∑ i ∈ I, e i*r k i) := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [pow_two]
  conv_lhs =>
    rhs
    rw [h i hi]
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem path_obstruction {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (e : ι → ℤ) (b : κ → ℤ) (r : κ → ι → ℤ) (M : ℤ)
    (h : ∀ i ∈ I, e i=∑ k ∈ J, b k*r k i)
    (hdiv : ∀ k ∈ J, M ∣ ∑ i ∈ I, e i*r k i)
    (hpos : 0<∑ i ∈ I,e i^2) :
    ∃ k ∈ J, (∑ i ∈ I,e i*r k i)≤ -M ∨ M≤∑ i ∈ I,e i*r k i := by
  by_contra! he
  rw [path_norm I J e b r h] at hpos
  have hz : ∑ k ∈ J, b k*(∑ i ∈ I, e i*r k i)=0 := by
    apply sum_eq_zero
    intro k hk
    rw [small_orthogonal M _ (hdiv k hk) (he k hk).1 (he k hk).2,mul_zero]
  omega

end Width

#print axioms expand_pullback
#print axioms orthogonal
#print axioms orthogonal_kernel
#print axioms character
#print axioms scale_change
#print axioms sum_nonzero
#print axioms half_square
#print axioms quartic_value
#print axioms tangent_point
#print axioms shifted_product
#print axioms derivative_scale
#print axioms odd_subtraction
#print axioms telescoping_ratio
#print axioms small_orthogonal
#print axioms path_norm
#print axioms path_obstruction

end ECIdentity.ThetaProjection
