import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Algebraic identities and the variance argument in affine-cubic.md.
The geometric disjointness and point estimates are inputs, not conclusions. -/
namespace ECIdentity.AffineCubic
section Algebra
variable {F : Type*} [Field F]

theorem translate (h h' h'' u : F) (hs : h+h'+h''=0) :
    (h'+u)*(h''+u)=h^2-u*h+u^2+(h*h'+h*h''+h'*h'') := by
  linear_combination (u-h)*hs

theorem chart (h u w A H C : F) :
    let L := A*(w+u)
    let v := C-L*u-A*(u^2+H)
    v+L*(h+u)+A*(h^2-u*h+u^2+H)=A*h^2+(A*w)*h+C := by
  dsimp
  ring

theorem affine_power (h u a : F) (p r : ℕ) [Fact p.Prime] [CharP F p]
    (hh : h^(p^r)=a*h) :
    (h+u)^(p^r)=a*(h+u)+(u^(p^r)-a*u) := by
  rw [add_pow_char_pow, hh]
  ring

theorem difference (Y t a b c : F) (p r : ℕ) [Fact p.Prime] [CharP F p]
    (ha : a ≠ 0) (ht : t ≠ 0)
    (hh : t^(p^r)=a*t+b) (hy : Y^(p^r+1)-b*Y=a*c) :
    ((Y^(p^r)-b)/a+Y)-t-c/t= -((Y-t)^(p^r+1))/(a*t) := by
  rw [pow_succ, sub_pow_char_pow, hh]
  rw [pow_succ] at hy
  field_simp
  linear_combination hy

theorem cubic (Z v L e f g a t u w Y W : F) (m : ℕ)
    (a0 : a ≠ 0) (t0 : t ≠ 0) (u0 : u ≠ 0) (w0 : w ≠ 0)
    (ht : v+L*Z-e= -L*((Y-t)^(m*2))/(a*t))
    (hu : v+L*Z-f= -L*((Y-u)^(m*2))/(a*u))
    (hw : v+L*Z-g= -L*((Y-w)^(m*2))/(a*w))
    (root : W^2= -(L^3)/(a^3*(t*u*w))) :
    (W*(Y-t)^m*(Y-u)^m*(Y-w)^m)^2=(v+L*Z-e)*(v+L*Z-f)*(v+L*Z-g) := by
  rw [ht, hu, hw, mul_pow, mul_pow, mul_pow, root, pow_mul, pow_mul, pow_mul]
  field_simp

theorem collision (Y Y' a b : F) (p r : ℕ) [Fact p.Prime] [CharP F p]
    (ha : a ≠ 0) :
    ((Y^(p^r)-b)/a+Y)-((Y'^(p^r)-b)/a+Y')=Y-Y'+(Y-Y')^(p^r)/a := by
  rw [sub_pow_char_pow]
  field_simp
  ring

theorem singular (t u c : F) (ht : t ≠ 0) (hu : u ≠ 0) :
    (t+c/t)-(u+c/u)=(t-u)*(1-c/(t*u)) := by
  field_simp
  ring

theorem fiber (A B c w u : F) (h : A ≠ 0) (g : B ≠ 0)
    (hw : w=A/B-u) (hc : c=B/A) : (w+u)*c=1 := by
  rw [hw, hc, sub_add_cancel]
  field_simp
end Algebra

section SecondMoment

theorem centered {I : Type*} (S : Finset I) (f : I → ℤ) (L : ℤ) :
    ∑ w ∈ S, (f w-L)^2 =
      (∑ w ∈ S, (f w)^2)-2*L*(∑ w ∈ S, f w)+S.card*L^2 := by
  simp_rw [show ∀ x : ℤ, (x-L)^2=x^2-2*L*x+L^2 from fun x => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

theorem missing {I : Type*} (S : Finset I) (f : I → ℤ) (L : ℤ) :
    ((S.filter (fun w => f w=0)).card : ℤ)*L^2 ≤ ∑ w ∈ S, (f w-L)^2 := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  calc
    _ = ∑ w ∈ S.filter (fun w => f w=0), (f w-L)^2 := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [(Finset.mem_filter.mp hw).2, zero_sub, neg_sq]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
       (fun i _ _ => sq_nonneg _)

theorem estimate (L q X Y A B M : ℤ) (hL : 0 ≤ L)
    (first : L*(q-A) ≤ X)
    (second : Y ≤ M*L*(q+1)+L^2*(q+B)) :
    Y-2*L*X+q*L^2 ≤ M*L*(q+1)+L^2*(2*A+B) := by
  have h := mul_le_mul_of_nonneg_left first hL
  linarith
end SecondMoment

#print axioms translate
#print axioms chart
#print axioms affine_power
#print axioms difference
#print axioms cubic
#print axioms collision
#print axioms singular
#print axioms fiber
#print axioms centered
#print axioms missing
#print axioms estimate

end ECIdentity.AffineCubic
