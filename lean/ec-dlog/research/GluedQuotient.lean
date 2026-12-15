import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
/-! Arithmetic steps for the subgroup, common solution and reflection tests.
No premise asserts a decision oracle for discrete logarithms. -/
namespace ECIdentity.GluedQuotient
open Finset

section Gluing
variable {G W : Type*} [AddCommGroup G] [AddCommGroup W]

theorem graph_kernel (f : G → W) (hf : Function.Injective f) (hz : f 0 = 0)
    (x r u : G) (hx : x=r+u) (hw : f u=0) : x=r := by
  have h0 : u=0 := hf (hw.trans hz.symm)
  rw [hx,h0,add_zero]

theorem common_intersection (r u : G) (i : G →+ W)
    (a : W) (ha : a=i u) : (r+u, -a)=(r,0)+(u,-i u) := by
  simp [ha]

theorem odd_intersection (x : G) (k : ℕ) (hneg : x= -x)
    (hodd : (2*k+1) • x=0) : x=0 := by
  have h2 : (2:ℕ) • x = 0 := by
    rw [two_smul]
    conv_lhs =>
      lhs
      rw [hneg]
    exact neg_add_cancel x
  rw [add_smul,one_smul,Nat.mul_comm,mul_smul,h2,smul_zero,zero_add] at hodd
  exact hodd

theorem pullback_degree (du dv j r : ℕ) (hp : du+dv=4*j)
    (ht : j<4*r) (hh : du=0 ∨ 16*r≤du) :
    du=0 := by omega

theorem square_index (d : ℕ) (hd : d^2=1) : d=1 := by
  rw [pow_two] at hd
  have he := Nat.le_of_dvd (show 0 < 1 by decide) (show d ∣ 1 from ⟨d,hd.symm⟩)
  have h : d ≠ 0 := by rintro rfl; simp at hd
  omega

theorem full_order (r M d : ℕ) (hm : M=r*d) (hd : d^2=1) :
    r=M := by rw [hm,square_index d hd,Nat.mul_one]

theorem compatible_shift {T : Type*} (f : G → T) (eq : ∀ x y : G, f x=f y ↔ x-y=0)
    (x y : G) (h : f x=f y) : x=y :=
  sub_eq_zero.mp ((eq x y).mp h)

theorem step_relation (P : G) (n d : ℕ) (h : (n*d) • P = -P) :
    n • (d • P) = -P := by rwa [← mul_smul]

end Gluing

section Projection
variable {F : Type*} [Field F] {ι : Type*}

theorem all_minors (a b : ι → F) (k : ι) (ha : a k ≠ 0)
    (hb : b ≠ 0)
    (h : ∀ i, a k*b i=b k*a i) :
    ∃ c : F, c ≠ 0 ∧ ∀ i, b i=c*a i := by
  have hb' : b k ≠ 0 := by
    intro hz
    apply hb
    ext i
    have hi := h i
    rw [hz,zero_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left ha
  refine ⟨b k/a k, div_ne_zero hb' ha, ?_⟩
  intro i
  field_simp
  linear_combination h i

theorem proportional (a b : ι → F) (c : F) (h : ∀ i, b i=c*a i) (i j : ι) :
    a i*b j = b i*a j := by rw [h i,h j]; ring

theorem fixed_negative (a : ι → F) (s : ι → Prop) [DecidablePred s]
    (h : ∀ i, s i → a i=0) :
    (fun i => if s i then -a i else a i) = a := by
  funext i
  by_cases hs : s i
  · simp [hs,h i hs]
  · simp [hs]

theorem repeat_quotient {κ : Type*} (I : Finset ι) (J : Finset κ) (f : ι → F) :
    (∑ i ∈ I, ∑ _ ∈ J, f i) = J.card • ∑ i ∈ I, f i := by
  simp only [sum_const,nsmul_eq_mul,mul_sum]

theorem repeated_minors (n : F) (hn : n≠0) (a b c d : F) :
    (n*a)*(n*d)=(n*b)*(n*c) ↔ a*d=b*c := by
  rw [show (n*a)*(n*d)=n^2*(a*d) by ring,show (n*b)*(n*c)=n^2*(b*c) by ring]
  exact mul_right_inj' (pow_ne_zero 2 hn)

theorem translate_origin (a : F) (ha : a ≠ 0) :
    (-(a)*(-a))^2 = a^4 ∧ a^4 ≠ 0 := by
  exact ⟨by ring,pow_ne_zero 4 ha⟩

end Projection

section Costs
theorem step_norm (v B : ℕ) (h : v≤B) : v^2+1≤B^2+1 := by
  exact Nat.add_le_add_right (Nat.pow_le_pow_left h 2) 1

theorem mask_zero (t b v : ℤ) : (v*b)*t-b*(v*t)=0 := by ring

theorem path_weight (v j a u : ℤ) :
    (a*j+u)^2-v*j^2 = (a^2-v)*j^2+2*(a*u)*j+u^2 := by ring

theorem multiplier (i j : ℤ) : (i+j)^2-i^2-j^2=2*i*j := by ring

theorem norm_frame (M n : ℤ) : 4*(M*n)^2=4*M^2*n^2 := by ring

theorem exceptional_pair :
    1^2+(30:ℕ)^2=17*53 ∧ (30*30+1:ℕ)%53=0 ∧ 4*53≤901 := by decide
end Costs
#print axioms graph_kernel
#print axioms common_intersection
#print axioms odd_intersection
#print axioms pullback_degree
#print axioms square_index
#print axioms full_order
#print axioms compatible_shift
#print axioms step_relation
#print axioms all_minors
#print axioms proportional
#print axioms fixed_negative
#print axioms repeat_quotient
#print axioms repeated_minors
#print axioms translate_origin
#print axioms step_norm
#print axioms mask_zero
#print axioms path_weight
#print axioms multiplier
#print axioms norm_frame
#print axioms exceptional_pair

end ECIdentity.GluedQuotient
