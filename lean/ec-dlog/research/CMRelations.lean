import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local algebra for short endomorphisms. In the descent section the
two input groups need not agree. No elliptic curve or theta-group result
is postulated here. -/
namespace ECIdentity.CMRelations
open Finset

section SectionWeights
variable {R : Type*} [CommRing R] {ι : Type*}

theorem offsets (I : Finset ι) (m h : ι → R) (a : R) :
    (a-∑ i ∈ I, m i*h i)^2 + (∑ i ∈ I,(m i*a+h i)^2) =
      (1+∑ i ∈ I,m i^2)*a^2 + (∑ i ∈ I,m i*h i)^2 + ∑ i ∈ I,h i^2 := by
  have hsum : (∑ i ∈ I,(m i*a+h i)^2) =
      (∑ i ∈ I,m i^2)*a^2 + 2*(∑ i ∈ I,m i*h i)*a + ∑ i ∈ I,h i^2 := by
    simp only [sum_mul,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hsum]
  ring

theorem translated_norm (T l j : R) :
    (T+2*j)^2-4*(l+T*j+j^2) = T^2-4*l := by ring

theorem coordinate (t v T a b w z : R)
    (ha : 2*a=t-2-v*T) (hb : b= -v) (hw : 2*w=T+z) :
    2*(a-b*w)=t-2+v*z := by
  rw [hb]
  linear_combination ha + v*hw

theorem norm (t v T a l q : R)
    (ha : 2*a=t-2-v*T) (hd : v^2*(T^2-4*l)=t^2-4*q) :
    4*(a^2+v*T*a+v^2*l)=4*(q+1-t) := by
  linear_combination (2*a+v*T+t-2)*ha-hd

theorem derivative (a b δ : R) (h : a+1=b*δ) :
    a-b*δ= -1 := by linear_combination h

theorem weighted_coordinates (x y s A B : R) (h : y^2=x^3+A*x+B) :
    (y*s^3)^2=(x*s^2)^3+A*(x*s^2)*s^4+B*s^6 := by
  linear_combination s^6*h

theorem orders (m h : ℕ) (hpos : 2*h < 2*m+3) :
    h≤m+1 ∧ (2*m+3-2*h=1 ↔ h=m+1) := by omega

theorem hit_exponents (a b k : ℕ) (ha : 1≤a) (hb : 1≤b) :
    a-1+2*a+(k+1)*b = 3*a+(k+1)*b-1 ∧
    b-1+3*a+k*b = 3*a+(k+1)*b-1 := by
  rw [Nat.add_mul,one_mul]
  omega

theorem hit (a b δ d ξ : R) (A B k : ℕ) (ha : 1≤A) (hb : 1≤B) :
    (a*ξ^(A-1))*ξ^(2*A)*(d*ξ^((k+1)*B))-
    (b*ξ^(B-1))*ξ^(3*A)*(δ*d*ξ^(k*B)) =
       d*(a-b*δ)*ξ^(3*A+(k+1)*B-1) := by
  obtain ⟨h₁,h₂⟩ := hit_exponents A B k ha hb
  calc
    _ = a*d*ξ^(A-1+2*A+(k+1)*B)-b*δ*d*ξ^(B-1+3*A+k*B) := by
      simp only [pow_add]
      ring
    _ = _ := by rw [h₁,h₂]; ring

theorem product_conductor (I : Finset ι) (f : R) (γ : ι → R) :
    (∏ i ∈ I, f*γ i)=f^I.card*(∏ i ∈ I, γ i) := by
  rw [prod_mul_distrib,prod_const]

theorem nonzero_differential {F : Type*} [Field F]
    (I : Finset ι) (f : F) (δ : ι → F) (hf : f≠0)
    (h : (∏ i ∈ I, δ i)= -(f^I.card)) (j : ι) (hj : j ∈ I) :
    δ j ≠ 0 := by
  intro hz
  rw [prod_eq_zero hj hz] at h
  exact (neg_ne_zero.mpr (pow_ne_zero _ hf)) h.symm

theorem off_origin {F : Type*} [Field F] (s a b x y U V : F)
    (hs : s≠0) (hc : (s*a)*x*V=(s*b)*y*U) :
    a*x*V-b*y*U=0 := by
  apply (mul_eq_zero.mp (show s*(a*x*V-b*y*U)=0 by linear_combination hc)).resolve_left hs

theorem three_shifts {F : Type*} [Field F] (T l : F) (h : (2:F)≠0) :
    l ≠ 0 ∨ l+T+1 ≠ 0 ∨ l+2*T+4 ≠ 0 := by
  by_contra! bad
  apply h
  linear_combination bad.1 - 2 * bad.2.1 + bad.2.2

theorem determinant_ascent (x y z w m : R) (h : m^2 ∣ (m*x)*(m*y)-z*w) :
    m^2 ∣ z*w := by
  obtain ⟨a,ha⟩ := h
  exact ⟨x*y-a,by linear_combination -ha⟩

theorem candidate_rate (t ρ : R) (ht : ρ*t^2=12) :
    2*6+ρ*t^2 = 2*12 ∧ 12*12=(12*ρ)*t^2 := by
  constructor
  · rw [ht]; ring
  · linear_combination -12*ht

end SectionWeights

section Descent
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
         (μ : G →+ H) (P Q : G) (x r j s : ℕ)

def Progression {A : Type*} [AddCommGroup A] (U V : A) (u r : ℕ) :=
  u<r ∧ ∀ i : ℕ, i • U=V ↔ ∃ k : ℕ, i=u+r*k

theorem image (i : ℕ) (h : i • P=Q) : i • μ P=μ Q := by
  rw [← map_nsmul, h]

theorem projected_kernel (h : Progression (μ P) (μ Q) x r) :
    μ (r • P)=0 ∧ μ (Q-x • P)=0 := by
  have h0 := (h.2 x).mpr ⟨0,by simp⟩
  have h1 := (h.2 (x+r)).mpr ⟨1,by simp⟩
  rw [add_smul,h0] at h1
  rw [map_sub,map_nsmul,map_nsmul,h0,sub_self]
  exact ⟨add_left_cancel (h1.trans (add_zero _).symm),rfl⟩

theorem remainder (i : ℕ) (h : Progression (μ P) (μ Q) x r) (hi : i • P=Q) :
    ∃ k : ℕ, i=x+r*k ∧ k • (r • P)=Q-x • P := by
  obtain ⟨k,rfl⟩ := (h.2 i).mp (image μ P Q i hi)
  rw [add_smul,Nat.mul_comm r k,mul_smul,add_comm] at hi
  exact ⟨k,rfl,eq_sub_iff_add_eq.mpr hi⟩

theorem solve (h : Progression (μ P) (μ Q) x r)
    (h' : Progression (r • P) (Q-x • P) j s) :
    Progression P Q (x+r*j) (r*s) := by
  constructor
  · have h1 := h.1
    have h2 : j+1≤s := h'.1
    have hb := Nat.mul_le_mul_left r h2
    rw [Nat.mul_add,Nat.mul_one] at hb
    omega
  · intro i
    constructor
    · intro hi
      obtain ⟨k,hk,he⟩ := remainder μ P Q x r i h hi
      obtain ⟨t,ht⟩ := (h'.2 k).mp he
      exact ⟨t,by rw [hk,ht]; ring⟩
    · rintro ⟨t,rfl⟩
      have ht := (h'.2 (j+s*t)).mpr ⟨t,rfl⟩
      rw [show x+r*j+r*s*t=x+r*(j+s*t) by ring,add_smul,
        Nat.mul_comm r (j+s*t),mul_smul,ht,add_comm,sub_add_cancel]

theorem reject (h : Progression (μ P) (μ Q) x r)
    (hn : ∀ k : ℕ, k • (r • P)≠Q-x • P) (i : ℕ) : i • P≠Q := by
  intro hi
  obtain ⟨k,_,hk⟩ := remainder μ P Q x r i h hi
  exact hn k hk

theorem faithful (M : ℕ) (hp : M • P=0) (hq : M • Q=0)
    (hinj : ∀ U, M • U=0 → μ U=0 → U=0) (i : ℕ) :
    i • μ P=μ Q ↔ i • P=Q := by
  refine ⟨fun hi => sub_eq_zero.mp (hinj (i • P-Q) ?_ ?_),image μ P Q i⟩
  · rw [nsmul_sub,smul_comm M i,hp,hq,smul_zero,sub_zero]
  · rw [map_sub,map_nsmul,hi,sub_self]

end Descent

#print axioms offsets
#print axioms translated_norm
#print axioms coordinate
#print axioms norm
#print axioms derivative
#print axioms weighted_coordinates
#print axioms orders
#print axioms hit_exponents
#print axioms hit
#print axioms product_conductor
#print axioms nonzero_differential
#print axioms off_origin
#print axioms three_shifts
#print axioms determinant_ascent
#print axioms candidate_rate
#print axioms image
#print axioms projected_kernel
#print axioms remainder
#print axioms solve
#print axioms reject
#print axioms faithful

end ECIdentity.CMRelations
