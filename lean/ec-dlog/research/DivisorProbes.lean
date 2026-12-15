import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic parts of the divisor probes. No asymptotic or analytic oracle is assumed here. -/
namespace ECIdentity.DivisorProbes

open Finset

section Identities

variable {R : Type*} [CommRing R]

theorem alternating_endpoint (x : R) (d k : ℕ) :
    (1+x^d)*(∑ i ∈ range (2*k+1), (-x^d)^i) = 1 + x^(d*(2*k+1)) := by
  have h := mul_geom_sum (-x^d) (2*k+1)
  rw [neg_pow,show (-1:R)^(2*k+1) = -1 by
    rw [pow_succ,pow_mul,neg_sq,one_pow,one_pow,one_mul],← pow_mul] at h
  linear_combination -h

theorem one_step (A B : R) (k : ℕ) (h : B^2=A^(2*k+1)) :
    (B^2)*1=A*(A^k)^2 := by
  rw [h,mul_one,← pow_mul,Nat.mul_comm k, pow_succ']

theorem shifted_bumps (x u v : R) (h j a b : ℕ) :
    (x^(a+h)*u)*(x^(b+j)*v)=x^(a+b+h+j)*(u*v) := by
  rw [show a+b+h+j=a+h+(b+j) by omega,pow_add x (a+h)]
  ring

theorem annihilate {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (a : ι → R) (z : ι → R) (i : ι) (hi : i ∈ T) (P : ι → R)
    (h : ∑ j ∈ T, a j*P j*(∏ b ∈ T.erase i, (z j-z b))=0) :
    a i*P i*(∏ b ∈ T.erase i, (z i-z b))=0 := by
  rw [sum_eq_single_of_mem i hi] at h
  · exact h
  · intro j hj hji
    have hz : ∏ b ∈ T.erase i, (z j-z b)=0 :=
      prod_eq_zero (mem_erase.mpr ⟨hji,hj⟩) (sub_self _)
    rw [hz,mul_zero]

theorem moments {ι : Type*} (T : Finset ι) (d : ℕ)
    (a x : ι → R) (P : ℕ → R) (h : ℕ) :
    ∑ j ∈ range (d+1), P j*(∑ i ∈ T, a i*x i^(j+h)) =
    ∑ i ∈ T, a i*(∑ j ∈ range (d+1), P j*x i^j)*x i^h := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  rw [pow_add]
  ring

theorem recurrence_combine {ι : Type*} (T : Finset ι) (m : ℕ)
    (a z : ι → R) (L : ℕ → R)
    (h : ∀ k ∈ range m, ∑ j ∈ T, a j*z j^k=0) :
    ∑ j ∈ T, a j * (∑ k ∈ range m, L k*z j^k)=0 := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  rw [← mul_zero (L k), ← h k hk, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem probe_gap (m u v : R) (he : v=m*u) (hn : (m-1)*u≠0) :
    v≠u := by
  rw [he]
  intro e
  exact hn (by rw [sub_mul,one_mul,e,sub_self])

theorem sum_selected {ι : Type*} (T : Finset ι) (m : R)
    (p : ι → Prop) [DecidablePred p] (f : ι → R)
    (h : ∀ i ∈ T, f i=if p i then m else 0) :
    ∑ j ∈ T, f j=((T.filter p).card : R)*m := by
  rw [sum_congr rfl h,←sum_filter,sum_const,nsmul_eq_mul]

end Identities

section Weights
variable {K : Type*} [Field K]

theorem normalization (A B : K) (k : ℕ) (hA : A≠0)
    (h : B^2=A^(2*k+1)) :
    (B/A^k)^2=A ∧ (B/A^k)^(2*k+1)=B := by
  have h1 : (B/A^k)^2=A := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ (pow_ne_zero k hA)),
      h,←pow_mul,Nat.mul_comm k,pow_succ']
  refine ⟨h1,?_⟩
  rw [pow_succ,pow_mul,h1,mul_div_cancel₀ _ (pow_ne_zero k hA)]

theorem full_orbit (x : K) (r : ℕ) (h : x^r=1) (hn : x≠1) :
    ∑ j ∈ range r, x^j=0 := by
  rw [geom_sum_eq hn,h,sub_self,zero_div]

theorem sum_translate {ι : Type*} [Fintype ι] (f : ι → K) (e : ι ≃ ι)
    (x : K) (hn : x≠1) (h : ∀ i, f (e i)=x*f i) :
    ∑ i, f i=0 := by
  have he := Equiv.sum_comp e f
  simp_rw [h] at he
  rw [←mul_sum] at he
  exact (mul_eq_zero.mp (show (x-1)*(∑ i, f i)=0 by
    rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hn)

end Weights

theorem quadratic_chirp (r z h : ℤ) :
    (z+r*h)^2=z^2+r*(2*h*z+r*h^2) := by ring

theorem adjacent_shifts (r z h : ℤ) :
    (2*h*(z+1)+r*h^2)+(2*h*(z-1)+r*h^2)=4*h*z+2*r*h^2 := by ring

theorem gauss_difference (r a k d : ℤ) :
    (r*(k+d)^2+a*(k+d))-(r*k^2+a*k)=2*r*d*k+r*d^2+a*d := by ring

theorem pole_shift (k a b u v : ℤ) :
    (a+k*b)*u+b*(v-k*u)=a*u+b*v := by ring

theorem conv_pair (b x y z w : ℤ) :
    (x+b*y)*(z+b*w)=x*z+b*(x*w+y*z)+b^2*(y*w) := by ring

theorem cubic_term (x y u l : ℤ) (h : u=x*y) : l*(x*y-u)=0 := by
  rw [h,sub_self,mul_zero]

theorem time_square (v t : ℚ) (ht : 0<t) :
    8*v ≤ (2/t+v*t)^2 := by
  have he : 2/t*t=2 := div_mul_cancel₀ _ ht.ne'
  have e : (2/t+v*t)^2=(2/t-v*t)^2+8*v := by
    linear_combination 4*v*he
  rw [e]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem time_levels :
    8*(5/4:ℚ)=10 ∧ 8*(9/8:ℚ)=3^2 ∧ 8*(1:ℚ)=8 ∧ 8*(3/4:ℚ)=6 := by
  norm_num

#print axioms alternating_endpoint
#print axioms one_step
#print axioms shifted_bumps
#print axioms annihilate
#print axioms moments
#print axioms recurrence_combine
#print axioms probe_gap
#print axioms sum_selected
#print axioms normalization
#print axioms full_orbit
#print axioms sum_translate
#print axioms quadratic_chirp
#print axioms adjacent_shifts
#print axioms gauss_difference
#print axioms pole_shift
#print axioms conv_pair
#print axioms cubic_term
#print axioms time_square
#print axioms time_levels

end ECIdentity.DivisorProbes
