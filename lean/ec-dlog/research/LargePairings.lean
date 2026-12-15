import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Scalar degeneracy, the two-candidate twist formula, and counting estimates. -/
namespace ECIdentity.LargePairings

section Endomorphisms
variable {F : Type*} [CommRing F]

theorem discriminant (u v s d : F) :
    4*(u^2+u*v*s+v^2*d)-(2*u+v*s)^2 = v^2*(4*d-s^2) := by ring

theorem degree_shift (a l c s d : F) :
    (1+c*a)^2+(1+c*a)*(a*l)*s+(a*l)^2*d-1=
    a*(2*c+a*c^2+(1+c*a)*l*s+a*l^2*d) := by ring

theorem scalar_coeff (c x y : F) : x*(c*y)-y*(c*x)=0 := by ring

theorem alternating_zero (x y u v : F) :
    (x+u)*(y+v)-(x-u)*(y-v)=2*(x*v+u*y) := by ring

theorem swu (a b x z : F) (e : a*z*(1+z)*x= -b*(1+z+z^2)) :
    (z*x)^3+a*(z*x)+b = z^3*(x^3+a*x+b) := by
  linear_combination (1-z)*e

theorem quartic (x y v a b : F) (he : y^2=x^3+a*x) (hv : v^4*a=b) :
    (v^3*y)^2=(v^2*x)^3+b*(v^2*x) := by
  linear_combination (v^6)*he + (v^2*x)*hv

theorem quartic_minus (x y v : F) :
    ((-v)^2*x,(-v)^3*y)=(v^2*x,-(v^3*y)) := by
  apply Prod.ext <;> simp only <;> ring
end Endomorphisms

section Kernel
variable {F : Type*} [Field F]
theorem same_line (x y z w c d : F) (h : c≠0 ∨ d≠0)
    (hx : x*c+y*d=0) (hz : z*c+w*d=0) : x*w-z*y=0 := by
  rcases h with h|h
  · have H : (x*w-z*y)*c=0 := by linear_combination w*hx - y*hz
    exact (mul_eq_zero.mp H).resolve_right h
  · have H : (x*w-z*y)*d=0 := by linear_combination x*hz - z*hx
    exact (mul_eq_zero.mp H).resolve_right h

theorem restore_ratio (g h : F) (i : ℕ) :
    (g⁻¹)^i=h⁻¹ ↔ g^i=h := by rw [inv_pow,inv_inj]

theorem discriminant_size (a b z : ℕ) (ha : z*a>0)
    (hb : 2*(z*a)+2≤z*b) : 3≤b := by
  by_contra! H
  have aa : 1≤a := by
    by_contra! G
    have h0 : a=0 := by omega
    rw [h0,Nat.mul_zero] at ha
    omega
  have hl : z≤z*a := by simpa using Nat.mul_le_mul_left z aa
  have hu : z*b≤z*2 := Nat.mul_le_mul_left z (by omega)
  omega

theorem retain_cubic (g d q w : ℕ) (hg : 0<g) (hw : 3≤w)
    (hd : g^w ∣ d) (hp : 0<d) (hq : d≤4*q) : g^3≤4*q := by
  exact (Nat.pow_le_pow_right hg hw).trans ((Nat.le_of_dvd hp hd).trans hq)
end Kernel

section Bounds
theorem small_side (l ε δ : ℚ) (h : l*δ≤1)
    (hq : ε=δ^3) : l*ε ≤ δ^2 := by
  rw [hq,show l*δ^3=l*δ*δ^2 by ring]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg δ)).trans (by simp)

theorem large_side (l δ : ℚ) (h : 1≤l*δ) : 1 ≤ l^2*δ^2 := by
  rw [←mul_pow]
  nlinarith

theorem union_cost (l ε δ x : ℚ) (h : ε=δ^3) (h1 : x*l^2≤1)
    (h2 : x≤l*ε) : x≤δ^2 := by
  by_cases c : l*δ≤1
  · rw [h,show l*δ^3=l*δ*δ^2 by ring] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_right c (sq_nonneg δ)).trans (by simp))
  · have h3 := large_side l δ (le_of_not_ge c)
    have hn : 0<l^2 := by
      have h0 : l≠0 := by intro hc; simp [hc] at c
      exact sq_pos_of_ne_zero h0
    apply (mul_le_mul_iff_left₀ hn).mp
    rw [mul_comm (δ^2)]
    exact h1.trans h3

theorem subset_ratio (m u h j : ℕ) (hu : u≤4*m) (hh : 8*h≤u)
    (hj : j<h) : u-j ≤ 8*(m-j) := by omega

theorem probability_threshold (N q l : ℚ) (hn : 9*q≤10*N)
    (hl : 20≤l) (hq : 100≤q) :
    1/3 < (N*(1-1/l)-5)/(2*q) := by
  have h : 1/l≤1/20 := by
    apply (div_le_div_iff₀ (by linarith : 0<l) (by norm_num : (0:ℚ)<20)).mpr
    linarith
  have ht := mul_le_mul_of_nonneg_left h (show 0≤N by linarith)
  apply (lt_div_iff₀ (show 0<2*q by linarith)).mpr
  nlinarith

theorem amplification (U h b : ℕ) (hu : 2^b ≤ U^h) :
    2^(2*b) ≤ (U^h)^2 := by
  rw [Nat.mul_comm 2 b,pow_mul]
  exact Nat.pow_le_pow_left hu _
end Bounds

#print axioms discriminant
#print axioms degree_shift
#print axioms scalar_coeff
#print axioms alternating_zero
#print axioms swu
#print axioms quartic
#print axioms quartic_minus
#print axioms same_line
#print axioms restore_ratio
#print axioms discriminant_size
#print axioms retain_cubic
#print axioms small_side
#print axioms large_side
#print axioms union_cost
#print axioms subset_ratio
#print axioms probability_threshold
#print axioms amplification

end ECIdentity.LargePairings
