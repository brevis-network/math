import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial identities for formal reconstruction, ascent via an image,
and the index of the annihilating ideal. -/
namespace ECIdentity.CMArithmetic
section Formal
variable {R : Type*} [CommRing R]

theorem slope_equation (A B x y z w : R)
    (hx : x=z^3+A*z*x^2+B*x^3) (hy : y=w^3+A*w*y^2+B*y^3) :
    (x-y)*(1-A*w*(x+y)-B*(x^2+x*y+y^2)) =
      (z-w)*(z^2+z*w+w^2+A*x^2) := by
  linear_combination hx-hy

theorem secant_polynomial (A B u c z : R) :
    z^3+A*z*(u*z+c)^2+B*(u*z+c)^3-(u*z+c) =
    (1+A*u^2+B*u^3)*z^3+(2*A*u+3*B*u^2)*c*z^2+
    ((A+3*B*u)*c^2-u)*z+(B*c^3-c) := by ring

theorem vieta (A B u c z w r : R)
    (he : (z+w+r)*(1+A*u^2+B*u^3)= -(2*A*u+3*B*u^2)*c) :
    (-r)*(1+A*u^2+B*u^3) =
    (z+w)*(1+A*u^2+B*u^3)+(2*A*u+3*B*u^2)*c := by
  linear_combination -he

theorem discriminant (a v T l : R) :
    4*(a^2+a*v*T+v^2*l)-(2*a+v*T)^2=v^2*(4*l-T^2) := by ring

theorem norm_matrix (a b T l : R) :
    a*(a+b*T)-b*(-l*b)=a^2+T*a*b+l*b^2 := by ring

theorem split_product (a x T l : R) (hx : x^2-T*x+l=0) :
    (x-a)*(x-(T-a))= -(a^2-T*a+l) := by linear_combination hx

theorem root_from_norm (a v T l u : R)
    (hn : a^2+T*a*v+l*v^2=0) (hi : v*u=1) :
    (-a*u)^2-T*(-a*u)+l=0 := by
  linear_combination u^2*hn-(T*a*u+l*(v*u+1))*hi

theorem conjugate_root (x T l : R) (h : x^2-T*x+l=0) :
    (T-x)^2-T*(T-x)+l=0 := by linear_combination h

theorem velu_pair (x z A B : R) :
    2*((x^3+A*x+B)+(z^3+A*z+B))-(2*x+4*z)*(x-z)^2 =
    2*(3*z^2+A)*(x-z)+4*(z^3+A*z+B) := by ring

theorem log_derivative (x z A B : R) :
    (3*z^2+A)*(x-z)+2*(z^3+A*z+B) =
    (x-z)^3-(3*x^2+A)*(x-z)+2*(x^3+A*x+B) := by ring

theorem norm_product (a b c d T l : R) :
    (a*c-l*b*d)^2+T*(a*c-l*b*d)*(a*d+b*c+T*b*d)+
      l*(a*d+b*c+T*b*d)^2 =
    (a^2+T*a*b+l*b^2)*(c^2+T*c*d+l*d^2) := by ring

end Formal
section Image
variable {G : Type*} [AddCommGroup G] (f : G →+ G)
         (m T L : ℤ) (U S P : G)

theorem scalar_comm (x : G) : f (m • x)=m • f x := map_zsmul f m x

theorem translate_kernel (hs : m • S=0) (hp : m • P=f S) (hu : m • U=S) :
    m • (P-f U+T • S)=0 := by
  rw [smul_add,smul_sub,←map_zsmul,hu,hp,sub_self,smul_comm m T,hs,smul_zero,zero_add]

theorem trace_transfer (hs : m • S=0) (hu : m • U=S)
    (ht : f (f U)=(m*T) • f U - (m*m*L) • U) :
    f (f U)=T • f S := by
  rw [ht,mul_comm m T,mul_smul,←map_zsmul,hu,
    mul_comm (m*m) L,mul_smul,mul_smul,hu,hs,smul_zero,sub_zero]

theorem image_kernel (hs : m • S=0) (hp : m • P=f S) (hu : m • U=S)
    (ht : f (f U)=(m*T) • f U - (m*m*L) • U) :
    ∃ V, m • V=0 ∧ f V=f P := by
  refine ⟨P-f U+T • S,translate_kernel f m T U S P hs hp hu,?_⟩
  rw [map_add,map_sub,map_zsmul,trace_transfer f m T L U S hs hu ht,sub_add_cancel]

end Image
section Ideal

theorem component_index (m n g h : ℕ) (hpos : 0<n) (hc : m.Coprime n)
    (hN : m*n=g*h) :
    Nat.gcd m g * Nat.gcd m h = m := by
  have hg : Nat.gcd m g * Nat.gcd n g=g := by
    rw [Nat.gcd_comm m g,Nat.gcd_comm n g]
    exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr (hN.symm ▸ dvd_mul_right g h)
  have hh : Nat.gcd m h * Nat.gcd n h=h := by
    rw [Nat.gcd_comm m h,Nat.gcd_comm n h]
    exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr (hN.symm ▸ dvd_mul_left h g)
  have hn : n ∣ Nat.gcd n g * Nat.gcd n h :=
    Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (hN ▸ dvd_mul_left n m)
  apply Nat.dvd_antisymm
  · apply Nat.dvd_of_mul_dvd_mul_right hpos
    have H := Nat.mul_dvd_mul_left (Nat.gcd m g * Nat.gcd m h) hn
    rw [show Nat.gcd m g * Nat.gcd m h * (Nat.gcd n g * Nat.gcd n h)=
            (Nat.gcd m g * Nat.gcd n g)*(Nat.gcd m h * Nat.gcd n h) by ring,hg,hh,←hN] at H
    exact H
  · exact Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (hN ▸ dvd_mul_right m n)

theorem primitive_index (m n : ℕ) (h : m∣n) :
    Nat.gcd m 1 * Nat.gcd m n=m := by
  rw [Nat.gcd_one_right,one_mul,Nat.gcd_eq_left h]

theorem determinant_norm (a b c d : ℤ) :
    (a*d-b*c)^2+(a*c+b*d)^2=(a^2+b^2)*(c^2+d^2) := by ring

theorem reduced_area (u v t j : ℤ) (hu : 0≤u) (hv : u≤v)
    (hdet : j^2+t^2=u*v) (ht : 4*t^2≤u^2) :
    3*u*v≤4*j^2 ∧ 3*u^2≤4*j^2 := by
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hv hu]

theorem image_norm (a b T l : ℤ) :
    (-l*b)^2+(a+T*b)^2 ≤ (1+T^2+l^2)*(a^2+b^2) := by
  nlinarith [sq_nonneg (b-T*a),sq_nonneg (l*a)]

theorem independent (a b T l : ℤ) (hd : 0<4*l-T^2) (hne : a≠0 ∨ b≠0) :
    0<a*(a+T*b)-b*(-l*b) := by
  by_cases h : b=0
  · subst b
    have ha := hne.resolve_right (by simp)
    simp [ha]
  · have hh := mul_pos hd (sq_pos_of_ne_zero h)
    nlinarith [sq_nonneg (2*a+T*b)]

theorem gauss_stop (u v t : ℤ) (hv : u<2*v) (ht : 2*|t|≤u) :
    2*|t|<2*v ∧ v≤u+v-2*t ∧ v≤u+v+2*t := by
  have h1:=le_abs_self t
  have h2:=neg_le_abs t
  omega

end Ideal

#print axioms slope_equation
#print axioms secant_polynomial
#print axioms vieta
#print axioms discriminant
#print axioms norm_matrix
#print axioms split_product
#print axioms root_from_norm
#print axioms conjugate_root
#print axioms velu_pair
#print axioms log_derivative
#print axioms norm_product
#print axioms scalar_comm
#print axioms translate_kernel
#print axioms trace_transfer
#print axioms image_kernel
#print axioms component_index
#print axioms primitive_index
#print axioms determinant_norm
#print axioms reduced_area
#print axioms image_norm
#print axioms independent
#print axioms gauss_stop

end ECIdentity.CMArithmetic
