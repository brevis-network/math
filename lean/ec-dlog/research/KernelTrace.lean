import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local and coefficient identities for cyclic quotient evaluation.
The geometric trace and the bounds for computing it are separate arguments. -/
namespace ECIdentity.KernelTrace
open Polynomial Finset

section Characters
variable {K : Type*} [Field K]

noncomputable def tracePolynomial (m : ℕ) (v : ℕ → K) : K[X] :=
  ∑ j ∈ range m, C (v j) * X^j

theorem trace_coeff (m : ℕ) (v : ℕ → K) (j : ℕ) (hj : j < m) :
    (tracePolynomial m v).coeff j = v j := by
  simp [tracePolynomial,finset_sum_coeff,coeff_C_mul,coeff_X_pow,hj]

theorem degree_bound (m : ℕ) (v : ℕ → K) (hm : 0 < m) :
    (tracePolynomial m v).natDegree < m := by
  suffices (tracePolynomial m v).natDegree ≤ m - 1 by omega
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' := mem_range.mp hi
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

theorem coefficient_separation (m : ℕ) (hm : 0 < m) (v : ℕ → K)
    (h : (X^m-C 1 : K[X]) ∣ tracePolynomial m v) :
    ∀ j < m, v j = 0 := by
  have ht : tracePolynomial m v = 0 := by
    by_contra hn
    have hl := natDegree_le_of_dvd h hn
    rw [natDegree_X_pow_sub_C] at hl
    exact (degree_bound m v hm).not_ge hl
  intro j hj
  rw [← trace_coeff m v j hj, ht, coeff_zero]

theorem constant_separation (m : ℕ) (hm : 0 < m) (v : ℕ → K)
    (h : (X^m-C 1 : K[X]) ∣ tracePolynomial m v) :
    v 0 = 0 :=
  coefficient_separation m hm v h 0 hm

theorem nonzero_coordinate {ι : Type*} (s : ι → K) (hs : s ≠ 0) :
    ∃ j, s j ≠ 0 := by
  by_contra! h
  exact hs (funext h)

theorem recover_value (c z f : K) (hc : c ≠ 0) (he : f = c*z) :
    f/c=z := by rw [he,mul_div_cancel_left₀ _ hc]

end Characters

section Formulae
variable {R : Type*} [CommRing R]

theorem gamma_exponent (d : ℤ) :
    -(2*d+1)*(2*d+3) + 2*(2*d+1)*(d+1) = -(2*d+1) := by ring

theorem quartic (x a b c : R) :
    (3*x^2+a)^2-8*x*(x^3+a*x+b)-4*c*(x^3+a*x+b) =
      x^4-2*a*x^2-8*b*x+a^2-4*c*(x^3+a*x+b) := by ring

theorem nonbranch (x a b c : R) (hc : x^3+a*x+b = 0)
    (hp : (3*x^2+a)^2 ≠ 0) :
    (3*x^2+a)^2-8*x*(x^3+a*x+b)-4*c*(x^3+a*x+b) ≠ 0 := by
  simpa [hc] using hp

theorem reverse_term (z x : R) (i : ℕ) :
    z*(z^2*x)^i=z^(2*i+1)*x^i := by rw [mul_pow, pow_succ z (2*i), pow_mul z 2 i]; ring

theorem pair_contribution (x t a b : R) :
    2*(3*t^2+a)*(x-t)+4*(t^3+a*t+b) =
      2*(x-t)^3-2*(3*x^2+a)*(x-t)+4*(x^3+a*x+b) := by ring

theorem recover_model (X c a b : R) :
    (X-c)^3+a*(X-c)+b-X^3 = -3*c*X^2+(3*c^2+a)*X+(b-c^3-a*c) := by ring

theorem tangent_velu (x e A B : R) (he : e^3 + A*e + B = 0) :
    (x*(x-e)+(3*e^2+A))^3 +
    (A-5*(3*e^2+A))*(x*(x-e)+(3*e^2+A))*(x-e)^2 +
    (B-7*(5*e^3+3*A*e+2*B))*(x-e)^3 =
    (x^2+e*x+e^2+A)*((x-e)^2-(3*e^2+A))^2 := by
  rw [show B = -e^3-A*e by linear_combination he]
  ring

theorem binary_substitution (u d e t : R) :
    (u*(u-e*d)+t*d^2)-u^2=d*(t*d-e*u) := by ring

theorem pole_numerator (u d e t : R) (hd : d=0) :
    u*(u-e*d)+t*d^2=u^2 := by simp [hd,pow_two]

theorem primary_induction (c : R) (h p : ℕ) (hh : 0<h) (hp : 0<p) :
    (c^(h-1))^p*c^(p-1)=c^(p*h-1) := by
  rw [←pow_mul, ←pow_add]
  congr 1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  simp only [Nat.succ_sub_one,Nat.mul_succ,Nat.succ_mul]
  rw [Nat.mul_comm k j]
  omega

theorem transformed_model (x y A B d : R) (h : y^2=x^3+A*x+B) :
    (d^3*y)^2 = (d^2*x)^3 + d^4*A*(d^2*x)+d^6*B := by
  linear_combination d^6*h

theorem shifted_miller (a b c d t : R) (ht : t^2=0) :
    (1+a*t)*(1+b*t)*(1-c*t)*(1+d*t)=1+(a+b-c+d)*t := by
  linear_combination (a*b-(a+b)*c+(a+b-c)*d+
    (-a*b*c+(a*b-(a+b)*c)*d)*t-a*b*c*d*t^2)*ht

theorem multiplicative_correction (a b : R) (p : ℕ) :
    (a^p*b^p)^2 = a^(2*p)*b^(2*p) := by
  rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm p 2]

end Formulae
#print axioms trace_coeff
#print axioms degree_bound
#print axioms coefficient_separation
#print axioms constant_separation
#print axioms nonzero_coordinate
#print axioms recover_value
#print axioms gamma_exponent
#print axioms quartic
#print axioms nonbranch
#print axioms reverse_term
#print axioms pair_contribution
#print axioms recover_model
#print axioms tangent_velu
#print axioms binary_substitution
#print axioms pole_numerator
#print axioms primary_induction
#print axioms transformed_model
#print axioms shifted_miller
#print axioms multiplicative_correction
end ECIdentity.KernelTrace
