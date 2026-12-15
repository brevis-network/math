import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebra used for the nonzero linear term and the two reciprocal charts.
No assertion about the height, inertia, or specialization estimates. -/
namespace ECIdentity.ProjectiveRoots

variable {F : Type*} [Field F]

theorem affine (z δ A t : F) (k : ℕ) (d : δ*(1+A) = 1)
    (h : z^(k+1) = A*z+(1+A)*t) :
    δ*z*(z^k+1)=z+t := by
  rw [pow_succ] at h
  linear_combination δ*h + (z+t)*d

theorem on_legendre (z y A t : F) (p r m : ℕ) [Fact p.Prime] [CharP F p]
    (d : y^2*(1+A)=1) (h : z^(p^r+1)=A*z+(1+A)*t)
    (e : m*2=p^r+1) :
    (y*z*(z+1)^m)^2 = z*(z+1)*(z+t) := by
  rw [mul_pow, mul_pow, ← pow_mul, e, pow_succ (z+1), add_pow_char_pow, one_pow,
    ← affine z (y^2) A t (p^r) d h]
  ring

theorem simple (z A t : F) (k : ℕ)
    (d : 1+A ≠ 0) (ht : t ≠ 0)
    (h : z^(k+1)=A*z+(1+A)*t) : z^k-A ≠ 0 := by
  intro h0
  rw [pow_succ, sub_eq_zero.mp h0] at h
  exact mul_ne_zero d ht (by linear_combination -h)

theorem all_roots (z C H A t : F) (k : ℕ)
    (a : C^k*(1+H)=A)
    (b : (1+A)*t=C*(C^k-A))
    (c : z^k*z=C^k*((1+H)*z-H*C)) :
    z^(k+1)=A*z+(1+A)*t := by
  rw [pow_succ]
  linear_combination c + (z-C)*a - b

theorem parameter (y G R : F) (k : ℕ) (hg : G ≠ 0) (hy : 1-y ≠ 0)
    (hr : R=(1-G^k)/G^(k+1)) :
    let a := y/(1-y)
    let C := a/G
    C*(C^k-a^k) = (1+a)^k*(R*y^(k+1)/(1-y)) := by
  dsimp
  rw [show 1+y/(1-y)=1/(1-y) by field_simp; ring, hr,
    div_pow, div_pow, div_pow, pow_succ, pow_succ]
  field_simp
  ring

theorem reciprocal (A B x y z : F) (d : ℕ)
    (hx : x ≠ 0) (hu : 1-x ≠ 0) (hv : 1-y ≠ 0)
    (hz : z=x*y)
    (hq : x^2-(1+z-A*B*z^d)*x+z=0) :
    (A*x^d/(1-x))*(B*y^d/(1-y))=1 := by
  subst z
  rw [mul_pow] at hq
  have g : (1-x)*(1-y)=A*B*x^d*y^d := by
    apply mul_left_cancel₀ hx
    linear_combination -hq
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hu hv), g]
  ring

theorem swap (x y z b : F) (hz : z=x*y) (hb : b=x+y) :
    x^2-b*x+z=0 ∧ y^2-b*y+z=0 := by
  rw [hz, hb]
  constructor <;> ring

#print axioms affine
#print axioms on_legendre
#print axioms simple
#print axioms all_roots
#print axioms parameter
#print axioms reciprocal
#print axioms swap

end ECIdentity.ProjectiveRoots
