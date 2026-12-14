import BinaryCircle.PlaneExtract
import BinaryCircle.FourRows

/-!
# Repeated points and elementary symmetric functions

A normalized section `x² + t y + u x + f` with `t ≠ 0` has a monic
quartic norm under negation on the elliptic curve. We derive the three
nonconstant coefficients of this norm from the two chord lines. Repeated
abscissae give identities between the coefficients. These imply the
required jet equations without dividing by an abscissa.
-/

namespace BinaryCircle.Plane.Quartic

variable {K : Type*} [Field K] [CharP K 2]

def s₁ (p q r s : K) := p+q+r+s
def s₂ (p q r s : K) := p*q+r*s+(p+q)*(r+s)
def s₃ (p q r s : K) := p*q*(r+s)+r*s*(p+q)

theorem repeats {G : Type*} [DecidableEq G] (x : G → K) (P Q R S T : G) :
    (1 < (four P Q R S).count T →
      s₁ (x P) (x Q) (x R) (x S) * (x T)^2 = s₃ (x P) (x Q) (x R) (x S)) ∧
    (2 < (four P Q R S).count T →
      s₁ (x P) (x Q) (x R) (x S) * x T = s₂ (x P) (x Q) (x R) (x S)) ∧
    (3 < (four P Q R S).count T → s₁ (x P) (x Q) (x R) (x S) = 0) := by
  simp only [four, Multiset.count_cons, Multiset.count_singleton, s₁,s₂,s₃]
  grind

theorem repeats_three {G : Type*} [DecidableEq G] (x : G → K) (P Q R S T : G) (hn : T ≠ S) :
    (1 < (four P Q R S).count T → (x T)^2 = x P*x Q+x R*(x P+x Q)) ∧
    (2 < (four P Q R S).count T → x T = x P+x Q+x R) ∧
    (four P Q R S).count T ≤ 3 := by
  simp only [four, Multiset.count_cons, Multiset.count_singleton, if_neg hn]
  grind

theorem coefficients {a p q r s z m n b d : K}
    (hm : p+q+z=m^2+m+a) (hb : b=p*q+z*(p+q))
    (hn : r+s+z=n^2+n+a) (hd : d=r*s+z*(r+s))
    (he : m*z+b = n*z+d+z) :
    let t := m+n+1
    let u := p+q+t*m
    let f := p*q+t*b
    u = r+s+t*n ∧ f = r*s+t*d ∧
      s₁ p q r s = t+t^2 ∧ s₂ p q r s = u^2+t*u+t^2*a ∧ s₃ p q r s = t*f := by
  dsimp only [s₁,s₂,s₃]
  have h₁ : r+s = (p+q)+(m+n+1)+(m+n+1)^2 := by grind
  have h₂ : r*s = p*q+(m+n+1)^2*z := by grind
  grind

theorem first {t u f z w : K} (ht : t ≠ 0) (h : z^2+t*w+u*z+f=0)
    (h₁ : (t+t^2)*z^2=t*f) : t*(z^2+w)+u*z=0 := by
  apply mul_left_cancel₀ ht
  grind

theorem second {a t u z w : K} (ht : t ≠ 0) (h₁ : t*(z^2+w)+u*z=0)
    (h₂ : (t+t^2)*z=u^2+t*u+t^2*a) :
    z^2+t*(z^2+a*z)+u*(z^2+z+w)=0 := by
  apply mul_left_cancel₀ ht
  grind

theorem third {a t u z w : K} (ht : t ≠ 0) (h₁ : t*(z^2+w)+u*z=0)
    (h₂ : (t+t^2)*z=u^2+t*u+t^2*a) (h₃ : t+t^2=0) :
    t*(a*(z^2+z+w))+u*(z^2+z+w+a*z)=0 := by
  have he : t = 1 := by
    apply mul_left_cancel₀ ht
    grind
  subst t
  grind

end BinaryCircle.Plane.Quartic
