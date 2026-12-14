import BinaryCircle.Jet
import BinaryCircle.PlaneDet

/-!
# Projective changes of local expansions

The sign in the twisted Frobenius reverses the local parameter.
With the translation parameter used by the horizontal jets this
is the substitution `u ↦ u + u² + u³` modulo `u⁴`.
-/

namespace BinaryCircle.Plane.Jet

variable {K : Type*} [Field K]

def flip (J : Jet K) : Jet K :=
  ⟨J.value,J.first,J.second + J.first,J.third + J.first⟩

def conj (q : ℕ) (J : Jet K) : Jet K :=
  ⟨bar q J.value,bar q J.first,bar q J.second,bar q J.third⟩

/-- Multiplication by a power series with nonzero constant coefficient,
retaining orders zero through three. -/
def UnitMul (J L : Jet K) : Prop :=
  ∃ a b c d : K, a ≠ 0 ∧ J.value = a • L.value ∧
    J.first = a • L.first + b • L.value ∧
    J.second = a • L.second + b • L.first + c • L.value ∧
    J.third = a • L.third + b • L.second + c • L.first + d • L.value

end BinaryCircle.Plane.Jet
