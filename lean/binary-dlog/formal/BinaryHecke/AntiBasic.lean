import BinaryHecke.Elliptic
import BinaryHecke.OrbitBasic
import Mathlib.Data.ZMod.Basic

/-! # Anti-rational samples for the relative logarithm table -/

namespace BinaryHecke.Anti

variable {q d L : ℕ} {E K I : Type*} [AddCommGroup E] [Field K] [Field I]

/-- Geometric input on the ordinary binary model. For each nonzero
base-field abscissa, one point above it is available in the ambient
group. A point fixed by Frobenius has both coordinates in the base field. -/
structure Curve (D : Elliptic.Data q d E K) (A C : K) : Prop where
  lift : ∀ z : K, z ≠ 0 → z ^ q = z → ∃ V : E, V ≠ 0 ∧ D.x V = z
  rational : ∀ V : E, V ≠ 0 → D.π V = V →
    ∃ y : K, y ^ q = y ∧ y^2 + D.x V * y = D.x V^3 + A * (D.x V)^2 + C^2

/-- Combine the two linear factors in a quadratic orbit, removing the
same constant denominator in both. -/
def large [NeZero L] (s : ℕ) (log : E → ZMod L) (V : I → E) (i : I) : ℕ :=
  (log (V i) + log (V (i^s)) - 2 * log (V 0)).val

end BinaryHecke.Anti
