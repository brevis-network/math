import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Hom.Defs

/-! # Quadratic table and the two orbits used by the masked decoder -/

namespace BinaryLog

variable {I K : Type*} [Field I] [Field K]

/-- The two scaled Frobenius orbits. -/
def orbit (q d : ℕ) (e : I →+* K) (α : K) (u : I) (i : Fin d × Bool) : K :=
  (if i.2 then e u else 1) * α ^ (q ^ i.1.val)

/-- Base for a single common-power table entry. -/
def normBase (q : ℕ) (e : I →+* K) (α : K) (z : I) : K :=
  (1 + α * e z) * (1 + α * (e z) ^ q)

end BinaryLog
