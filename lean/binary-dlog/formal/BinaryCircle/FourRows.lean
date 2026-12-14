import BinaryCircle.PlaneRows
import BinaryHecke.Model

/-!
# Coefficients of the degree-four linear system at the origin

Use the basis `[x²,y,x,1]` and the local parameter obtained by translating
`x/y` from the origin. At the origin all four basis functions are multiplied
by `x⁻²`. The resulting rows record coefficients through degree three.
-/

namespace BinaryCircle.Plane

open BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A C : k}

def quartic : Point K A C → ℕ → Row K
  | .zero, 0 => ![1,0,0,0]
  | .zero, 1 => ![0,1,0,0]
  | .zero, 2 => ![0,1,1,0]
  | .zero, 3 => ![0,1+algebraMap k K A,1,0]
  | .some z w _, 0 => ![z^2,w,z,1]
  | .some z w _, 1 => ![0,z^2+w,z,0]
  | .some z w _, 2 => ![z^2,z^2+algebraMap k K A*z,z^2+z+w,0]
  | .some z w _, 3 =>
      ![0,algebraMap k K A*(z^2+z+w),z^2+z+w+algebraMap k K A*z,0]
  | _, _ => 0

abbrev fourRow (P : Point K A C) := quartic P

end BinaryCircle.Plane
