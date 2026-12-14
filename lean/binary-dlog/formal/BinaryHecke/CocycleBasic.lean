import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Matrix notation for a first-order deformation

The representation and its derivative are separate data. A fixed determinant
means the coefficient of the first-order parameter in every determinant
vanishes. This is expressed below without requiring division by two.
-/

namespace BinaryHecke.Cocycle

abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable {R G : Type*} [CommRing R] [Group G]

/-- The adjoint action of a group element. -/
def act (ρ : G →* (M R)ˣ) (g : G) (A : M R) : M R :=
  (ρ g).val * A * ((ρ g)⁻¹).val

/-- The right logarithmic derivative of a matrix-valued function. -/
def coc (ρ : G →* (M R)ˣ) (D : G → M R) (g : G) : M R :=
  D g * ((ρ g)⁻¹).val

def upper (ρ : G →* (M R)ˣ) (D : G → M R) (g : G) : R := coc ρ D g 0 1

def dtrace (D : G → M R) (g : G) : R := (D g).trace

def ddet (A B : M R) : R :=
  B 0 0 * A 1 1 + A 0 0 * B 1 1 - B 0 1 * A 1 0 - A 0 1 * B 1 0

/-- Product rule and derivative of the prescribed determinant. -/
structure Deriv (ρ : G →* (M R)ˣ) (D : G → M R) : Prop where
  leibniz : ∀ g h, D (g*h) = D g * (ρ h).val + (ρ g).val * D h
  detzero : ∀ g, ddet (ρ g).val (D g) = 0

/-- Exchange of the two coordinate axes. -/
def swap (R : Type*) [CommRing R] : M R := !![0, 1; 1, 0]

/-- The diagonal element attached to a unit. -/
def diag (u : Rˣ) : M R := !![u.val, 0; 0, (u⁻¹).val]

end BinaryHecke.Cocycle
