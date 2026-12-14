import BinarySecant.TangentBasic
import BinarySecant.Polar
import BinarySecant.Pencil

/-!
# Rational matrices for the translated pencils

The scalar used to normalize the matrix of each quadric point may
depend on the shift and on the point. Accordingly the determinant
identity is written as a cross product, and the polar comparison
uses only its zero set. No matrix entry uses coefficients modulo L.
-/

noncomputable section
namespace BinarySecant

open BinaryCircle BinaryCircle.Plane

variable {T Γ J I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [Field J] [CommRing R]
  {D : Data T Γ (Option J) I R}

def contact (D : Data T Γ (Option J) I R) (r : Active T) (t : Trace D) : Option J :=
  D.label true (t.val - D.ι r.val)

/-- A finite-field description of all the incidence facts needed
from the two pencil coordinates of the quartic. -/
structure Quadric (P : Pencil D) (U : Covers Γ J) (q : ℕ) (k : Type*) [Field k]
    [DecidableEq Γ] [DecidableEq J] where
  e : I ≃ Option k
  F : Active T → Option J → Raw k
  incidence : ∀ r x (a : I × I), (F r x).eval (e a.1) (e a.2) = 0 ↔
    (Tangent.form P U r a).eval x (frob q x) = 0
  invertible : ∀ r x, x ∉ Set.range (D.z true) → singular (F r x) ≠ 0
  injective : ∀ r, Function.Injective (contact D r)
  polarization : ∀ r s, r ≠ s → r ≠ -s → ∀ x y,
    polar (F r x) (F s y) = 0 ↔ polar (F s x) (F r y) = 0
  determinant : ∀ r s, r ≠ s → r ≠ -s → ∀ x y,
    singular (F r x) * singular (F s y) * (polar (F s x) (F r y))^2 =
      singular (F s x) * singular (F r y) * (polar (F r x) (F s y))^2
  coincidence : ∀ r s, r ≠ s → r ≠ -s → ∀ x y,
    x ∉ Set.range (D.z true) → y ∉ Set.range (D.z true) →
    (similar (F r x) (F s y) ↔ ∃! t, x = contact D s t ∧ y = contact D r t)

end BinarySecant
