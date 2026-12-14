import BinaryCircle.ChoiceLabels
import BinaryCircle.FiniteQuotient
import BinaryCircle.NuChoices
import BinaryCircle.Pairs
import BinaryCircle.PlaneExtract
import BinaryCircle.Prepared
import BinaryCircle.Translated

/-!
# Assembling the circle matrix from the finite field labels

The two projective pencils are computed using the halves of the two
axis points. Three linear conditions on the first three entries give
the coefficients of the plane, counting a repeated entry by its next
local coefficient. The multiplicity at a point of the projective line
is evaluated from those coefficients. A failed geometric test has a
fixed default, so no existence oracle is involved.
-/

namespace BinaryCircle

open BinaryHecke BinaryHecke.Model BinaryHermite

namespace PointChoices

variable {T Γ : Type*} [AddCommGroup T] [AddCommGroup Γ]
  [DecidableEq T] [DecidableEq Γ]

/-- Read the chosen ordering of a rational degree-two divisor. -/
def divisor (B : PointChoices T Γ) (q : ℕ) (t : T) (i : Fin (q+1)) : Γ × Γ :=
  (B.geometry.pairList B.scalar B.quadratic t).getD i.val (0,0)

variable {k J : Type*} [Field k] [Field J] [Algebra k J]
  [Fintype k] [DecidableEq J] [CharP J 2] {A C : k}
  (B : PointChoices T (Point J A C))

/-- The projective pair of translated horizontal coordinates. -/
def charts (hc : C ≠ 0) (j : Bool) (hr : B.marked ≠ -B.marked) :
    Plane.Covers (Point J A C) J :=
  Plane.translated ((map_ne_zero_iff _ (algebraMap k J).injective).mpr hc)
    (Plane.coverMatrix (B.half j) hc) (B.half j) (B.center j) B.marked hr

/-- Plane multiplicities read from a projective cofactor vector. -/
def multiplicities (hc : C ≠ 0) (q : ℕ) (j : Bool) (a : T) (i l : Fin (q+1)) :
    Option J → ℕ :=
  if hr : B.marked ≠ -B.marked then
    let left := B.divisor q (B.representative j-a) i
    let right := B.divisor q (B.representative j+a) l
    ((B.charts hc j hr).through left.1 left.2 right.1).mult q
  else fun _ => 0

theorem multiplicities_eq (hc : C ≠ 0) (q : ℕ) (j : Bool) (a : T) (i l : Fin (q+1))
    (hr : B.marked ≠ -B.marked) :
    B.multiplicities hc q j a i l =
      let left := B.divisor q (B.representative j-a) i
      let right := B.divisor q (B.representative j+a) l
      ((B.charts hc j hr).through left.1 left.2 right.1).mult q := by
  rw [multiplicities,dif_pos hr]

end PointChoices

end BinaryCircle
