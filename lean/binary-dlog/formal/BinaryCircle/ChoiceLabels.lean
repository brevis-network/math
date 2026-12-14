import BinaryCircle.ChoicePlan

/-!
# Finite projective labels from the chosen halves

The projectivity and the translation are evaluated over the supplied
quadratic field. The fiber involution follows by canceling the common
translation in the horizontal-coordinate formula.
-/

namespace BinaryCircle.PointChoices

open BinaryHecke.Model

variable {T k J : Type*} [AddCommGroup T] [DecidableEq T] [Field k] [Field J]
    [Fintype k] [Algebra k J] [DecidableEq J] {A C : k}
    (B : PointChoices T (Point J A C))

def coverLabel (hc : C ≠ 0) (j : Bool) (z : Point J A C) : Option J :=
  Plane.cover (Plane.coverMatrix (B.half j) hc) (B.half j) (z-B.center j)

theorem coverLabel_iff (hc : C ≠ 0) {j : Bool} (hh : 2 • B.half j = B.axis j)
    (z w : Point J A C) :
    B.coverLabel hc j z = B.coverLabel hc j w ↔
      w = z ∨ w = B.geometry.ι (B.representative j) + B.marked - z := by
  rw [coverLabel, coverLabel, Plane.cover_fiber _ _ _ _ hh, sub_left_inj]
  have he : B.axis j - (z - B.center j) =
      B.geometry.ι (B.representative j) + B.marked - z - B.center j := by
    rw [axis, two_nsmul]
    abel
  rw [he, sub_left_inj]

end BinaryCircle.PointChoices
