import BinaryHermite.OddSquareBridge
import BinaryHermite.SquarePoints
import BinaryCircle.Other

/-!
# From the geometric modification counts to projected comparison

The input counts are independent of any matrix solution. The twist
average and choice of the two determinant representatives give the
upper-modification equations. The same catalog and even rows work
for all solutions.
-/

namespace BinaryCircle.Data

open BinaryHermite BinaryHermite.OddHecke BinaryHermite.Square

variable {n a q d : ℕ} {T Γ X I B E F H O W J : Type*}
  [AddCommGroup T] [AddCommGroup Γ] [Fintype T] [Fintype Γ] [DecidableEq Γ]
  [Fintype X] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype H] [AddAction T W] [AddAction T O]

/-- The elementary comparison follows from the exceptional and general
row counts, reverse incidence, and the two point group bounds. -/
theorem crosses_of_modifications (D : Data T Γ X I (ZMod (remaining n q)))
    (s : Square n a q d) (hL : 1 < remaining n q)
    {v : (ZMod (remaining n q))ˣ} (hv : D.Valid q v)
    (hT : Fintype.card T ≤ 2*q) (hG : Nat.card D.tr.ker ≤ 2*q)
    (P : Flags Γ B E H q s.lift.u)
    {ι : J ↪ O} (C : Catalog T F ι) (source : E → W)
    (M : Modifications q T X W O) (hs : M.Supported ι)
    (Hrows : BinaryHermite.OddHecke.Rows P
      (upperMatrix (remaining n q) C.tag source M.upper))
    {h : W → ZMod (remaining n q)} (hw : ∀ e, h (source e) = Square.reduce (remaining n q) (P.old e))
    (hc : M.Counts D h) :
    D.Crosses := by
  refine D.crosses_of_upper s hL (s.points_unit D.toGeometry hT hG) P C source
    M.upper Hrows hw ?_
  intro x p hp
  exact M.bridge hs hc hv hp s.q_pos s.add_unit_reduced (s.small_unit Fintype.card_pos hT)

end BinaryCircle.Data
