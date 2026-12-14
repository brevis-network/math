import BinaryCircle.IncidencePlan
import BinaryCircle.GeometricSection

/-!
# Matching the two jet charts with the projective labels

The first ruling evaluates the original label. The other ruling
evaluates the same label after adding the marked point. In particular
the linear equations at rational subline labels use exactly the
directions represented by the finite algorithm.
-/

namespace BinaryCircle

open BinaryHecke BinaryHecke.Model BinaryHermite

structure Plane.SameLabels {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [CommRing R] [Field X] [DecidableEq X] (B : Data T Γ (Option X) I R)
    (U : Bool → Plane.Covers Γ X) : Prop where
  left : ∀ j t, direction (((U j).left.jet t).value) = B.label j t
  right : ∀ j t, direction (((U j).right.jet t).value) = B.label j (t+B.A)

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}

namespace ChoicePlan.Tracks

variable {T : Type*} [AddCommGroup T] [DecidableEq T] [CharP J 2]
  {S : Nu.Extension L D n}
  {B : ChoicePlan D T (Point J A S.R.C₁) (Option J) (Fin (q+1))}
  (e : B.Tracks S)

omit [Algebra J L] [IsScalarTower k J L] in
theorem incidence_labels (P : Square n a q d)
    (hl : B.label = B.toPointChoices.coverLabel S.R.ne) :
    Plane.SameLabels (e.geometric P).data e.incidenceCharts := by
  constructor
  · intro j t
    change Plane.direction (((B.toPointChoices.charts S.R.ne j e.toAlignment.marked_distinct).left.jet
      (e.β.symm t)).value) = B.label j (e.β.symm t)
    rw [hl,PointChoices.charts,Plane.translated_left]
    rfl
  · intro j t
    change Plane.direction (((B.toPointChoices.charts S.R.ne j e.toAlignment.marked_distinct).right.jet
      (e.β.symm t)).value) = B.label j (e.β.symm (t+Nu.mark S.R.Z))
    rw [hl,PointChoices.charts,Plane.translated_right,map_add,← e.mark,
      e.β.symm_apply_apply,PointChoices.coverLabel,add_sub_right_comm]

end ChoicePlan.Tracks

namespace Nu.Extension

variable [CharP k 2] [CharP J 2] [CharP L 2] [Fintype J] [DecidableEq k]
  (S : Extension L D n) (P : Square n a q d) (base : k ≃ Fin q)
  (enc : J ≃ Fin (q^2)) (ι : J →+* K)
  (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)

theorem geometric_labels :
    Plane.SameLabels (S.geometricPlan P base enc ι hι hc).data
      (S.geometricCharts P base enc ι hι hc) := by
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  exact ChoicePlan.Tracks.incidence_labels (J:=J) (D:=D) (S:=S)
    (T:=Nu.T (π J A S.R.C₁))
    (B:=FinitePlan.rows base enc ι D hc S.R.ne hk hJ)
    (S.frame P base enc ι hι hc) P (FinitePlan.rows_spec base enc ι hc S.R.ne hk hJ D).1

end Nu.Extension
end BinaryCircle
