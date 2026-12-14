import BinaryCircle.ChoiceExtension
import BinaryCircle.FinitePlan
import BinaryCircle.PlaneBaseChange

/-!
# The translated projective charts over the geometric field

The four coefficients of each translated horizontal coordinate are
explicit expressions in the point coordinates and curve parameters.
This allows the geometric charts to certify the signed minors and
multiplicities computed over the quadratic field.
-/

namespace BinaryCircle

open BinaryHecke BinaryHecke.Model

variable {k J L : Type*} [Field k] [Field J] [Field L]
    [Algebra k J] [Algebra k L] [Algebra J L] [IsScalarTower k J L]
    [DecidableEq J] [DecidableEq L] {A C : k}

namespace Plane

theorem Jet.horizontal_extend (P : Point J A C) :
    horizontal (Model.extend J L A C P) = (horizontal P).map (algebraMap J L) := by
  cases P with
  | zero =>
    change horizontal (0 : Point L A C) = _
    simp [horizontal, Jet.map, Prod.map]
    rfl
  | some z w h =>
    unfold Model.extend WeierstrassCurve.Affine.Point.baseChange
    rw [WeierstrassCurve.Affine.Point.map_some]
    simp [horizontal, Jet.map, ← IsScalarTower.algebraMap_apply k J L]

variable [Fintype k]

theorem Jet.move_extend (H : Point J A C) (hc : C ≠ 0) (u : Jet J) :
    (u.map (algebraMap J L)).move (coverMatrix (Model.extend J L A C H) hc) =
      (u.move (coverMatrix H hc)).map (algebraMap J L) := by
  simp only [Jet.map, Jet.move, Prod.map, coverMatrix_apply_extend]

omit [Fintype k] in
theorem distinct_extend {R : Point J A C} (hr : R ≠ -R) :
    Model.extend J L A C R ≠ -Model.extend J L A C R := by
  rw [← map_neg]
  exact fun h => hr (Model.extend_injective h)

variable [CharP J 2] [CharP L 2]

theorem translated_baseChange (hc : C ≠ 0) (H ω R : Point J A C) (hr : R ≠ -R) :
    let f := Model.extend J L A C
    let D := translated ((map_ne_zero_iff _ (algebraMap k J).injective).mpr hc)
      (coverMatrix H hc) H ω R hr
    let E := translated ((map_ne_zero_iff _ (algebraMap k L).injective).mpr hc)
      (coverMatrix (f H) hc) (f H) (f ω) (f R) (distinct_extend hr)
    D.BaseChange E (algebraMap J L) f := by
  dsimp only
  refine ⟨Model.extend_injective, fun P => ?_, fun P => ?_⟩ <;>
    simp only [translated, centered, ← map_add, ← map_sub, Jet.horizontal_extend, Jet.move_extend]

end Plane

namespace PointChoices

variable {T : Type*} [AddCommGroup T] [DecidableEq T]
    [Fintype k] [CharP J 2] [CharP L 2]
    (B : PointChoices T (Point J A C)) (hc : C ≠ 0) (j : Bool) (hr : B.marked ≠ -B.marked)

/-- The two geometric pencils with the centers and halves read from the finite lists. -/
noncomputable def extendedCharts : Plane.Covers (Point L A C) L :=
  let f := Model.extend J L A C
  Plane.translated ((map_ne_zero_iff _ (algebraMap k L).injective).mpr hc)
    (Plane.coverMatrix (f (B.half j)) hc) (f (B.half j)) (f (B.center j))
    (f B.marked) (Plane.distinct_extend hr)

theorem charts_baseChange :
    (B.charts hc j hr).BaseChange (B.extendedCharts (L := L) hc j hr)
      (algebraMap J L) (Model.extend J L A C) :=
  Plane.translated_baseChange hc (B.half j) (B.center j) B.marked hr

include hr in
theorem multiplicities_extend (q : ℕ) (a : T) (i l : Fin (q+1)) (x : Option J) :
    let f := Model.extend J L A C
    let E := B.extendedCharts (L := L) hc j hr
    let p := B.divisor q (B.representative j-a) i
    let r := B.divisor q (B.representative j+a) l
    B.multiplicities hc q j a i l x =
      (E.through (f p.1) (f p.2) (f r.1)).mult q (Option.map (algebraMap J L) x) := by
  intro f E p r
  rw [B.multiplicities_eq hc q j a i l hr]
  exact (B.charts_baseChange (L := L) hc j hr).through_mult p.1 p.2 r.1 q x

end PointChoices
end BinaryCircle
