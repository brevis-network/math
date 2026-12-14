import BinarySecant.TensorConfig
import BinarySecant.GeoDirection
import BinaryCircle.GeometricSection
import BinarySecant.DirectionPlan

/-!
# The tensor comparison for the chosen isogeny and computed cover

The outer pencil coordinates come directly from the machine's selected
half-point and axis.  The middle pencil is the conjugation-compatible
coordinate with half the pencil sum. Here the quadratic labels are the
actual subgroup fixed by the square of the geometric Frobenius.
-/

noncomputable section

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryHermite BinarySecant Plane

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
    [CharP k 2] [CharP J 2] [CharP L 2]
    [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
    [IsScalarTower k K L] [IsScalarTower k J L]
    [Fintype k] [Fintype J] [DecidableEq k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}
    (S : Extension L D n) (P : Square n a q d)
    (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
    (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)
    [IsAlgClosed L]

theorem secantArithmetic (pencil : Pencil (S.geometricPlan P base enc ι hι hc).data)
    (W : Direction (S.geometricPlan P base enc ι hι hc).data k (Point L A S.R.C₁) L
      S.Quadratic.subtype (-S.R.Z.π')) :
    (W.chart (S.rowCover P base enc ι hι hc)).Arithmetic
      (S.geometricPlan P base enc ι hι hc).data q S.Quadratic.subtype
      (-S.R.Z.π') (algebraMap J L) := by
  apply W.arithmetic _ pencil ((Fintype.card_congr base).trans (Fintype.card_fin _))
    (fun _ _ h => Subtype.ext h) (fun _ => rfl) _ (S.rowCover_label P base enc ι hι hc)
  · let H := S.rowHalf P base enc ι hι hc true
    exact Plane.cover_surjective S.R.ne (Plane.coverMatrix H S.R.ne) H
  · intro t ht
    refine ⟨⟨t, (Nu.mem_Gamma _ _).mpr ?_⟩,rfl⟩
    simpa only [AddMonoidHom.neg_apply,map_neg,neg_neg] using ht


/-- Both the arithmetic and all simultaneous tensor coordinates are
provided by a single middle pencil. The only pencil input concerns
the finite enumeration of unordered pairs and the chosen odd coset. -/
theorem secantConfiguration
    (pencil : Pencil (S.geometricPlan P base enc ι hι hc).data) :
    ∃ W : S.SecantDirection P base enc ι hι hc,
      let Γ := W.chart (S.rowCover P base enc ι hι hc)
      Γ.Arithmetic (S.geometricPlan P base enc ι hι hc).data q S.Quadratic.subtype
        (-S.R.Z.π') (algebraMap J L) ∧ Tensor.Config Γ := by
  obtain ⟨V,W,N,hV,_,hu,hv,hh⟩ := S.secantDirection P base enc ι hι hc pencil
  refine ⟨W,S.secantArithmetic P base enc ι hι hc pencil W,?_⟩
  have he : (2 • V : Point L A S.R.C₁) ≠ -(2 • V) := by
    rw [hV]
    exact fun h => Nu.mark_distinct _ (Subtype.ext h)
  exact Tensor.config _ (S.secantHalf P base enc ι hι hc V) V
    (S.secantMatrix P base enc ι hι hc) _ N hu hv hh he S.R.ne

end BinaryCircle.Nu.Extension

