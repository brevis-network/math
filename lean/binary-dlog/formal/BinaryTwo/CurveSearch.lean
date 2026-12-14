import BinaryTwo.Parameters
import BinaryTwo.Prepare

/-!
# Deterministic curve preparation for the two-polynomial parameters

With a labelled base field and trace coordinates of the ambient field
the finite searches return the curve, Lang point, and coordinate laws.
The cyclic trace hypothesis occurs only in the nonfailure proof.
-/

namespace BinaryTwo

open BinaryHecke BinaryHecke.BinaryRoots

variable {k K : Type*} [Field k] [Field K] [CharP k 2] [CharP K 2]
  [Fintype k] [Fintype K] [DecidableEq k] [DecidableEq K] [Algebra k K]
  {s d : ℕ}

/-- Base-field enumeration followed by trace splitting in K. -/
def prepareCurve (enc : k ≃ Fin (s*s))
    (basis : Coordinates K ((s*s).log2*d)) (hd : 2 < d) :
    Option (CurveSearch.Prepared k K (s*s) d (Parameters.curveOrder d (s*s))) :=
  Prepare.run enc basis hd _

omit [DecidableEq K] in
theorem Size.coordinates (sz : Size d s) (hK : Fintype.card K = (s*s)^d) :
    Nonempty (Coordinates K ((s*s).log2*d)) := by
  apply BinaryRoots.exists_coordinates
  rw [pow_mul,← sz.q_power,hK]

theorem Size.prepare_success (sz : Size d s) (hd : 2 < d) (he : Even d)
    (R : Model.RealizesCyclicTraces k) (enc : k ≃ Fin (s*s))
    (basis : Coordinates K ((s*s).log2*d)) (hK : Fintype.card K = (s*s)^d) :
    ∃ B, prepareCurve enc basis hd = some B := by
  have hk := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  obtain ⟨W,hW,hcard,P,hP⟩ := sz.choose_ordered_curve he R hk
  have he' : 2 ∣ Nat.card W.toAffine.Point := hcard.symm ▸ (sz.curve_order he).2.1
  obtain ⟨A,c,hc,ho,hpoint⟩ := BinaryHermite.Curve.ordinary_point W he' P hP
  apply Prepare.success enc basis hd hK
  · rw [pow_mul,← sz.q_power,hK]
  exact ⟨A,c,hc,ho.trans hcard,hpoint⟩

/-- Variant taking an ordinary binary spanning list. The dual
coordinates are computed by a single linear solve. -/
def prepareFromBasis (sz : Size d s) (enc : k ≃ Fin (s*s))
    (b : Fin ((s*s).log2*d) → K) (hb : Spans b) (hd : 2 < d)
    (hK : Fintype.card K = (s*s)^d) :
    Option (CurveSearch.Prepared k K (s*s) d (Parameters.curveOrder d (s*s))) :=
  prepareCurve enc (fromSpanning (by rw [pow_mul,← sz.q_power,hK]) b hb) hd

theorem Size.prepare_from_basis_success (sz : Size d s) (hd : 2 < d) (he : Even d)
    (R : Model.RealizesCyclicTraces k) (enc : k ≃ Fin (s*s))
    (b : Fin ((s*s).log2*d) → K) (hb : Spans b) (hK : Fintype.card K = (s*s)^d) :
    ∃ B, prepareFromBasis sz enc b hb hd hK = some B :=
  sz.prepare_success hd he R enc _ hK

end BinaryTwo
