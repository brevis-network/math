import BinaryHermite.Change
import BinaryHermite.Parameters
import BinaryHecke.CurveSelect

/-!
# The ordinary curve at the quadratic-size parameters

The existence hypothesis supplies an arbitrary Weierstrass curve with
a rational point of the requested order. The no-shear isomorphism
transports that point to the ordinary model. The Lang lift and all
coordinate data are then obtained over the indicated finite extension.
-/

namespace BinaryHermite

open BinaryHecke BinaryHecke.Model

variable {d q r Q h : ℕ} {k K : Type*}
  [Field k] [CharP k 2] [Fintype k] [DecidableEq k]
  [Field K] [CharP K 2] [Fintype K] [DecidableEq K] [Algebra k K]

namespace Curve

/-- Transport both the point order and the group cardinality. -/
theorem ordinary_point (W : WeierstrassCurve k) [W.IsElliptic]
    (he : 2 ∣ Nat.card W.toAffine.Point)
    (P : W.toAffine.Point) (hP : addOrderOf P = d) :
    ∃ A c : k, c ≠ 0 ∧ Kloosterman.count A c = Nat.card W.toAffine.Point ∧
      ∃ Z : Point k A c, addOrderOf Z = d := by
  obtain ⟨V,hs,A,c,hc,hform⟩ := normalForm W he
  let e := Change.equiv W V hs
  have hpoint : ∃ Z : (V • W).toAffine.Point, addOrderOf Z = d :=
    ⟨e.symm P,(e.symm.addOrderOf_eq P).trans hP⟩
  have hcard : Nat.card (V • W).toAffine.Point = Nat.card W.toAffine.Point :=
    Nat.card_congr e.toEquiv
  rw [hform] at hpoint hcard
  exact ⟨A,c,hc,(card A hc).symm.trans hcard,hpoint⟩

/-- Data over any compatible ambient field, starting with a single
point on an arbitrary Weierstrass equation. -/
theorem of_point (W : WeierstrassCurve k) [W.IsElliptic]
    (he : 2 ∣ Nat.card W.toAffine.Point)
    (P : W.toAffine.Point) (hP : addOrderOf P = d) (hk : Fintype.card k = q)
    (hK : Fintype.card K = q^d) (hd : 2 < d) :
    ∃ A c : k, ∃ hc : c ≠ 0, Kloosterman.count A c = Nat.card W.toAffine.Point ∧
      ∃ D : Elliptic.Data q d (Point K A c) K,
        Nonempty (Anti.Ordinary D (algebraMap k K A) (algebraMap k K c)) ∧
        (algebraMap k K A)^q = algebraMap k K A ∧
        (algebraMap k K c)^q = algebraMap k K c ∧
        Finish.Represents D (algebraMap k K A) (algebraMap k K c) (Model.mk A hc) ∧
        D.π = π K A c ∧ D.x = x := by
  obtain ⟨A,c,hc,hcard,Z,hZ⟩ := ordinary_point W he P hP
  obtain ⟨D,_,hπ,hx,hmodel⟩ := data_of_point hc hk hK hd Z hZ
  refine ⟨A,c,hc,hcard,D,hmodel,?_,?_,represents hc hx,hπ,hx⟩
  · rw [← map_pow,← hk,FiniteField.pow_card]
  · rw [← map_pow,← hk,FiniteField.pow_card]

end Curve

/-- The cyclic trace hypothesis is used only to obtain the original
rational point. No avoidance of a subfield is required. -/
theorem Size.choose_model (sz : Size d r Q h) (he : Even d)
    (R : Model.RealizesCyclicTraces k) (hk : Fintype.card k = r*Q)
    (hK : Fintype.card K = (r*Q)^d) :
    ∃ A c : k, ∃ hc : c ≠ 0,
      Kloosterman.count A c = Parameters.curveOrder d (r*Q) ∧
      ∃ D : Elliptic.Data (r*Q) d (Point K A c) K,
        Nonempty (Anti.Ordinary D (algebraMap k K A) (algebraMap k K c)) ∧
        (algebraMap k K A)^(r*Q) = algebraMap k K A ∧
        (algebraMap k K c)^(r*Q) = algebraMap k K c ∧
        Finish.Represents D (algebraMap k K A) (algebraMap k K c) (Model.mk A hc) ∧
        D.π = π K A c ∧ D.x = x := by
  obtain ⟨W,hW,hcard,P,hP⟩ := sz.choose_ordered_curve he R hk
  have he' : 2 ∣ Nat.card W.toAffine.Point := hcard.symm ▸ (sz.curve_order he).2.1
  obtain ⟨A,c,hc,ho,hD⟩ := Curve.of_point W he' P hP hk hK sz.hd
  exact ⟨A,c,hc,ho.trans hcard,hD⟩

end BinaryHermite
