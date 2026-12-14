import BinaryPT.PlaneMinors
import BinaryPT.Point
import BinaryCircle.Double

/-!
# The projective change of coordinates for the two pencils

The same matrix acts on each coefficient of both horizontal jets.
Its construction uses the image of the curve coefficient and the binary
representation of the base field cardinality.
-/

namespace BinaryPT.Plane

open BinaryCircle.Plane BinaryHecke.Model

variable {I : Type} {X : I → Tree}
  {k J : I → Type} [∀ i, Field (k i)] [∀ i, Field (J i)]
  [∀ i, Algebra (k i) (J i)] [∀ i, Pack (J i)]
  {A C : ∀ i, k i} {p H : ∀ i, Point (J i) (A i) (C i)}

/-- The untransformed horizontal jet, including the coordinates at infinity. -/
theorem horizontal (hJ : PField X J) (hp : P X p) :
    JetData X (fun i => Jet.horizontal (p i)) := by
  have hx := hJ.pointX hp
  have hy := hJ.pointY hp
  have hm := hJ.add (hJ.add (hJ.pow hx (P.const X 2)) hx) hy
  have h := hp.pointCode.isSome
  constructor
  · exact (h.bite (hx.pair hJ.one) (hJ.one.pair hJ.zero)).congr
      fun i => by cases p i <;> rfl
  · exact (hx.pair hJ.zero).congr fun i => by cases p i <;> rfl
  · exact (h.bite (hm.pair hJ.zero) (hJ.zero.pair hJ.one)).congr
      fun i => by cases p i <;> rfl

variable [∀ i, DecidableEq (J i)] {v : ∀ i, J i × J i}

theorem project (hJ : PField X J) (hv : P X v) :
    P X (fun i => direction (v i)) :=
  P.ite (hJ.isZero hv.snd) (P.none X J) (hJ.div hv.fst hv.snd).some

variable [∀ i, Fintype (k i)]

/-- Use the identity matrix when the half-point is rational. Otherwise
the nonconstant parameter determines the descent matrix. -/
theorem transform (hc : ∀ i, C i ≠ 0) (hJ : PField X J)
    (hC : P X (fun i => algebraMap (k i) (J i) (C i)))
    (hk : P X (fun i => Fintype.card (k i))) (hH : P X H) (hv : P X v) :
    P X (fun i => (coverMatrix (H i) (hc i)).apply (v i)) := by
  have hx := hJ.pointX hH
  have hz : P X (fun i => parameter (H i)) :=
    P.ite (hJ.eq (hJ.pow hx hk) hx) (hJ.pointY hH) hx
  have hq := hJ.pow hz hk
  have hr : P X (fun i => algebraMap (k i) (J i) (C i ^ (Fintype.card (k i) / 2))) :=
    (hJ.pow hC (hk.ndiv (P.const X 2))).congr fun i => (map_pow _ _ _).symm
  have hu := hJ.add (hJ.mul hz hv.fst) (hJ.mul (hJ.mul hr hq) hv.snd)
  have hw := hJ.add (hJ.mul hJ.one hv.fst) (hJ.mul hr hv.snd)
  apply (P.ite (hJ.eq hq hz) hv (hu.pair hw)).congr
  intro i
  unfold coverMatrix
  split
  · exact (Mobius.id_apply _).symm
  · rfl

theorem move_horizontal (hc : ∀ i, C i ≠ 0) (hJ : PField X J)
    (hC : P X (fun i => algebraMap (k i) (J i) (C i)))
    (hk : P X (fun i => Fintype.card (k i))) (hH : P X H) (hp : P X p) :
    JetData X (fun i => (Jet.horizontal (p i)).move (coverMatrix (H i) (hc i))) := by
  have h := horizontal hJ hp
  exact ⟨transform hc hJ hC hk hH h.value, transform hc hJ hC hk hH h.first,
    transform hc hJ hC hk hH h.second⟩

end BinaryPT.Plane
