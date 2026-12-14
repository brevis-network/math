import BinaryPT.PointCode
import BinaryPT.Field
import BinaryTwo.LangLists

/-!
# Uniform computation on ordinary Weierstrass curves

The coefficients lie in a base field `k`. Computations on the extension
`K` use their images under the algebra map. The addition law only needs
the image of `A`. Its exceptional cases are tested on the point codes.
-/

namespace BinaryPT

open BinaryHecke BinaryHecke.Model WeierstrassCurve
open scoped WeierstrassCurve.Affine

variable {I : Type} {X : I → Tree}
  {k K : I → Type} [∀ i, Field (k i)] [∀ i, Field (K i)] [∀ i, Algebra (k i) (K i)]
  [∀ i, Pack (K i)] {A c : ∀ i, k i} {p q : ∀ i, Point (K i) (A i) (c i)}
  {z w u v : ∀ i, K i}

namespace PField

theorem pointX (hK : PField X K) (hp : P X p) : P X (fun i => x (p i)) :=
  (hp.pointCode.getD (hK.zero.pair hK.zero)).fst.congr fun i => by cases p i <;> rfl

theorem pointY (hK : PField X K) (hp : P X p) : P X (fun i => y (p i)) :=
  (hp.pointCode.getD (hK.zero.pair hK.zero)).snd.congr fun i => by cases p i <;> rfl

private theorem curveNegY (hK : PField X K) (A c : ∀ i, k i) (hz : P X z) (hw : P X w) :
    P X (fun i => ((curve (A i) (c i))⁄(K i)).negY (z i) (w i)) :=
  (hK.sub (hK.neg hw) hz).congr fun _ => by
    simp [Affine.negY, curve, Affine.baseChange, baseChange, WeierstrassCurve.map]

theorem negPoint (hK : PField X K) (hp : P X p) : P X (fun i => -p i) := by
  apply P.of_pointCode
  have hz := hK.pointX hp
  have hw := hK.curveNegY A c hz (hK.pointY hp)
  exact (hp.pointCode.isSome.bite (hz.pair hw).some (P.none X _)).congr fun i => by
    cases p i <;> rfl

variable [∀ i, DecidableEq (K i)]

theorem pointEq (hK : PField X K) (hp : P X p) (hq : P X q) :
    P X (fun i => decide (p i = q i)) := by
  have := hK.faithful
  exact hp.eq hq

theorem curveEqn (hK : PField X K) {a b : ∀ i, K i}
    (ha : P X a) (hb : P X b) (hz : P X z) (hw : P X w) :
    P X (fun i => decide (Kloosterman.eqn (a i) (b i) (z i) (w i))) :=
  hK.eq (hK.add (hK.pow hw (P.const X 2)) (hK.mul hz hw))
    (hK.add (hK.add (hK.pow hz (P.const X 3)) (hK.mul ha (hK.pow hz (P.const X 2))))
      (hK.pow hb (P.const X 2)))

/-- The constructor tests the curve equation and sends invalid pairs to infinity. -/
theorem mkPoint [∀ i, CharP (k i) 2] (hK : PField X K)
    (hA : P X (fun i => algebraMap (k i) (K i) (A i)))
    (hC : P X (fun i => algebraMap (k i) (K i) (c i)))
    (hc : ∀ i, c i ≠ 0) (hz : P X z) (hw : P X w) :
    P X (fun i => Model.mk (A i) (hc i) (z i) (w i)) := by
  apply P.of_pointCode
  refine ((hK.curveEqn hA hC hz hw).ite (hz.pair hw).some (P.none X _)).congr ?_
  intro i
  unfold Model.mk
  split <;> rfl

private theorem curveSlope (hK : PField X K)
    (hA : P X (fun i => algebraMap (k i) (K i) (A i))) (c : ∀ i, k i)
    (hz : P X z) (hu : P X u) (hw : P X w) (hv : P X v) :
    P X (fun i => ((curve (A i) (c i))⁄(K i)).slope (z i) (u i) (w i) (v i)) := by
  have h2 : P X (fun i => (2 : K i)) := (hK.natCast (P.const X 2)).congr fun _ => by norm_num
  have h3 : P X (fun i => (3 : K i)) := (hK.natCast (P.const X 3)).congr fun _ => by norm_num
  have ht := hK.div
    (hK.sub (hK.add (hK.mul h3 (hK.pow hz (P.const X 2))) (hK.mul (hK.mul h2 hA) hz)) hw)
    (hK.sub hw (hK.curveNegY A c hz hw))
  have hs := hK.div (hK.sub hw hv) (hK.sub hz hu)
  have hy := hK.eq hw (hK.curveNegY A c hu hv)
  exact ((hK.eq hz hu).ite (hy.ite hK.zero ht) hs).congr fun _ => by
    simp [Affine.slope, curve, Affine.baseChange, baseChange, WeierstrassCurve.map]

/-- The vertical case returns infinity. The other affine cases use
Mathlib's slope, abscissa, and ordinate formulas. -/
theorem addPoint (hK : PField X K)
    (hA : P X (fun i => algebraMap (k i) (K i) (A i))) (hp : P X p) (hq : P X q) :
    P X (fun i => p i + q i) := by
  let W := fun i => (curve (A i) (c i))⁄(K i)
  let m := fun i => (W i).slope (x (p i)) (x (q i)) (y (p i)) (y (q i))
  have hz := hK.pointX hp
  have hu := hK.pointX hq
  have hw := hK.pointY hp
  have hv := hK.pointY hq
  have hm : P X m := hK.curveSlope hA c hz hu hw hv
  have hx : P X (fun i => (W i).addX (x (p i)) (x (q i)) (m i)) :=
    (hK.sub (hK.sub (hK.sub (hK.add (hK.pow hm (P.const X 2)) hm) hA) hz) hu).congr
      fun _ => by simp [W, Affine.addX, curve, Affine.baseChange, baseChange, WeierstrassCurve.map]
  have hy : P X (fun i => (W i).addY (x (p i)) (x (q i)) (y (p i)) (m i)) :=
    hK.curveNegY A c hx (hK.add (hK.mul hm (hK.sub hx hz)) hw)
  have hb : P X (fun i => decide (x (p i) = x (q i) ∧ y (p i) = (W i).negY (x (q i)) (y (q i)))) :=
    ((hK.eq hz hu).band (hK.eq hw (hK.curveNegY A c hu hv))).congr fun _ => by
      simp [W]
  have ha := hb.ite (P.none X _) (hx.pair hy).some
  apply P.of_pointCode
  refine (hp.pointCode.isNone.bite hq.pointCode (hq.pointCode.isNone.bite hp.pointCode ha)).congr ?_
  intro i
  dsimp only [m, W]
  cases p i <;> cases q i
  any_goals rfl
  simp only [pointCode, x, y, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
    Affine.Point.add_def, Affine.Point.add]
  split
  · exact if_pos ‹_ ∧ _›
  · exact if_neg ‹¬(_ ∧ _)›

theorem doublePoint (hK : PField X K)
    (hA : P X (fun i => algebraMap (k i) (K i) (A i))) (hp : P X p) :
    P X (fun i => (2 : ℕ) • p i) :=
  (hK.addPoint hA hp hp).congr fun _ => (two_nsmul _).symm

theorem subPoint (hK : PField X K)
    (hA : P X (fun i => algebraMap (k i) (K i) (A i))) (hp : P X p) (hq : P X q) :
    P X (fun i => p i - q i) :=
  (hK.addPoint hA hp (hK.negPoint hq)).congr fun _ => (sub_eq_add_neg _ _).symm

theorem addPointFn (hK : PField X K)
    (hA : P X (fun i => algebraMap (k i) (K i) (A i))) (c : ∀ i, k i) :
    PF₂ X (fun i (a b : Point (K i) (A i) (c i)) => a + b) :=
  fun {_ _ _} s {_ _} ha hb => (hK.pull s).addPoint (hA.pull s) ha hb

/-- The scalar is an arbitrary binary natural number. -/
theorem nsmulPoint {n : I → ℕ} (hK : PField X K)
    (hA : P X (fun i => algebraMap (k i) (K i) (A i))) (hn : P X n) (hp : P X p) :
    P X (fun i => n i • p i) :=
  P.addMonoidNSMul (P.zeroPoint X K A c) (hK.addPointFn hA c) (hK.bounded.point A c) hn hp

theorem zsmulPoint {n : I → ℤ} (hK : PField X K)
    (hA : P X (fun i => algebraMap (k i) (K i) (A i))) (hn : P X n) (hp : P X p) :
    P X (fun i => n i • p i) :=
  P.addGroupZSMul (P.zeroPoint X K A c) (hK.addPointFn hA c)
    (fun {_ _ _} s {_} ha => (hK.pull s).negPoint ha) (hK.bounded.point A c) hn hp

/-- Coordinate powers followed by the curve equation test also work
for exponents that are not assumed to be the base field cardinality. -/
theorem frobPoint [∀ i, CharP (k i) 2] {n : I → ℕ} (hK : PField X K)
    (hA : P X (fun i => algebraMap (k i) (K i) (A i)))
    (hC : P X (fun i => algebraMap (k i) (K i) (c i)))
    (hc : ∀ i, c i ≠ 0) (hn : P X n) (hp : P X p) :
    P X (fun i => BinaryTwo.LangLists.frob (n i) (hc i) (p i)) := by
  have hm := hK.mkPoint hA hC hc (hK.pow (hK.pointX hp) hn) (hK.pow (hK.pointY hp) hn)
  exact (hp.pointCode.isSome.bite hm (P.zeroPoint X K A c)).congr fun i => by
    cases p i <;> rfl

theorem piPoint [∀ i, Fintype (k i)] (hK : PField X K)
    (hcard : P X (fun i => Fintype.card (k i))) (hp : P X p) :
    P X (fun i => π (K i) (A i) (c i) (p i)) := by
  have hf : PF X (fun i (a : K i × K i) =>
      (a.1 ^ Fintype.card (k i), a.2 ^ Fintype.card (k i))) :=
    fun {_ _ _} s {_} ha =>
      ((hK.pull s).pow ha.fst (hcard.pull s)).pair ((hK.pull s).pow ha.snd (hcard.pull s))
  apply P.of_pointCode
  exact (hp.pointCode.optionMap @hf).congr fun i => by cases p i <;> rfl

end PField

/-- Extend scalars through an intermediate field using only its computable
embedding. No list of the points over either field is needed. -/
theorem P.extendPoint {L : I → Type} [∀ i, Field (L i)] [∀ i, Pack (L i)]
    [∀ i, Algebra (k i) (L i)] [∀ i, Algebra (K i) (L i)]
    [∀ i, IsScalarTower (k i) (K i) (L i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (L i)]
    (hmap : PF X (fun i t => algebraMap (K i) (L i) t)) (hp : P X p) :
    P X (fun i => Model.extend (K i) (L i) (A i) (c i) (p i)) := by
  have hf : PF X (fun i (a : K i × K i) =>
      (algebraMap (K i) (L i) a.1, algebraMap (K i) (L i) a.2)) :=
    fun {_ _ _} s {_} ha => (hmap s ha.fst).pair (hmap s ha.snd)
  apply P.of_pointCode
  exact (hp.pointCode.optionMap @hf).congr fun i => by cases p i <;> rfl

section Inclusion

variable [∀ i, Pack (k i)] [∀ i, DecidableEq (k i)] [∀ i, DecidableEq (K i)]
  {r : ∀ i, Point (k i) (A i) (c i)}

theorem P.includePoint (hmap : PF X (fun i t => algebraMap (k i) (K i) t)) (hr : P X r) :
    P X (fun i => Model.includePoint (K i) (A i) (c i) (r i)) :=
  P.extendPoint (k := k) (K := k) (L := K) @hmap hr

theorem P.embedPoint [∀ i, CharP (k i) 2]
    (hmap : PF X (fun i t => algebraMap (k i) (K i) t)) (hc : ∀ i, c i ≠ 0) (hr : P X r) :
    P X (fun i => BinaryTwo.LangLists.embed (K i) (hc i) (r i)) :=
  (P.includePoint @hmap hr).congr fun i => (BinaryTwo.LangLists.embed_eq (hc i) (r i)).symm

end Inclusion

end BinaryPT
