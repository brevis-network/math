import BinaryPT.Point
import BinaryPT.Dense
import BinaryPT.Roots
import BinaryTwo.LangLists

/-!
# Computing a point satisfying the Lang equation

The first root search has a coefficient list of length `2*q+3`. For
each abscissa only a quadratic root search is needed. A group equality
then selects the first solution. The ambient field is never enumerated.
-/

namespace BinaryPT

open BinaryHecke BinaryHecke.Model BinaryHecke.CurveSearch BinaryHecke.BinaryRoots
open BinaryTwo
open BinaryTwo.LangLists (horizontal vertical)

section Bundle

variable {k K : Type} [Field k] [Field K] [Algebra k K] [CharP k 2] [CharP K 2]
  [Fintype k] [DecidableEq k] [DecidableEq K] {d q H : ℕ}

/-- Assemble the certified curve without making any further choices. -/
private noncomputable def fromLangPoint (hk : Fintype.card k = q) (hd : 2 < d)
    (b : Rational k d H) (Z : Point K b.A b.c)
    (hZ : π K b.A b.c Z = Z + includePoint K b.A b.c b.Q) :
    Prepared k K q d H := by
  have ho : addOrderOf (includePoint K b.A b.c b.Q) = d := (include_order b.Q).trans b.order
  have hf := include_fixed (K := K) b.Q
  refine ⟨b.A, b.c, b.hc, b.card, Model.data hk hd _ Z ho hf hZ,
    Model.ordinary hk hd _ Z ho hf hZ b.hc, ?_, ?_, Model.represents b.hc rfl, rfl, rfl⟩
  · rw [← map_pow, ← hk, FiniteField.pow_card]
  · rw [← map_pow, ← hk, FiniteField.pow_card]

end Bundle

namespace PField

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {q : I → ℕ} {a v z : ∀ i, K i}

theorem langHorizontal (hK : PField X K) (hq : P X q) (hsq : Small X q)
    (ha : P X a) (hv : P X v) :
    P X (fun i => horizontal (q i) (a i) (v i)) := by
  have ht := P.const X 2
  have hs := Small.const X 2
  have h2q := ht.nmul hq
  have hs2q := hs.mul hsq
  have hf := hK.denseMon (h2q.nadd ht) (hs2q.add hs) hK.one
  have hg := hK.denseAdd (hK.denseMon ht hs hK.one) (hK.denseMon h2q hs2q hK.one)
  exact hK.denseAdd
    (hK.denseAdd (hK.denseAdd hf (hK.denseScale (hK.pow ha ht) hg))
      (hK.denseMon hq.succ hsq.succ ha))
    (hK.pow hv ht).singleton

theorem langVertical (hK : PField X K) (ha : P X a) (hv : P X v) (hz : P X z) :
    P X (fun i => vertical (a i) (v i) (z i)) := by
  have ht := P.const X 2
  have h := hK.add (hK.add (hK.pow hz (P.const X 3)) (hK.mul ha (hK.pow hz ht))) (hK.pow hv ht)
  exact (hK.neg h).cons (hz.cons hK.one.singleton)

variable {k : I → Type} [∀ i, Field (k i)] [∀ i, Algebra (k i) (K i)]
  [∀ i, CharP (k i) 2] [∀ i, DecidableEq (K i)]
  {m d H : I → ℕ} {basis : ∀ i, Coordinates (K i) (m i)}
  {A c : ∀ i, k i} {Q : ∀ i, Point (K i) (A i) (c i)}

/-- Generate pairs of roots in the same order as the Lang search. -/
theorem langCandidates (hK : PField X K)
    (hpairs : P X (fun i => (basis i).pairs))
    (hq : P X q) (hsq : Small X q)
    (hA : P X (fun i => algebraMap (k i) (K i) (A i)))
    (hC : P X (fun i => algebraMap (k i) (K i) (c i)))
    (hc : ∀ i, c i ≠ 0) (hQ : P X Q) :
    P X (fun i => LangLists.candidates (basis i) (q i) (hc i) (Q i)) := by
  have hzs := hK.roots (b := basis) hpairs (hK.langHorizontal hq hsq (hK.pointX hQ) hC)
  unfold LangLists.candidates
  apply hzs.flatMap
  intro J Y σ hσ z _ hz
  have hF := hK.pull hσ
  have hws := hF.roots (b := fun j => basis (σ j)) (hpairs.pull hσ)
    (hF.langVertical (hA.pull hσ) (hC.pull hσ) hz)
  apply hws.map
  intro L Z τ hτ w _ hw
  have h := hσ.trans hτ
  exact (hK.pull h).mkPoint (hA.pull h) (hC.pull h) (fun l => hc (σ (τ l))) (hz.pull hτ) hw

/-- Test the Frobenius equation on candidates, retaining failure as `none`. -/
theorem langSolve (hK : PField X K)
    (hpairs : P X (fun i => (basis i).pairs))
    (hq : P X q) (hsq : Small X q)
    (hA : P X (fun i => algebraMap (k i) (K i) (A i)))
    (hC : P X (fun i => algebraMap (k i) (K i) (c i)))
    (hc : ∀ i, c i ≠ 0) (hQ : P X Q) :
    P X (fun i => LangLists.solve (basis i) (q i) (hc i) (Q i)) := by
  unfold LangLists.solve
  apply (hK.langCandidates (basis := basis) hpairs hq hsq hA hC hc hQ).find?
  intro J Y σ hσ z _ hz
  have hF := hK.pull hσ
  have hf := hF.frobPoint (hA.pull hσ) (hC.pull hσ) (fun j => hc (σ j)) (hq.pull hσ) hz
  exact hF.pointEq hf (hF.addPoint (hA.pull hσ) hz (hQ.pull hσ))

variable [∀ i, CharP (K i) 2] [∀ i, Fintype (k i)] [∀ i, Fintype (K i)]
    [∀ i, Pack (k i)] [∀ i, DecidableEq (k i)]
    {b : ∀ i, Rational (k i) (d i) (H i)}

/-- The included generator and the computed Lang point supply the two
points needed downstream. Existence certifies that the search succeeded. -/
theorem prepareCurve (hK : PField X K)
    (hmap : PF X (fun i t => algebraMap (k i) (K i) t))
    (hA : P X (fun i => (b i).A)) (hC : P X (fun i => (b i).c))
    (hQ : P X (fun i => (b i).Q))
    (hpairs : P X (fun i => (basis i).pairs)) (hq : P X q) (hsq : Small X q)
    (hkcard : ∀ i, Fintype.card (k i) = q i)
    (hKcard : ∀ i, Fintype.card (K i) = q i ^ d i)
    (hKbin : ∀ i, Fintype.card (K i) = 2 ^ m i) (hd : ∀ i, 2 < d i) :
    ∃ B : ∀ i, Prepared (k i) (K i) (q i) (d i) (H i),
      P X (fun i => (B i).A) ∧ P X (fun i => (B i).c) ∧
      P X (fun i => (B i).D.Q) ∧ P X (fun i => (B i).D.P) := by
  let R := fun i => includePoint (K i) (b i).A (b i).c (b i).Q
  have hR : P X R := P.includePoint @hmap hQ
  have ho (i : I) : addOrderOf (R i) = d i := (include_order (b i).Q).trans (b i).order
  have hf (i : I) : π (K i) (b i).A (b i).c (R i) = R i := include_fixed (b i).Q
  choose Z hZ hlang using fun i =>
    LangLists.solve_spec (basis i) (hKbin i) (hkcard i) (hKcard i) (b i).hc
      (hd i) (R i) (ho i) (hf i)
  have hsol := hK.langSolve (basis := basis) hpairs hq hsq (hmap.apply hA) (hmap.apply hC)
    (fun i => (b i).hc) hR
  have hp : P X Z := (hsol.congr hZ).raw.left
  exact ⟨fun i => fromLangPoint (hkcard i) (hd i) (b i) (Z i) (hlang i), hA, hC, hR, hp⟩

end PField
end BinaryPT
