import BinaryPT.GeoCharacter
import BinaryPT.GeoChoices
import BinaryPT.GeoRead

/-!
# Uniform computation of the finite circle geometry

The quotient curve uses the coefficient recovered from the two coordinate
sums. Its scalar group is the subtype cut out by the Frobenius test, so all
of its group operations have exactly the quadratic point encodings.
-/

namespace BinaryPT

open BinaryCircle BinaryHecke BinaryHecke.Model

variable {I : Type} {X : I → Tree} {k J : I → Type}
  [∀ i, Field (k i)] [∀ i, Field (J i)] [∀ i, Algebra (k i) (J i)]
  [∀ i, DecidableEq (J i)] [∀ i, Pack (J i)]
  {A C C₁ : ∀ i, k i} {q d : I → ℕ}

/-- Coset membership is decided against the rational image list. -/
theorem PField.classIndex (hJ : PField X J)
    (hA : P X (fun i => algebraMap (k i) (J i) (A i)))
    (hd : P X d) (hs : Small X d)
    {zs : ∀ i, List (Point (J i) (A i) (C₁ i))}
    {M V : ∀ i, Point (J i) (A i) (C₁ i)}
    (hzs : P X zs) (hM : P X M) (hV : P X V) :
    P X (fun i => NuCompute.classIndex (d i) (zs i) (M i) (V i)) := by
  have := hJ.faithful
  unfold NuCompute.classIndex
  apply P.getD _ (P.const X 0)
  apply (hd.range hs).find?
  intro I' Y σ h t _ ht
  have hmul := (hJ.pull h).nsmulPoint (hA.pull h) ht (hM.pull h)
  exact ((hJ.pull h).subPoint (hA.pull h) (hV.pull h) hmul).mem (hzs.pull h)

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Algebra (k i) (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, CharP (k i) 2] [∀ i, CharP (J i) 2]
  [∀ i, Fintype (k i)] [∀ i, Fintype (J i)]
  [∀ i, Pack (k i)] [∀ i, Pack (K i)]
  {base : ∀ i, k i ≃ Fin (q i)} {enc : ∀ i, J i ≃ Fin ((q i)^2)}
  {ι : ∀ i, J i →+* K i}
  {D : ∀ i, Elliptic.Data (q i) (d i) (Point (K i) (A i) (C i)) (K i)}

theorem PGeoInput.choices (h : PGeoInput X base enc ι D) (hC₁ : P X C₁)
    (hc : ∀ i, C i ≠ 0) (hc₁ : ∀ i, C₁ i ≠ 0)
    (hk : ∀ i, Fintype.card (k i) = q i) (hJ : ∀ i, Fintype.card (J i) = (q i)^2) :
    PChoices X (fun i => NuImages.choices (base i) (enc i) (ι i)
      (D i) (hc i) (hc₁ i) (hk i) (hJ i)) q := by
  have hF := h.quadraticField
  have := hF.faithful
  have hA : P X (fun i => algebraMap (k i) (J i) (A i)) :=
    h.baseQuadratic (.self X) h.coeffA
  have hp : PF X (fun i => NuLabels.power (J := J i) (A i) (hc₁ i) (q i)) := by
    intro I' Y σ hs z hz
    have hcard := h.size.congr fun i => (hk i).symm
    exact ((hF.pull hs).piPoint (hcard.pull hs) hz).congr fun j =>
      (NuLabels.power_eq (hk (σ j)) (hc₁ (σ j)) (z j)).symm
  have hz := P.zeroPoint X J A C₁
  refine PChoices.of_lists q hz ?_ ?_ hz (hF.addPointFn hA C₁) ?_
    (h.marked hC₁ hc₁) (h.images hC₁ hc hc₁) (h.scalar hC₁ hc₁ hk) (h.quadratic hC₁ hc₁)
    ?_ ?_ ?_
  · intro I' Y σ hs a b ha hb
    exact (hF.pull hs).addPoint (hA.pull hs) ha.subtypeVal hb.subtypeVal
  · intro I' Y σ hs a ha
    exact (hF.pull hs).negPoint ha.subtypeVal
  · intro I' Y σ hs a b ha hb
    exact (hF.pull hs).subPoint (hA.pull hs) ha hb
  · intro I' Y σ _ a ha
    exact ha.subtypeVal
  · intro I' Y σ hs a ha
    exact (hF.pull hs).negPoint (hp hs ha)
  · intro I' Y σ hs a ha
    exact (hF.pull hs).subPoint (hA.pull hs) ha (hp hs ha)

/-- A single family of uniform programs suffices for the entire geometry.
In particular `h.geometry h.coeff` uses the actual coefficient in the
algorithm, with its original fallback convention. -/
theorem PGeoInput.geometry (h : PGeoInput X base enc ι D) (hC₁ : P X C₁)
    (hc : ∀ i, C i ≠ 0) (hc₁ : ∀ i, C₁ i ≠ 0)
    (hk : ∀ i, Fintype.card (k i) = q i) (hJ : ∀ i, Fintype.card (J i) = (q i)^2) :
    PGeometry X base enc ι D hc hc₁ hk hJ := by
  have hb := h.choices hC₁ hc hc₁ hk hJ
  refine ⟨h, hC₁, hb, h.map hC₁ hc₁ hk, h.projective, h.indices, ?_⟩
  intro I' Y σ hs z hz
  have hA := h.baseQuadratic hs (h.coeffA.pull hs)
  have hF := h.quadraticField.pull hs
  exact hF.classIndex hA (h.degree.pull hs) (h.smallDegree.pull hs) (hb.images.pull hs)
    (hb.marked.pull hs) (hF.subPoint hA hz (hb.sigma hs hz))

end BinaryPT
