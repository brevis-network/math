import BinaryPT.GeoLabels

/-!
# Reading points of the finite quotient

A kernel test handles the point at infinity. Every other candidate is tested
against the two coordinate traces. The twist predicate uses only two powers.
-/

namespace BinaryPT.PGeoInput

open BinaryCircle BinaryHecke BinaryHecke.Model

variable {I : Type} {X : I → Tree} {k K J : I → Type}
  [∀ i, Field (k i)] [∀ i, Field (K i)] [∀ i, Field (J i)]
  [∀ i, Algebra (k i) (K i)] [∀ i, Algebra (k i) (J i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (J i)] [∀ i, Fintype (k i)]
  [∀ i, Pack (k i)] [∀ i, Pack (K i)] [∀ i, Pack (J i)]
  {A C C₁ : ∀ i, k i} {q d : I → ℕ}
  {base : ∀ i, k i ≃ Fin (q i)} {enc : ∀ i, J i ≃ Fin ((q i)^2)}
  {ι : ∀ i, J i →+* K i}
  {D : ∀ i, Elliptic.Data (q i) (d i) (Point (K i) (A i) (C i)) (K i)}
  {U : ∀ i, Point (K i) (A i) (C i)} {V : ∀ i, Point (J i) (A i) (C₁ i)}

theorem matchPoint (h : PGeoInput X base enc ι D) (hU : P X U) (hV : P X V) :
    P X (fun i => NuImages.matchPoint (ι i) (D i) (U i) (V i)) := by
  have hK := h.ambientField
  have hJ := h.quadraticField
  have hn := (hJ.pointEq hV (P.zeroPoint X J A C₁)).bnot
  have hx := hK.eq (h.quadraticAmbient (.self X) (hJ.pointX hV)) (h.cosetX hU)
  have hy := hK.eq (h.quadraticAmbient (.self X) (hJ.pointY hV)) (h.cosetY hU)
  exact (hn.band (hx.band hy)).congr fun _ => by
    rw [Bool.eq_iff_iff]
    simp [NuImages.matchPoint]

theorem antiTest (h : PGeoInput X base enc ι D) (hV : P X V) :
    P X (fun i => NuLabels.antiTest (q i) (V i)) := by
  have hJ := h.quadraticField
  have hx := hJ.pointX hV
  have hy := hJ.pointY hV
  exact ((hJ.eq (hJ.pow hx h.size) hx).band
    (hJ.eq (hJ.pow hy h.size) (hJ.add hy hx))).congr fun _ => by
      rw [Bool.eq_iff_iff]
      simp [NuLabels.antiTest]

variable [∀ i, CharP (k i) 2]

theorem readPoint (h : PGeoInput X base enc ι D)
    (hC₁ : P X C₁) (hc₁ : ∀ i, C₁ i ≠ 0) (hU : P X U) :
    P X (fun i => NuImages.readPoint (enc i) (ι i) (D i) (hc₁ i) (U i)) := by
  unfold NuImages.readPoint
  have hzero := P.zeroPoint X J A C₁
  apply (h.kernelTest hU).bite hzero
  apply P.getD _ hzero
  apply (h.quadratic hC₁ hc₁).find?
  intro I' Y σ hs z _ hz
  exact (h.pull hs).matchPoint (hU.pull hs) hz

theorem marked (h : PGeoInput X base enc ι D)
    (hC₁ : P X C₁) (hc₁ : ∀ i, C₁ i ≠ 0) :
    P X (fun i => NuImages.marked (enc i) (ι i) (D i) (hc₁ i)) :=
  h.readPoint hC₁ hc₁ h.lang

theorem images (h : PGeoInput X base enc ι D)
    (hC₁ : P X C₁) (hc : ∀ i, C i ≠ 0) (hc₁ : ∀ i, C₁ i ≠ 0) :
    P X (fun i => NuImages.images (enc i) (ι i) (D i) (hc₁ i) (base i) (hc i)) := by
  have := h.quadraticField.faithful
  unfold NuImages.images
  apply P.dedup
  apply (h.rational hc).map
  intro I' Y σ hs u _ hu
  exact (h.pull hs).readPoint (hC₁.pull hs) (fun j => hc₁ (σ j)) hu

variable [∀ i, CharP (J i) 2]

omit [∀ i, CharP (k i) 2] in
theorem toTwist (h : PGeoInput X base enc ι D)
    (hk : ∀ i, Fintype.card (k i) = q i) (hV : P X V) :
    P X (fun i => NuLabels.toTwist (hk i) (V i)) := by
  refine ((h.antiTest hV).bite hV.some (P.none X _)).of_encode ?_
  intro i
  unfold NuLabels.toTwist
  by_cases hv : NuLabels.antiTest (q i) (V i) = true
  · rw [if_pos hv, dif_pos hv]; rfl
  · rw [if_neg hv, dif_neg hv]; rfl

theorem scalar (h : PGeoInput X base enc ι D) (hC₁ : P X C₁)
    (hc₁ : ∀ i, C₁ i ≠ 0) (hk : ∀ i, Fintype.card (k i) = q i) :
    P X (fun i => NuLabels.scalar (enc i) (A i) (hc₁ i) (hk i)) := by
  have := h.quadraticField.faithful
  unfold NuLabels.scalar
  apply P.dedup
  apply (h.quadratic hC₁ hc₁).filterMap
  intro I' Y σ hs v _ hv
  exact (h.pull hs).toTwist (fun j => hk (σ j)) hv

theorem map (h : PGeoInput X base enc ι D) (hC₁ : P X C₁)
    (hc₁ : ∀ i, C₁ i ≠ 0) (hk : ∀ i, Fintype.card (k i) = q i) :
    PF X (fun i => NuImages.map (enc i) (ι i) (D i) (hc₁ i) (hk i)) := by
  intro I' Y σ hs u hu
  have hp := (h.pull hs).readPoint (hC₁.pull hs) (fun j => hc₁ (σ j)) hu.subtypeVal
  unfold NuImages.map
  apply ((h.pull hs).toTwist (fun j => hk (σ j)) hp).getD
  exact (P.zeroPoint X J A C₁).pull hs

end BinaryPT.PGeoInput
