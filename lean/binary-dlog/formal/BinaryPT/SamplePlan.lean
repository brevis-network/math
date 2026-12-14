import BinaryPT.Sample
import BinaryPT.GeoInput
import BinaryPT.Point
import BinaryPT.Entry

/-! # Reading the active projection on an ordinary model -/

namespace BinaryPT

open BinaryCircle BinaryHecke BinaryHecke.Model BinaryHermite BinarySecant
open BinaryHermite.Square (remaining)

variable {I : Type} {X : I → Tree}
  {k K J : I → Type}
  [∀ i, Field (k i)] [∀ i, Field (K i)] [∀ i, Field (J i)]
  [∀ i, Algebra (k i) (K i)] [∀ i, Algebra (k i) (J i)]
  [∀ i, DecidableEq (K i)] [∀ i, Fintype (k i)]
  [∀ i, Pack (k i)] [∀ i, Pack (K i)] [∀ i, Pack (J i)]
  {A C : ∀ i, k i} {q d n : I → ℕ}
  {base : ∀ i, k i ≃ Fin (q i)} {enc : ∀ i, J i ≃ Fin ((q i)^2)}
  {ι : ∀ i, J i →+* K i}
  {D : ∀ i, Elliptic.Data (q i) (d i) (Point (K i) (A i) (C i)) (K i)}

/-- The extension-field Frobenius raises coordinates to the size of the
base field. Its action is available for any affine point and for infinity. -/
theorem PGeoInput.sampleFrobenius (h : PGeoInput X base enc ι D) :
    PF X (fun i p => (D i).π p) := by
  have hcard : P X (fun i => Fintype.card (k i)) :=
    h.size.congr fun i => ((Fintype.card_congr (base i)).trans (Fintype.card_fin _)).symm
  intro R Y σ hs p hp
  apply ((h.ambientField.pull hs).piPoint (hcard.pull hs) hp).congr
  intro j
  dsimp only
  rw [h.frob]

variable [∀ i, CharP (k i) 2]
  {T Γ V F : I → Type}
  [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (Γ i)]
  [∀ i, Pack (T i)] [∀ i, Pack (Γ i)] [∀ i, Pack (V i)] [∀ i, Pack (F i)]
  [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (V i)] [∀ i, FaithfulPack (T i)]
  [∀ i, FaithfulPack (V i)] [∀ i, NeZero (remaining (n i) (q i))]
  {B : ∀ i, Plan (n i) (D i) (T i) (Γ i) (V i) (F i)}

/-- Solve the projected system and query it at the label of the lifted point. -/
theorem PPlan.samples (b : PPlan X B) (h : PGeoInput X base enc ι D)
    (hc : ∀ i, C i ≠ 0) (hL : P X (fun i => remaining (n i) (q i))) :
    PF X (fun i => Sample.withBias (D i) (B i).data (B i).map BinarySecant.index (B i).scalar
      (B i).quadratic (B i).projective (B i).pair (BinarySecant.activeList (B i).scalar)
      (algebraMap (k i) (K i) (A i)) (algebraMap (k i) (K i) (C i))
      (Model.mk (A i) (hc i)) (ι i) (enc i)) := by
  have := h.ambientField.faithful
  have hA : P X (fun i => algebraMap (k i) (K i) (A i)) := h.baseAmbient (.self X) h.coeffA
  have hC : P X (fun i => algebraMap (k i) (K i) (C i)) := h.baseAmbient (.self X) h.coeffC
  have hmk : PF₂ X (fun i => Model.mk (K := K i) (A i) (hc i)) := by
    intro R Y σ hs z w hz hw
    exact (h.ambientField.pull hs).mkPoint (hA.pull hs) (hC.pull hs) (fun j => hc (σ j)) hz hw
  intro R Y σ hs z hz
  exact PF.withBias (D := D) (φ := fun i => (B i).map)
    (index := fun i => BinarySecant.index (T := T i))
    (C := fun i => (B i).data) (ts := fun i => (B i).scalar)
    (gs := fun i => (B i).quadratic) (xs := fun i => (B i).projective)
    (is := fun i => (B i).pair)
    h.ambientField h.quadraticField hA hC @hmk h.quadraticAmbient
    h.quadraticList (P.zeroPoint X K A C) h.sampleFrobenius
    (fun {_ _ _} hs {_} hp => (h.ambientField.pull hs).negPoint hp)
    b.map b.index b.activeList hL (b.projectedSolve hL) hs hz

end BinaryPT
