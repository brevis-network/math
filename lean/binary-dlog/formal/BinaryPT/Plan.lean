import BinaryPT.EntryData
import BinaryPT.Geometry
import BinaryPT.PlanLayout
import BinaryPT.PlaneChoices

/-!
# The finite plan for the single-pencil computation

The four lists fix the order of the matrix. Its entries use the pencil
indexed by `true`. The representative, partner, character, label and plane
multiplicity are computed on demand in ordinary point coordinates.
-/

namespace BinaryPT

open BinaryCircle BinaryHecke BinaryHecke.Model BinaryHermite
open BinaryHermite.Square (remaining)

variable {I : Type} {X : I → Tree} {k K J : I → Type}
  [∀ i, Field (k i)] [∀ i, Field (K i)] [∀ i, Field (J i)]
  [∀ i, Algebra (k i) (K i)] [∀ i, Algebra (k i) (J i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (J i)]
  [∀ i, CharP (k i) 2] [∀ i, CharP (J i) 2]
  [∀ i, Fintype (k i)] [∀ i, Fintype (J i)]
  [∀ i, Pack (k i)] [∀ i, Pack (K i)] [∀ i, Pack (J i)]
  {A C C₁ : ∀ i, k i} {q d a n : I → ℕ}
  {base : ∀ i, k i ≃ Fin (q i)} {enc : ∀ i, J i ≃ Fin ((q i)^2)}
  {ι : ∀ i, J i →+* K i}
  {D : ∀ i, Elliptic.Data (q i) (d i) (Point (K i) (A i) (C i)) (K i)}
  {hc : ∀ i, C i ≠ 0} {hc₁ : ∀ i, C₁ i ≠ 0}
  {hk : ∀ i, Fintype.card (k i) = q i} {hJ : ∀ i, Fintype.card (J i) = (q i)^2}

section Assembly

variable {T : I → Type} [∀ i, AddCommGroup (T i)] [∀ i, DecidableEq (T i)]
  [∀ i, Pack (T i)] {B : ∀ i, PointChoices (T i) (Point (J i) (A i) (C₁ i))}
  {f : ∀ i, (D i).twist → T i}

omit [∀ i, Pack (k i)] [∀ i, CharP (k i) 2] [∀ i, Fintype (J i)] in
/-- Work with the point lists abstractly until the plan is assembled. -/
private theorem assembled (h : PChoices X B q)
    (sq : ∀ i, Square (n i) (a i) (q i) (d i))
    (hf : PF X f)
    (hp : P X (fun i => NuLabels.projective (enc i)))
    (hi : P X (fun i => List.finRange (q i + 1)))
    (χ : PF X (fun i z => (NuCompute.character (d i) (B i).images (B i).marked
      (z - (B i).geometry.σ z) (sq i).residueUnit).val))
    (label : PF X (fun i => (B i).coverLabel (hc₁ i) true))
    (mult : PF X (fun i (u : T i × Fin (q i+1) × Fin (q i+1) × Option (J i)) =>
      (B i).multiplicities (hc₁ i) (q i) true u.1 u.2.1 u.2.2.1 u.2.2.2)) :
    PPlan X (fun i => (ChoicePlan.mk (D := D i) (B i) (f i)
      ((B i).coverLabel (hc₁ i)) ((B i).divisor (q i))
      ((B i).multiplicities (hc₁ i) (q i)) (NuLabels.projective (enc i))
      (List.finRange (q i + 1))).plan (sq i)) where
  map := hf
  scalar := h.scalar
  quadratic := h.quadratic
  projective := hp
  pair := hi
  zero := h.zero
  add := h.add
  neg := h.neg
  b := h.representative (.self X) (P.const X true)
  tr := h.tr
  character := χ
  partner := fun {_ Y _} hs {_} hz => h.partner hs (P.const Y true) hz
  divisor := h.divisor
  label := label
  mult := mult

end Assembly

/-- The character uses the retained modulus. The two plane queries use
the same quadratic embedding of the quotient curve coefficients. -/
theorem PGeometry.plan (h : PGeometry X base enc ι D hc hc₁ hk hJ)
    (sq : ∀ i, Square (n i) (a i) (q i) (d i))
    (hL : P X (fun i => remaining (n i) (q i))) (ha : P X a) :
    PPlan X (fun i => (FinitePlan.rows (base i) (enc i) (ι i) (D i)
      (hc i) (hc₁ i) (hk i) (hJ i)).plan (sq i)) := by
  have hA := h.input.baseQuadratic (.self X) h.input.coeffA
  have hC := h.input.baseQuadratic (.self X) h.coeff
  have hcard : P X (fun i => Fintype.card (k i)) :=
    h.input.size.congr fun i => (hk i).symm
  exact assembled (D := D) (enc := enc) (hc₁ := hc₁) h.choices sq
    h.map h.projective h.indices (h.character sq hL ha)
    (h.choices.coverLabelPF hc₁ h.input.quadraticField hA hC hcard true)
    (h.choices.multiplicitiesPF hc₁ h.input.quadraticField hA hC hcard h.input.size true)

/-- Answer each finite plan query using the coefficient selected
by the quotient search. Its two cardinality equalities come from the supplied
enumerations, so no cardinality procedure is needed for the varying fields. -/
theorem PGeoInput.plan [∀ i, DecidableEq (k i)]
    (h : PGeoInput X base enc ι D) (hc : ∀ i, C i ≠ 0)
    (sq : ∀ i, Square (n i) (a i) (q i) (d i))
    (hL : P X (fun i => remaining (n i) (q i))) (ha : P X a) :
    PPlan X (fun i => (FinitePlan.rows (base i) (enc i) (ι i) (D i)
      (hc i) (FinitePlan.coefficient (base i) (D i)).property
      ((Fintype.card_congr (base i)).trans (Fintype.card_fin _))
      ((Fintype.card_congr (enc i)).trans (Fintype.card_fin _))).plan (sq i)) :=
  (h.geometry h.coeff hc (fun i => (FinitePlan.coefficient (base i) (D i)).property)
    (fun i => (Fintype.card_congr (base i)).trans (Fintype.card_fin _))
    (fun i => (Fintype.card_congr (enc i)).trans (Fintype.card_fin _))).plan sq hL ha

end BinaryPT
