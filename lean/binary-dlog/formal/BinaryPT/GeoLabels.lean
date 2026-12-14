import BinaryPT.GeoInput
import BinaryPT.Point
import BinaryPT.ListMapDedup
import BinaryPT.Range

/-!
# The small-field lists and the quotient coefficient

The coordinate sums on the ambient curve have exactly `d` terms.
Only the base and quadratic field lists are enumerated.
-/

namespace BinaryPT.PGeoInput

open BinaryCircle BinaryHecke BinaryHecke.Model BinaryHecke.PairedSum

variable {I : Type} {X : I → Tree} {k K J : I → Type}
  [∀ i, Field (k i)] [∀ i, Field (K i)] [∀ i, Field (J i)]
  [∀ i, Algebra (k i) (K i)] [∀ i, Algebra (k i) (J i)]
  [∀ i, DecidableEq (K i)] [∀ i, Fintype (k i)]
  [∀ i, Pack (k i)] [∀ i, Pack (K i)] [∀ i, Pack (J i)]
  {A C C₁ : ∀ i, k i} {q d : I → ℕ}
  {base : ∀ i, k i ≃ Fin (q i)} {enc : ∀ i, J i ≃ Fin ((q i)^2)}
  {ι : ∀ i, J i →+* K i}
  {D : ∀ i, Elliptic.Data (q i) (d i) (Point (K i) (A i) (C i)) (K i)}
  {U : ∀ i, Point (K i) (A i) (C i)}

theorem coset (h : PGeoInput X base enc ι D)
    {f : ∀ i, Point (K i) (A i) (C i) → K i} (hf : PF X f) (hU : P X U) :
    P X (fun i => cosetSum (f i) (d i) (D i).Q (U i)) := by
  have ht : P X (fun i =>
      (List.range (d i)).map (fun t => f i (U i + t • (D i).Q))) := by
    apply (h.degree.range h.smallDegree).map
    intro I' Y σ hs t _ ht
    have hK := h.ambientField.pull hs
    have hA := h.baseAmbient hs (h.coeffA.pull hs)
    exact hf hs (hK.addPoint hA (hU.pull hs) (hK.nsmulPoint hA ht (h.kernel.pull hs)))
  apply (ht.sum_bounded h.ambientField.zero h.ambientField.addFn h.ambientField.bounded).congr
  intro i
  have hr : (List.range (d i)).toFinset = Finset.range (d i) := by ext; simp
  rw [← List.sum_toFinset _ List.nodup_range, hr]
  rfl

theorem cosetX (h : PGeoInput X base enc ι D) (hU : P X U) :
    P X (fun i => cosetSum x (d i) (D i).Q (U i)) :=
  h.coset (f := fun _ => Model.x)
    (fun {_ _ _} hs {_} hp => (h.ambientField.pull hs).pointX hp) hU

theorem cosetY (h : PGeoInput X base enc ι D) (hU : P X U) :
    P X (fun i => cosetSum y (d i) (D i).Q (U i)) :=
  h.coset (f := fun _ => Model.y)
    (fun {_ _ _} hs {_} hp => (h.ambientField.pull hs).pointY hp) hU

theorem coefficient (h : PGeoInput X base enc ι D) :
    P X (fun i => FiniteQuotient.coefficient (D i)) := by
  have hz := h.cosetX h.lang
  have hw := h.cosetY h.lang
  have hK := h.ambientField
  have hA := h.baseAmbient (.self X) h.coeffA
  exact hK.sub (hK.add (hK.pow hw (P.const X 2)) (hK.mul hz hw))
    (hK.add (hK.pow hz (P.const X 3)) (hK.mul hA (hK.pow hz (P.const X 2))))

theorem target (h : PGeoInput X base enc ι D) :
    P X (fun i => FiniteQuotient.target (base i) (D i)) := by
  unfold FiniteQuotient.target
  apply P.getD _ h.smallField.one
  apply h.baseList.find?
  intro I' Y σ hs c _ hc
  have hK := h.ambientField.pull hs
  exact hK.eq (hK.pow (h.baseAmbient hs hc) (P.const Y 2)) (h.coefficient.pull hs)

theorem coeff [∀ i, DecidableEq (k i)] (h : PGeoInput X base enc ι D) :
    P X (fun i => (FinitePlan.coefficient (base i) (D i)).val) := by
  refine ((h.smallField.isZero h.target).ite h.smallField.one h.target).congr ?_
  intro i
  unfold FinitePlan.coefficient
  dsimp only
  split <;> simp_all only [ne_eq, not_true_eq_false, ↓reduceDIte]

theorem projective (h : PGeoInput X base enc ι D) :
    P X (fun i => NuLabels.projective (enc i)) := by
  unfold NuLabels.projective
  apply (P.none X J).cons
  apply h.quadraticList.map
  intro I' Y σ _ z _ hz
  exact hz.some

theorem indices (h : PGeoInput X base enc ι D) :
    P X (fun i => List.finRange (q i + 1)) :=
  h.size.succ.finRange h.smallSize.succ

theorem kernelTest (h : PGeoInput X base enc ι D) (hU : P X U) :
    P X (fun i => NuImages.kernelTest (D i) (U i)) := by
  refine ((h.degree.finRange h.smallDegree).any
    (p := fun i t => decide (U i = t.val • (D i).Q)) ?_).congr ?_
  · intro I' Y σ hs t _ ht
    have hK := h.ambientField.pull hs
    have hA := h.baseAmbient hs (h.coeffA.pull hs)
    exact hK.pointEq (hU.pull hs) (hK.nsmulPoint hA ht.finVal (h.kernel.pull hs))
  · intro i
    rw [Bool.eq_iff_iff]
    simp [NuImages.kernelTest]

variable [∀ i, CharP (k i) 2]

theorem rational (h : PGeoInput X base enc ι D) (hc : ∀ i, C i ≠ 0) :
    P X (fun i => NuImages.rational (K := K i) (base i) (A i) (hc i)) := by
  have := h.ambientField.faithful
  unfold NuImages.rational
  apply P.dedup
  apply (P.zeroPoint X K A C).cons
  apply (h.baseList.product h.baseList).map
  intro I' Y σ hs z _ hz
  exact (h.ambientField.pull hs).mkPoint (h.baseAmbient hs (h.coeffA.pull hs))
    (h.baseAmbient hs (h.coeffC.pull hs)) (fun j => hc (σ j))
    (h.baseAmbient hs hz.fst) (h.baseAmbient hs hz.snd)

variable [∀ i, DecidableEq (J i)]

theorem quadratic (h : PGeoInput X base enc ι D) (hC₁ : P X C₁) (hc₁ : ∀ i, C₁ i ≠ 0) :
    P X (fun i => NuLabels.quadratic (enc i) (A i) (hc₁ i)) := by
  have := h.quadraticField.faithful
  unfold NuLabels.quadratic
  apply P.dedup
  apply (P.zeroPoint X J A C₁).cons
  apply (h.quadraticList.product h.quadraticList).map
  intro I' Y σ hs z _ hz
  exact (h.quadraticField.pull hs).mkPoint (h.baseQuadratic hs (h.coeffA.pull hs))
    (h.baseQuadratic hs (hC₁.pull hs)) (fun j => hc₁ (σ j)) hz.fst hz.snd

end BinaryPT.PGeoInput
