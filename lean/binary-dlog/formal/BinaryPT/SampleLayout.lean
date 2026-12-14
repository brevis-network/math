import BinaryPT.SamplePlan
import BinaryPT.Plan
import BinarySecant.Result

/-! # The exact table passed to the ratio decoder -/

namespace BinaryPT

open BinaryCircle BinaryHecke BinaryHecke.Model BinaryHermite BinarySecant
open BinaryHermite.Square (remaining)

variable {I : Type} {X : I → Tree} {k K J : I → Type}
  [∀ i, Field (k i)] [∀ i, Field (K i)] [∀ i, Field (J i)]
  [∀ i, Algebra (k i) (K i)] [∀ i, Algebra (k i) (J i)]
  [∀ i, DecidableEq (k i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (J i)]
  [∀ i, CharP (k i) 2] [∀ i, CharP (J i) 2]
  [∀ i, Fintype (k i)] [∀ i, Fintype (J i)]
  [∀ i, Pack (k i)] [∀ i, Pack (K i)] [∀ i, Pack (J i)]
  {A C : ∀ i, k i} {s d n a : I → ℕ}
  {base : ∀ i, k i ≃ Fin (s i * s i)} {enc : ∀ i, J i ≃ Fin ((s i * s i)^2)}
  {ι : ∀ i, J i →+* K i}
  {D : ∀ i, Elliptic.Data (s i * s i) (d i) (Point (K i) (A i) (C i)) (K i)}

/-- Query the solver's own sample table. The tested Frobenius and the
arithmetic Frobenius give the same layout, including the order of both
search lists and of the projected solution. -/
theorem PGeoInput.samples (h : PGeoInput X base enc ι D)
    (hc : ∀ i, C i ≠ 0) (sq : ∀ i, Square (n i) (a i) (s i * s i) (d i))
    (hL : P X (fun i => remaining (n i) (s i * s i))) (ha : P X a) :
    PF X (fun i => Result.samples (D i)
      (FinitePlan.layout (base i) (enc i) (ι i) (D i) (hc i) (sq i))
      (algebraMap (k i) (K i) (A i)) (algebraMap (k i) (K i) (C i))
      (Model.mk (A i) (hc i)) (ι i) (enc i)) := by
  have := h.quadraticField.faithful
  let _ : ∀ i, NeZero (remaining (n i) (s i * s i)) := fun i => ⟨(sq i).remaining_pos.ne'⟩
  intro R Y σ hs z hz
  apply ((h.plan hc sq hL ha).samples h hc hL hs hz).congr
  intro j
  dsimp only
  rw [layout_eq]
  rfl

end BinaryPT
