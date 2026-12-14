import BinaryPT.GeoInput
import BinaryPT.Plane

/-!
# Querying finite pencil labels and multiplicities

The input to each multiplicity query consists of a scalar point, two indices,
and a projective coordinate. The point pairs are read from the two translated
lists. The same program handles all inputs in any reindexed family.
-/

namespace BinaryPT.PChoices

open BinaryCircle BinaryHecke.Model

variable {I : Type} {X : I → Tree} {q : I → ℕ}
  {T k J : I → Type} [∀ i, AddCommGroup (T i)] [∀ i, DecidableEq (T i)]
  [∀ i, Pack (T i)] [∀ i, Field (k i)] [∀ i, Field (J i)] [∀ i, Algebra (k i) (J i)]
  [∀ i, DecidableEq (J i)] [∀ i, Fintype (k i)] [∀ i, Pack (J i)]
  {A C : ∀ i, k i} {B : ∀ i, PointChoices (T i) (Point (J i) (A i) (C i))}
  (hB : PChoices X B q) (hc : ∀ i, C i ≠ 0) (hJ : PField X J)
  (hA : P X (fun i => algebraMap (k i) (J i) (A i)))
  (hC : P X (fun i => algebraMap (k i) (J i) (C i)))
  (hk : P X (fun i => Fintype.card (k i)))

include hB hJ hA hC hk

theorem coverLabelPF (j : Bool) :
    PF X (fun i => (B i).coverLabel (hc i) j) := by
  intro L Y σ hs z hz
  have hj := P.const Y j
  exact Plane.coverLabel (fun l => B (σ l)) (fun l => hc (σ l)) (hJ.pull hs)
    (hA.pull hs) (hC.pull hs) (hk.pull hs) (hB.center hs hj) (hB.half hs hj) hz

theorem multiplicitiesPF [∀ i, CharP (J i) 2] (hq : P X q) (j : Bool) :
    PF X (fun i (arg : T i × Fin (q i+1) × Fin (q i+1) × Option (J i)) =>
      (B i).multiplicities (hc i) (q i) j arg.1 arg.2.1 arg.2.2.1 arg.2.2.2) := by
  intro L Y σ hs arg ha
  have hj := P.const Y j
  have hb := hB.representative hs hj
  have hl := hB.divisor hs (hB.sub hs hb ha.fst) ha.snd.fst
  have hr := hB.divisor hs (hB.add hs hb ha.fst) ha.snd.snd.fst
  exact Plane.multiplicities (fun l => B (σ l)) (fun l => hc (σ l)) (hJ.pull hs)
    (hA.pull hs) (hC.pull hs) (hk.pull hs) (hB.center hs hj) (hB.half hs hj)
    (hB.marked.pull hs) (hq.pull hs) hl hr ha.snd.snd.snd

end BinaryPT.PChoices
