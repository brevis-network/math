import BinaryCircle.FiniteRows
import BinaryCircle.ChoicePairs
import BinaryCircle.ChoiceExtension
import BinaryCircle.Incidence
import BinaryCircle.Engine

/-!
# Matching the computed coefficients to geometric labels

The only geometric facts used here are the divisor and incidence
inputs on the chosen curve. All cardinality bounds, label transport,
the finite order and the trace-fiber search are derived.
-/

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryHermite BinaryCircle.FinitePlan

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
  [CharP k 2] [CharP K 2] [CharP J 2] [CharP L 2]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [Fintype J] [DecidableEq k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}
  (S : Extension L D n) (P : Square n a q d)
  (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
  (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)

private theorem card_of_labels {F : Type} [Fintype F] {m : ℕ} (e : F ≃ Fin m) :
    Fintype.card F=m := (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- The transport of the actually computed rows. -/
noncomputable def frame :
    (rows base enc ι D hc S.R.ne (card_of_labels base) (card_of_labels enc)).Tracks S :=
  S.tracks (card_of_labels base) (card_of_labels enc) enc ι hι P.N_eq base hc S.R.ne _ _ _

noncomputable def geometricPlan : Plan n D S.Twist S.Quadratic (Option J) (Fin (q+1)) :=
  (S.frame P base enc ι hι hc).geometric P

variable [IsAlgClosed L]

omit [CharP K 2] in
theorem geometric_valid :
    (S.geometricPlan P base enc ι hι hc).data.Valid q P.residueUnit := by
  have ht := NuImages.scalar_cover base enc ι D hc S.R.ne (card_of_labels base) (card_of_labels enc)
  have hg := NuImages.quadratic_cover base enc ι D hc S.R.ne (card_of_labels base) (card_of_labels enc)
  let e := S.frame P base enc ι hι hc
  exact e.finite_valid P hg (card_of_labels base) (fun _ => rfl) rfl
    (e.toAlignment.pair_sum (card_of_labels base) ht hg)

/-- The two remaining classes of hypotheses concern geometric
divisors and modifications, respectively. They are independent of
logarithms, of any solution to the matrix and of the input pair. -/
def Evidence : Prop :=
  letI : Fintype S.Twist := @Fintype.ofFinite _ S.finite_twist
  letI : Fintype S.Quadratic := @Fintype.ofFinite _ S.finite_quadratic
  let B := S.geometricPlan P base enc ι hι hc
  B.Sections P.residueUnit ∧ B.MapWitness

include S P in
omit [CharP k 2] [CharP J 2] [IsAlgClosed L] in
theorem coefficient_selected :
    FinitePlan.coefficient base D = ⟨S.R.C₁,S.R.ne⟩ := by
  unfold FinitePlan.coefficient
  dsimp only
  rw [dif_pos (S.target_ne base P.N_eq)]
  exact Subtype.ext (S.target_eq base P.N_eq)

theorem presentation (H : S.Evidence P base enc ι hι hc) :
    (layout base enc ι D hc P).Presentation P := by
  let _ : NeZero d := ⟨P.N_pos.ne'⟩
  let _ : Fintype S.Twist := @Fintype.ofFinite _ S.finite_twist
  let _ : Fintype S.Quadratic := @Fintype.ofFinite _ S.finite_quadratic
  let e := S.frame P base enc ι hι hc
  have hT : Fintype.card S.Twist ≤ 2*q :=
    Nat.card_eq_fintype_card.symm.trans_le (S.twist_bound (card_of_labels base))
  rw [layout,S.coefficient_selected P base,layoutAt_eq]
  refine Layout.Presentation.transport
    (A := geometricLayout base enc ι D hc (card_of_labels base) (card_of_labels enc) P
      ⟨S.R.C₁,S.R.ne⟩)
    (S.geometricPlan P base enc ι hι hc) (e.reindex P) e.map
    (geometric_covers base enc ι D hc _ _ P _) ?_
  intro _
  exact H.2.geometry P (S.geometric_valid P base enc ι hι hc)
    hT (S.kernel_bound (card_of_labels base)) H.1

end BinaryCircle.Nu.Extension
