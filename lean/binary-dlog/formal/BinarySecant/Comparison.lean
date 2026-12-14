import BinarySecant.Mixed
import BinarySecant.Marked
import BinarySecant.Support
import BinarySecant.TensorPlan
import BinarySecant.PencilPlan
import BinarySecant.Coverage
import BinarySecant.FiniteQuadric

/-!
# Proportionality for the computed single-pencil system

All hypotheses of the mixed Gram identity are proved here for the
actual point groups, finite direction lists and cofactor planes.
No hypothesis about a reference logarithm or an auxiliary family of
vector bundles enters the comparison.
-/

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryHermite BinarySecant
open BinaryHermite.Square (remaining)

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
    [CharP k 2] [CharP K 2] [CharP J 2] [CharP L 2]
    [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
    [IsScalarTower k K L] [IsScalarTower k J L]
    [Fintype k] [Fintype J] [DecidableEq k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A C : k} {q d a n s : ℕ} {D : Elliptic.Data q d (Point K A C) K}
    (S : Extension L D n) (P : Square n a q d)
    (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
    (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)
    [IsAlgClosed L] (sz : BinaryTwo.Size d s) (hq : q=s*s)
    (hm : Kloosterman.count A C = BinarySecant.Parameters.order d q)
include sz hq hm

omit [CharP K 2] in
theorem secant_minor (hL : 1 < remaining n q) :
    let B := (S.geometricPlan P base enc ι hι hc).data
    ∀ v p w z, Single B v p → Single B w z →
      OddPairing.Cross (v ∘ index) (w ∘ index) := by
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  have H := S.geometric_valid P base enc ι hι hc
  have W := S.geometric_window P base enc ι hι hc sz hq hm
  have hp := S.geometric_pencil P base enc ι hι hc W
  have ht := S.geometric_tangent P base enc ι hι hc
  obtain ⟨dir,arith,cfg⟩ := S.secantConfiguration P base enc ι hι hc hp
  obtain ⟨Q⟩ := dir.quadric (S.rowCover P base enc ι hι hc) arith cfg hp W ht
    (marked P hL H) ⟨_,P.q_power⟩ hk hJ
  let _ : Fintype S.Twist := @Fintype.ofFinite _ S.finite_twist
  let _ : Fintype S.Quadratic := @Fintype.ofFinite _ S.finite_quadratic
  exact Q.controls P hL ht H W hk hJ
    (Nat.card_eq_fintype_card.symm.trans_le (S.twist_bound hk)) (S.kernel_bound hk) S.trace_onto

include S hι in
/-- The same comparison with the labels used by the executable procedure. -/
theorem finite_minor (hL : 1 < remaining n q) :
    let B := (FinitePlan.layout base enc ι D hc P).plan.data
    ∀ v p w z, Single B v p → Single B w z →
      OddPairing.Cross (v ∘ index) (w ∘ index) := by
  let _ : NeZero d := ⟨P.N_pos.ne'⟩
  rw [FinitePlan.layout,S.coefficient_selected P base,FinitePlan.layoutAt_eq]
  exact ((S.frame P base enc ι hι hc).reindex P).single_cross
    (S.secant_minor P base enc ι hι hc sz hq hm hL)

/-- The reference solution and the comparison are logically distinct.
Only the first one uses the divisor section formulas. -/
theorem secant_relations (hL : 1 < remaining n q)
    (hs : (S.geometricPlan P base enc ι hι hc).Sections P.residueUnit) :
    BinarySecant.Relations (FinitePlan.layout base enc ι D hc P).plan :=
  S.computed_relations P base enc ι hι hc sz hq hm hs
    (S.secant_minor P base enc ι hι hc sz hq hm hL)

end BinaryCircle.Nu.Extension
