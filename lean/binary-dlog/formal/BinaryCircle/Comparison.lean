import BinaryCircle.Concrete

/-!
# A separate interface for comparing two circle solutions

The scalar-minor identity is the only use of the modification argument
in this reduction. It can be proved by any method, independently of
the construction of the divisor weights. This file also isolates the
part of the calculation that depends only on the field presentation.
-/

namespace BinaryCircle

open BinaryHecke BinaryKummer BinaryHermite
open BinaryTwo.Parameters (q s)
open Square (remaining)

section Reindex

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
  [CharP k 2] [CharP K 2] [CharP J 2] [CharP L 2]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [Fintype J] [DecidableEq k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  [IsAlgClosed L]
  {A C : k} {Q d a n : ℕ} {D : Elliptic.Data Q d (Model.Point K A C) K}
  (S : Nu.Extension L D n) (P : Square n a Q d)
  (base : k ≃ Fin Q) (enc : J ≃ Fin (Q^2)) (ι : J →+* K)
  (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)

/-- A solution comparison can be carried out on geometric point
labels, while the solver uses only the finite quadratic field. -/
theorem Nu.Extension.of_crosses
    (hs : (S.geometricPlan P base enc ι hι hc).Sections P.residueUnit)
    (hx : (S.geometricPlan P base enc ι hι hc).data.Crosses) :
    (FinitePlan.layout base enc ι D hc P).plan.Relations := by
  let _ : NeZero d := ⟨P.N_pos.ne'⟩
  rw [FinitePlan.layout, S.coefficient_selected P base, FinitePlan.layoutAt_eq]
  exact (S.frame P base enc ι hι hc).relations P
    ⟨fun _ => hx, fun _ => hs.reference P (S.geometric_valid P base enc ι hι hc)⟩

end Reindex

variable {n : ℕ} {G : Type*} [Field G]

def Layout.Obligations {n d q : ℕ} {E K J : Type*} [AddCommGroup E] [Field K]
    [Fintype J] {D : Elliptic.Data q d E K} (A : Layout n D J) : Prop :=
  A.plan.Covers ∧ A.plan.Relations

namespace Fields
open scoped Classical

variable (M : Fields n G)

/-- The algebraic-closure model used exclusively for statements
about the selected elliptic curve. -/
abbrev Geom (B : BinaryTwo.PreparedLog.Bundle M.base M.ambient (s (2*n)) (2*n)) :=
  Nu.Extension (AlgebraicClosure M.ambient) B.D n

noncomputable section
open scoped Classical

def geometric (hn : 4 ≤ n)
    {B : BinaryTwo.PreparedLog.Bundle M.base M.ambient (s (2*n)) (2*n)} (S : M.Geom B) :=
  S.geometricPlan (BinaryTwo.Parameters.square (le_trans (by decide : 2 ≤ 4) hn))
    M.enc M.labels (algebraMap M.quadratic M.ambient)
    (fun z => (IsScalarTower.algebraMap_apply M.quadratic M.ambient (AlgebraicClosure M.ambient) z).symm)
    B.hc

/-- These two inputs can be supplied independently. -/
structure Comparison (hn : 4 ≤ n) : Prop where
  traces : Model.RealizesCyclicTraces M.base
  sections : ∀ B, BinaryTwo.prepareCurve M.enc M.basis (by omega : 2 < 2*n) = some B →
    ∀ S : M.Geom B, (M.geometric hn S).Sections
      (BinaryTwo.Parameters.square (le_trans (by decide : 2 ≤ 4) hn)).residueUnit
  crosses : ∀ B, BinaryTwo.prepareCurve M.enc M.basis (by omega : 2 < 2*n) = some B →
    ∀ S : M.Geom B, (M.geometric hn S).data.Crosses

theorem comparison {hn : 4 ≤ n} (h : M.Geometry hn) (t : Model.RealizesCyclicTraces M.base) :
    M.Comparison hn := by
  refine ⟨t,fun B hb S => (h B hb S).1,?_⟩
  intro B hb S
  let P := BinaryTwo.Parameters.square (le_trans (by decide : 2 ≤ 4) hn)
  let ι := algebraMap M.quadratic M.ambient
  have he (z) : algebraMap M.ambient (AlgebraicClosure M.ambient) (ι z) =
      algebraMap M.quadratic (AlgebraicClosure M.ambient) z :=
    (IsScalarTower.algebraMap_apply _ _ _ z).symm
  have hk : Fintype.card M.base = q (2*n) :=
    (Fintype.card_congr M.enc).trans (Fintype.card_fin _)
  let _ : Fintype S.Twist := @Fintype.ofFinite _ S.finite_twist
  let _ : Fintype S.Quadratic := @Fintype.ofFinite _ S.finite_quadratic
  have hT : Fintype.card S.Twist ≤ 2*q (2*n) :=
    Nat.card_eq_fintype_card.symm.trans_le (S.twist_bound hk)
  have hv := S.geometric_valid P M.enc M.labels ι he B.hc
  by_cases hL : 1 < remaining n (q (2*n))
  · exact ((h B hb S).2.incidence P hv hT (S.kernel_bound hk)).comparison hL hv hT
      (S.kernel_bound hk)
  · have heq : remaining n (q (2*n)) = 1 := by have := P.remaining_pos; omega
    have : Subsingleton (ZMod (remaining n (q (2*n)))) := by rw [heq]; infer_instance
    exact fun _ _ _ _ _ _ _ _ => this.elim _ _

end

/-- Only the selected finite plan is used. -/
theorem plan_ready (hn : 4 ≤ n) (H : M.Comparison hn) :
    let P := BinaryTwo.Parameters.square (le_trans (by decide : 2 ≤ 4) hn)
    ∀ B, BinaryTwo.prepareCurve M.enc M.basis (BinaryTwo.PreparedLog.large P) = some B →
      let A := FinitePlan.layout M.enc M.labels (algebraMap M.quadratic M.ambient) B.D B.hc P
      A.Obligations := by
  classical
  intro P B hb A
  let L := AlgebraicClosure M.ambient
  let ι := algebraMap M.quadratic M.ambient
  have he (z) : algebraMap M.ambient L (ι z) = algebraMap M.quadratic L z :=
    (IsScalarTower.algebraMap_apply M.quadratic M.ambient L z).symm
  have hk : Fintype.card M.base = q (2*n) :=
    (Fintype.card_congr M.enc).trans (Fintype.card_fin _)
  obtain ⟨S⟩ := Nu.extend_model (L:=L) B.D B.hc hk (by omega) P.N_eq B.frob B.coord
  exact ⟨FinitePlan.covers M.enc M.labels ι B.D B.hc P,
    S.of_crosses P M.enc M.labels ι he B.hc (H.sections B hb S) (H.crosses B hb S)⟩

end Fields

namespace Auxiliary

variable [Fintype G] (A : Auxiliary n G) (hG : Fintype.card G = 2^n)
  (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
include hG hx hy

theorem of_ready (hn : 4 ≤ n) (t : Model.RealizesCyclicTraces A.base)
    (ready : ∀ B, BinaryTwo.prepareCurve A.enc A.basis (by omega : 2 < 2*n) = some B →
      (A.circles B).plan.Covers ∧ (A.circles B).plan.Relations) :
    ∃ r, A.run hn x y = some r ∧ Report.Valid x y r := by
  let P := BinaryTwo.Parameters.square (le_trans (by decide : 2 ≤ 4) hn)
  have : Finite A.ambient := Nat.finite_of_card_ne_zero (A.card.symm ▸ (pow_pos P.q_pos _).ne')
  let _ : Fintype A.ambient := Fintype.ofFinite _
  have hK : Fintype.card A.ambient = (q (2*n))^(2*n) := Nat.card_eq_fintype_card.symm.trans A.card
  apply BinaryTwo.PreparedLog.report_complete (BinaryTwo.Parameters.size_input hn) P A.enc
    A.basis A.small A.labels (fun B => (A.circles B).table) hK hG A.inject x y hx hy t
  intro B hb
  obtain ⟨cover,rel⟩ := ready B hb
  obtain ⟨W⟩ := P.projection_exists hK
  exact ⟨W,(A.circles B).plan.relative (BinaryTwo.decoder (BinaryTwo.Parameters.size_input hn)) P
    (algebraMap A.base A.ambient) A.small A.enc A.labels hK B.hA B.hC B.model B.hmk
    cover rel W⟩

end Auxiliary

namespace Fields

theorem compared [Fintype G] (M : Fields n G) (hG : Fintype.card G = 2^n) (x y : G)
    (hx : x ≠ 0) (hy : y ≠ 0) (hn : 4 ≤ n) (H : M.Comparison hn) :
    ∃ r, (M.auxiliary hn).run hn x y = some r ∧ Report.Valid x y r :=
  (M.auxiliary hn).of_ready hG x y hx hy hn H.traces (M.plan_ready hn H)

end Fields

namespace Concrete

variable [DecidableEq G] [Fintype G]

/-- The same solver with a replaceable proof of the scalar comparison. -/
theorem of_comparison (M : Models n G) (hG : Fintype.card G=2^n)
    (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (H : ∀ hn hl, (M hn hl).Comparison hn) :
    ∃ r, solve n M x y = some r ∧ Report.Valid x y r := by
  rw [solve,FastEngine.solve_eq (build M) hG x y hx hy]
  exact dispatch_complete hG x y hx hy (fun hn hl => ((M hn hl).auxiliary hn).run hn x y)
    (fun hn hl => (M hn hl).compared hG x y hx hy hn (H hn hl))

end Concrete
end BinaryCircle
