import BinaryCircle.GeometricPlan
import BinaryCircle.FieldsExist
import BinaryCircle.ReportCheck

/-!
# Concrete solver from field presentations

For n ≥ 4 the auxiliary size is the square of the first power of two
at least 32·(2n). Trial division at 2q first determines whether the curve
is needed at all. In the curve branch, every circle coefficient and
projected coordinate is computed from the supplied field operations.
Only the nonfailure theorem uses the geometric assumptions below.
-/

namespace BinaryCircle

open BinaryHermite BinaryHecke BinaryKummer
open BinaryTwo.Parameters (q s)
open Square (remaining)

variable {n : ℕ} {G : Type*} [Field G]

namespace Fields

variable (M : Fields n G)

/-- No coefficient table is present in M. The actual searches for axes,
pairs and plane equations are run on the curve chosen by preparation. -/
def auxiliary (hn : 4 ≤ n) : Auxiliary n G where
  base := M.base
  quadratic := M.quadratic
  ambient := M.ambient
  enc := M.enc
  labels := M.labels
  small := algebraMap M.quadratic M.ambient
  inject := M.inject
  card := M.card
  basis := M.basis
  circles B := FinitePlan.layout M.enc M.labels (algebraMap M.quadratic M.ambient)
    B.D B.hc (BinaryTwo.Parameters.square (le_trans (by decide : 2 ≤ 4) hn))

noncomputable section

/-- A presentation of the geometric identities for the particular curve
chosen by the search. Geometric points lie over an algebraic closure,
which need not be represented by the algorithm. -/
def Geometry (hn : 4 ≤ n) : Prop := by
  classical
  let P := BinaryTwo.Parameters.square (le_trans (by decide : 2 ≤ 4) hn)
  let L := AlgebraicClosure M.ambient
  let ι := algebraMap M.quadratic M.ambient
  have he (z) : algebraMap M.ambient L (ι z) = algebraMap M.quadratic L z :=
    (IsScalarTower.algebraMap_apply M.quadratic M.ambient L z).symm
  exact ∀ B, BinaryTwo.prepareCurve M.enc M.basis (BinaryTwo.PreparedLog.large P) = some B →
    ∀ S : Nu.Extension L B.D n, S.Evidence P M.enc M.labels ι he B.hc

theorem valid (hn : 4 ≤ n) (traces : Model.RealizesCyclicTraces M.base)
    (hyp : M.Geometry hn) : (M.auxiliary hn).Valid hn := by
  classical
  let P := BinaryTwo.Parameters.square (le_trans (by decide : 2 ≤ 4) hn)
  let L := AlgebraicClosure M.ambient
  let ι := algebraMap M.quadratic M.ambient
  have he (z) : algebraMap M.ambient L (ι z) = algebraMap M.quadratic L z :=
    (IsScalarTower.algebraMap_apply M.quadratic M.ambient L z).symm
  have hk : Fintype.card M.base = q (2*n) :=
    (Fintype.card_congr M.enc).trans (Fintype.card_fin _)
  refine ⟨traces,?_⟩
  change ∀ B : BinaryTwo.PreparedLog.Bundle M.base M.ambient (s (2*n)) (2*n),
    BinaryTwo.prepareCurve M.enc M.basis (BinaryTwo.PreparedLog.large P) = some B →
      (FinitePlan.layout M.enc M.labels ι B.D B.hc P).Presentation P
  intro B hb
  obtain ⟨S⟩ := Nu.extend_model (L:=L) B.D B.hc hk (by omega) P.N_eq B.frob B.coord
  exact S.presentation P M.enc M.labels ι he B.hc (hyp B hb S)

end
end Fields

namespace Concrete

/-- A delayed choice of auxiliary fields. No curves or tables occur
in the data for this choice. The input field itself is arbitrary. -/
abbrev Models (n : ℕ) (G : Type*) [Field G] :=
  4 ≤ n → 1 < remaining n (q (2*n)) → Fields n G

def build (M : Models n G) : Build n G := fun hn hl => (M hn hl).auxiliary hn

/-- The remaining mathematical hypotheses. Neither affects the
computation or the proof of correctness of any returned report. -/
def Inputs (M : Models n G) : Prop :=
  ∀ hn hl, Model.RealizesCyclicTraces (M hn hl).base ∧ (M hn hl).Geometry hn

theorem exists_models [Fintype G] [CharP G 2] (hG : Fintype.card G = 2^n) :
    Nonempty (Models n G) := by
  classical
  exact ⟨fun hn _ => (Fields.exists_model hn hG).some⟩

variable [DecidableEq G]

/-- Explicit computation. Outer none means that preparation or the
public table check rejected the data. The inner answer, when absent,
is a proof of nonmembership by means of the returned period. -/
def solve (n : ℕ) (M : Models n G) (x y : G) : Option Report :=
  FastEngine.solve n (build M) x y

variable [Fintype G] (M : Models n G) (hG : Fintype.card G=2^n)
  (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
include hG hx hy

/-- Correctness of any returned answer, with no hypotheses from
elliptic-curve or bundle theory. -/
theorem sound (r : Report) (hr : solve n M x y = some r) : Report.Valid x y r :=
  FastEngine.sound (build M) hG x y hx hy r hr

theorem checked (r : Report) (hr : solve n M x y = some r) :
    ReportCheck.check n x y r = true ∧
      ∀ k, r.answer = some k → k < r.period ∧ ∀ j : ℕ, x^j=y ↔ j % r.period=k :=
  ReportCheck.check_result (build M) hG x y hx hy r hr

/-- The complete reduction including the two accurate return cases,
conditional only on the displayed geometric inputs. -/
theorem complete (h : Inputs M) :
    ∃ r, solve n M x y = some r ∧ Report.Valid x y r :=
  FastEngine.complete (build M) hG x y hx hy
    (fun hn hl => (M hn hl).valid hn (h hn hl).1 (h hn hl).2)

/-- Nonfailure without any geometric assumption in the two cases where
the explicit procedure does not use a curve. -/
theorem direct (h : n < 4 ∨ remaining n (q (2*n)) = 1) :
    ∃ r, solve n M x y = some r ∧ Report.Valid x y r :=
  complete M hG x y hx hy (fun hn hl => by omega)

/-- Readable specification of the period, the least solution and the
negative certificate. -/
theorem specification (h : Inputs M) :
    ∃ r, solve n M x y = some r ∧ r.period = orderOf x ∧
      ReportCheck.check n x y r = true ∧
      (∀ k, r.answer = some k → k < r.period ∧ ∀ j : ℕ, x^j=y ↔ j%r.period=k) ∧
      (r.answer = none → x^r.period = 1 ∧ y^r.period ≠ 1) := by
  obtain ⟨r,hr,hv⟩ := complete M hG x y hx hy h
  obtain ⟨hcheck,hall⟩ := checked M hG x y hx hy r hr
  exact ⟨r,hr,hv.order,hcheck,hall,hv.negative⟩

end Concrete
end BinaryCircle
