import BinaryCircle.Prepared
import BinaryCircle.Reindex

/-!
# Public computation over an arbitrary binary input field

Only the large retained branch requests auxiliary presentations. Its
inputs are explicit field operations, label maps, a trace coordinate
system, the input embedding and the finite circle coefficients for a
prepared curve. The operation returning those coefficients is a
parameter of this reduction. Theorems below separate this input
from the hypotheses used to establish nonfailure.
-/

namespace BinaryCircle

open BinaryHecke BinaryKummer BinaryHermite
open BinaryTwo.PreparedLog (Bundle Table)
open BinaryTwo.Parameters (q s size_input)
open Square (remaining)

variable {n a d Q : ℕ} {E K J G : Type*} [AddCommGroup E] [Field K]
  {D : Elliptic.Data Q d E K}

/-- A plan can be justified using geometric point labels, with a
change of labels to the actual finite calculation. -/
inductive Layout.Presentation [Fintype J] (A : Layout n D J) (P : Square n a Q d) : Prop
  | original (h : A.Justified P) : Layout.Presentation A P
  | transport {T Γ X I : Type} [AddCommGroup T] [AddCommGroup Γ]
      [Fintype T] [Fintype Γ] [DecidableEq Γ] [Fintype X]
      (C : Plan n D T Γ X I)
      (e : Reindex A.plan.data C.data)
      (hm : C.map = e.scalar ∘ A.plan.map)
      (cover : A.plan.Covers)
      (ev : 1 < remaining n Q → Nonempty (C.GeometryInput P)) :
      Layout.Presentation A P

theorem Layout.Presentation.obligations [Fintype J]
    {A : Layout n D J} {P : Square n a Q d} (h : A.Presentation P) :
    A.plan.Covers ∧ A.plan.Relations := by
  cases h with
  | original h₀ => exact ⟨h₀.1,Plan.relations h₀.2⟩
  | transport _ e hm cover ev =>
    exact ⟨cover,(Plan.relations ev).reindex e hm⟩

/-- The large field need not be enumerated. Its cardinality is used
only in proofs. The two enumerated fields have sizes q and q². -/
structure Auxiliary (n : ℕ) (G : Type*) [Field G] where
  base : Type
  quadratic : Type
  ambient : Type
  [bField : Field base]
  [jField : Field quadratic]
  [kField : Field ambient]
  [bChar : CharP base 2]
  [kChar : CharP ambient 2]
  [bFinite : Fintype base]
  [jFinite : Fintype quadratic]
  [bDecide : DecidableEq base]
  [jDecide : DecidableEq quadratic]
  [kDecide : DecidableEq ambient]
  [algebra : Algebra base ambient]
  enc : base ≃ Fin (q (2*n))
  labels : quadratic ≃ Fin ((q (2*n))^2)
  small : quadratic →+* ambient
  inject : G →+* ambient
  card : Nat.card ambient = (q (2*n))^(2*n)
  basis : BinaryRoots.Coordinates ambient ((q (2*n)).log2*(2*n))
  circles : (B : Bundle base ambient (s (2*n)) (2*n)) → Layout n B.D quadratic

attribute [instance] Auxiliary.bField Auxiliary.jField Auxiliary.kField Auxiliary.bChar
  Auxiliary.kChar Auxiliary.bFinite Auxiliary.jFinite Auxiliary.bDecide Auxiliary.jDecide
  Auxiliary.kDecide Auxiliary.algebra

namespace Auxiliary

variable [Field G] (A : Auxiliary n G)

/-- Geometry is required only on the selected branch of curve search. -/
def Valid (hn : 4 ≤ n) : Prop :=
  let P := BinaryTwo.Parameters.square (show 2 ≤ n from le_trans (by decide : 2 ≤ 4) hn)
  Model.RealizesCyclicTraces A.base ∧
    ∀ B, BinaryTwo.prepareCurve A.enc A.basis (BinaryTwo.PreparedLog.large P) = some B →
      (A.circles B).Presentation P

/-- The solver receives no element of Valid or of a projected
logarithm structure. -/
def run (hn : 4 ≤ n) (x y : G) : Option Report :=
  Prepared.run (size_input hn) (BinaryTwo.Parameters.square (by omega : 2 ≤ n))
    A.enc A.basis A.small A.labels A.circles (A.inject x) (A.inject y)

variable (hn : 4 ≤ n) [Fintype G] (hG : Fintype.card G = 2^n) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
include hG hx hy

/-- An arbitrary set of finite circle rows is safe to use if its
output passes the explicit verification in the computation. -/
theorem sound (r : Report) (hr : A.run hn x y = some r) : Report.Valid x y r := by
  let P := BinaryTwo.Parameters.square (by omega : 2 ≤ n)
  have : Finite A.ambient :=
    Nat.finite_of_card_ne_zero (A.card.symm ▸ (pow_pos P.q_pos _).ne')
  let _ : Fintype A.ambient := Fintype.ofFinite _
  have hK : Fintype.card A.ambient = (q (2*n))^(2*n) := Nat.card_eq_fintype_card.symm.trans A.card
  exact Prepared.sound (size_input hn) P A.enc A.basis A.small A.labels A.circles
    hK hG A.inject x y hx hy r hr

theorem complete (h : A.Valid hn) :
    ∃ r, A.run hn x y = some r ∧ Report.Valid x y r := by
  let P := BinaryTwo.Parameters.square (by omega : 2 ≤ n)
  have : Finite A.ambient :=
    Nat.finite_of_card_ne_zero (A.card.symm ▸ (pow_pos P.q_pos _).ne')
  let _ : Fintype A.ambient := Fintype.ofFinite _
  have hK : Fintype.card A.ambient = (q (2*n))^(2*n) := Nat.card_eq_fintype_card.symm.trans A.card
  apply BinaryTwo.PreparedLog.report_complete (size_input hn) P A.enc A.basis A.small
    A.labels (fun B => (A.circles B).table) hK hG A.inject x y hx hy h.1
  intro B hb
  obtain ⟨cover,rel⟩ := (h.2 B hb).obligations
  obtain ⟨W⟩ := P.projection_exists hK
  exact ⟨W,(A.circles B).plan.relative (BinaryTwo.decoder (size_input hn)) P
    (algebraMap A.base A.ambient) A.small A.enc A.labels hK B.hA B.hC B.model B.hmk
    cover rel W⟩

end Auxiliary

variable [Field G] [DecidableEq G]

/-- The auxiliary data are not needed when the degree is tiny or
all prime divisors lie below the trial bound. -/
abbrev Build (n : ℕ) (G : Type*) [Field G] :=
  4 ≤ n → 1 < remaining n (q (2*n)) → Auxiliary n G

def solve (n : ℕ) (build : Build n G) (x y : G) : Option Report :=
  dispatch n x y (fun hn hl => (build hn hl).run hn x y)

variable [Fintype G] (build : Build n G) (hG : Fintype.card G=2^n)
  (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)

include hG hx hy

/-- The full triage, including the small-degree and smooth branches.
There is no assumption about geometric identities or search success. -/
theorem sound (r : Report) (hr : solve n build x y = some r) :
    Report.Valid x y r :=
  dispatch_sound hG x y hx hy (fun hn hl => (build hn hl).run hn x y)
    (fun hn hl => (build hn hl).sound hn hG x y hx hy) r hr

/-- This implication lists the external model and geometric requirements
for the branch that uses the elliptic curve. -/
theorem complete (valid : ∀ hn hl, (build hn hl).Valid hn) :
    ∃ r, solve n build x y = some r ∧ Report.Valid x y r :=
  dispatch_complete hG x y hx hy (fun hn hl => (build hn hl).run hn x y)
    (fun hn hl => (build hn hl).complete hn hG x y hx hy (valid hn hl))

end BinaryCircle
