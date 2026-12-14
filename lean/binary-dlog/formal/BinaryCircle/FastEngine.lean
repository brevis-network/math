import BinaryCircle.Engine
import BinaryCircle.FastDispatch
import BinaryTwo.PreparedCost

/-!
# Bounded trial selection and binary powering for the public solver

The interface for the auxiliary construction is unchanged. Trial
division selects the branch and supplies the factors on the smooth
branch. On the curve branch the verifier and the two target calculations
use bounded binary field powers. The auxiliary cost schedule excludes
the construction of the table and of the field and curve presentations.
-/

namespace BinaryCircle

open BinaryHermite (Report)
open BinaryTwo.Parameters (q square size_input)
open BinaryTwo.PreparedCost (Work Within)

variable {G : Type*} [Field G] {n : ℕ}

namespace Auxiliary

variable (A : Auxiliary n G) (hn : 4 ≤ n) (x y : G)

/-- Use the measured binary-power implementation on the selected curve. -/
def fastRun : Option Report × Work :=
  BinaryTwo.PreparedCost.run (size_input hn) (square (by omega : 2 ≤ n))
    A.enc A.basis A.small A.labels (fun B => (A.circles B).table) (A.inject x) (A.inject y)

/-- The ambient field is only given a finite enumeration inside the
proof of agreement, never in the computation. -/
theorem fastRun_spec :
    (A.fastRun hn x y).1 = A.run hn x y ∧ Within n (A.fastRun hn x y).2 := by
  let P := square (by omega : 2 ≤ n)
  have : Finite A.ambient :=
    Nat.finite_of_card_ne_zero (A.card.symm ▸ (pow_pos P.q_pos _).ne')
  let _ : Fintype A.ambient := Fintype.ofFinite _
  have hK : Fintype.card A.ambient = (q (2*n))^(2*n) := Nat.card_eq_fintype_card.symm.trans A.card
  exact BinaryTwo.PreparedCost.standard (A.inject x) (A.inject y) hn A.enc A.basis
    A.small A.labels (fun B => (A.circles B).table) hK

end Auxiliary

namespace FastEngine

variable [DecidableEq G]

/-- The same delayed auxiliary input and the same report as the
original solver, with the trial and powering implementations selected. -/
def solve (n : ℕ) (build : Build n G) (x y : G) : Option Report :=
  fastDispatch n x y (fun hn hl => ((build hn hl).fastRun hn x y).1)

variable [Fintype G] (build : Build n G) (hG : Fintype.card G=2^n)
  (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)

include hG hx hy

theorem solve_eq : solve n build x y = BinaryCircle.solve n build x y := by
  rw [solve,fastDispatch_eq hG x y hx hy,BinaryCircle.solve]
  exact congrArg (dispatch n x y) (funext fun hn => funext fun hl =>
    ((build hn hl).fastRun_spec hn x y).1)

/-- An arbitrary construction cannot cause an incorrect accepted report. -/
theorem sound (r : Report) (hr : solve n build x y = some r) :
    Report.Valid x y r :=
  BinaryCircle.sound build hG x y hx hy r ((solve_eq build hG x y hx hy).symm.trans hr)

/-- A justified construction makes the rejection branch impossible. -/
theorem complete (valid : ∀ hn hl, (build hn hl).Valid hn) :
    ∃ r, solve n build x y = some r ∧ Report.Valid x y r := by
  rw [solve_eq build hG x y hx hy]
  exact BinaryCircle.complete build hG x y hx hy valid

/-- With nonfailure, validity characterizes exactly one possible output. -/
theorem result_iff (valid : ∀ hn hl, (build hn hl).Valid hn) (r : Report) :
    solve n build x y = some r ↔ Report.Valid x y r := by
  refine ⟨sound build hG x y hx hy r,?_⟩
  intro hr
  obtain ⟨t,ht,hv⟩ := complete build hG x y hx hy valid
  rw [ht,hv.unique hr]

end FastEngine
end BinaryCircle
