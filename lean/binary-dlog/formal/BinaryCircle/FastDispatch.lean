import BinaryCircle.Report
import BinaryTwo.TrialSplit

/-!
# Branch selection by bounded trial division

The first branch enumerates the at most seven exponents directly.
Above it, a single scan returns the smooth factors and the retained
order. If the retained order is one, the same factors drive the
two-input binary-power routine. The curve branch is a delayed function
and is used only for a nontrivial retained component.
-/

namespace BinaryCircle

open BinaryHermite (Report)
open BinaryHermite.Square (remaining)
open BinaryTwo
open BinaryTwo.Parameters (q square q_bound_input)

variable {n : ℕ} {G : Type*} [Field G] [DecidableEq G]

namespace FastDispatch

abbrev Parts (n : ℕ) := TrialSplit.Split (2*q (2*n)) (2^n-1)

def parts (n : ℕ) (hn : 4 ≤ n) : Parts n :=
  TrialSplit.split (square (by omega : 2 ≤ n))

theorem parts_eq (hn : 4 ≤ n) :
    (parts n hn).S = BinaryHermite.Square.smooth n (q (2*n)) ∧
      (parts n hn).L = remaining n (q (2*n)) :=
  TrialSplit.split_eq (square (by omega : 2 ≤ n))

/-- This form exposes the computed factors also to the nontrivial branch. -/
def choose (n : ℕ) (x y : G)
    (large : (hn : 4 ≤ n) → (z : Parts n) → 1 < z.L → Option Report) :
    Option Report :=
  if hn : 4 ≤ n then
    let z := parts n hn
    if hl : 1 < z.L then large hn z hl
    else some (ReportCost.ph z.S z.factors x y).1
  else some (Report.tinyReport x y)

/-- The number of divisor tests includes extracting all multiplicities.
The exponent list counts all powers even on a negative smooth answer. -/
theorem cost (hn : 4 ≤ n) (x y : G) :
    let Q := q (2*n)
    let z := parts n hn
    TrialSplit.trialCount n (2*Q) (2*Q-1) (2^n-1) < 2^15*n^2+n ∧
      z.factors.digits < n ∧
      ReportCost.products (ReportCost.ph z.S z.factors x y).2 ≤ 2^18*n^4 := by
  let P := square (by omega : 2 ≤ n)
  have hs := ((parts n hn).S_le P.M_pos).trans_lt (BinaryHecke.Parameters.Good.M_lt n)
  refine ⟨TrialSplit.standard_cost hn,(parts n hn).factors.digits_lt hs,?_⟩
  exact (TrialSplit.smoothReport_cost P x y).trans
    ((Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans
      (ReportCost.quartic hn (q_bound_input hn)))

theorem retain (hn : 4 ≤ n) (z : Parts n) (hl : 1 < z.L) :
    1 < remaining n (q (2*n)) :=
  hl.trans_eq (z.orders (square (by omega : 2 ≤ n))).2

end FastDispatch

/-- Interface-compatible replacement for the original dispatch. -/
def fastDispatch (n : ℕ) (x y : G)
    (large : (hn : 4 ≤ n) → 1 < remaining n (q (2*n)) → Option Report) :
    Option Report :=
  FastDispatch.choose n x y fun hn z hl => large hn (FastDispatch.retain hn z hl)

variable [Fintype G] (hG : Fintype.card G=2^n) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
  (large : (hn : 4 ≤ n) → 1 < remaining n (q (2*n)) → Option Report)
include hG hx hy

/-- Equality holds for any implementation of the large branch. -/
theorem fastDispatch_eq : fastDispatch n x y large = dispatch n x y large := by
  unfold fastDispatch FastDispatch.choose dispatch
  by_cases hn : 4 ≤ n
  · rw [dif_pos hn,dif_pos hn]
    dsimp only
    let P := square (by omega : 2 ≤ n)
    have he := (FastDispatch.parts_eq hn).2
    by_cases hl : 1 < (FastDispatch.parts n hn).L
    · rw [dif_pos hl,dif_pos (hl.trans_eq he)]
    · have h₁ : ¬ 1 < remaining n (q (2*n)) := fun h => hl (h.trans_eq he.symm)
      rw [dif_neg hl,dif_neg h₁]
      have hp : 0 < (FastDispatch.parts n hn).L := he.symm ▸ P.remaining_pos
      have hL : (FastDispatch.parts n hn).L = 1 := by omega
      exact congrArg some (TrialSplit.smoothReport_eq P hL hG x y hx hy)
  · rw [dif_neg hn,dif_neg hn]

theorem fastDispatch_sound
    (sound : ∀ hn hl r, large hn hl = some r → Report.Valid x y r)
    (r : Report) (hr : fastDispatch n x y large = some r) : Report.Valid x y r :=
  dispatch_sound hG x y hx hy large sound r ((fastDispatch_eq hG x y hx hy large).symm.trans hr)

theorem fastDispatch_complete
    (complete : ∀ hn hl, ∃ r, large hn hl = some r ∧ Report.Valid x y r) :
    ∃ r, fastDispatch n x y large = some r ∧ Report.Valid x y r := by
  rw [fastDispatch_eq hG x y hx hy large]
  exact dispatch_complete hG x y hx hy large complete

end BinaryCircle
