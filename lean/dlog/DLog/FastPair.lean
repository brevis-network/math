import DLog.PairCost
import DLog.AdaptiveTheta
import DLog.SquareTheta

/-!
# The paired discrete logarithm algorithm

The solver takes only the two units of the prime field. It uses projection
to a square lattice of the same rank, LLL, parity-table construction,
closest-vector descent, and normalized theta duplication. The weighted
count is stated separately from any bit-machine interpretation.
-/

namespace DLog.FastPair

open DLog.PairPrimes (dim)

variable {p : ℕ} (g h : (ZMod p)ˣ)

/-- The row count may exceed the rank. No external response table is used. -/
def evaluator : PairOracle.Oracle := SquareTheta.lift AdaptiveTheta.theta

theorem evaluator_correct : PairOracle.Correct evaluator :=
  SquareTheta.correct AdaptiveTheta.theta_correct

def positive : BallFourier.Evaluator := PairShellStream.positive evaluator

def run := BallFourier.run g h (dim p) positive

def solve := PairShellStream.solve g h evaluator

theorem run_answer : (run g h).2 = solve g h := rfl

theorem run_eq [Fact p.Prime] : run g h = BallLift.run g h := by
  rw [run, positive, PairShellStream.positive_eq]
  exact PairShellNode.run_eq (PairShellNode.accurate_of_correct evaluator_correct)

theorem solve_correct [Fact p.Prime] :
    match solve g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  PairShellStream.solve_correct g h evaluator_correct

theorem solve_eq_none_iff [Fact p.Prime] :
    solve g h = none ↔ h ∉ Subgroup.zpowers g := by
  rw [← run_answer, run_eq, ← PairShellReference.run_eq, PairShellReference.run_answer]
  exact PairShellReference.solve_eq_none_iff g h

theorem solve_eq_some_iff [Fact p.Prime] (i : ℕ) :
    solve g h = some i ↔ IsLeast {j : ℕ | g ^ j = h} i := by
  rw [← run_answer, run_eq, ← PairShellReference.run_eq, PairShellReference.run_answer]
  exact PairShellReference.solve_eq_some_iff g h i

/-- Index the calls of every adaptive query, including repeated scans.
The weights include actual parity scans, duplication pairs, both sets of
rational input lengths, the requested precision and internal work precision. -/
def operations (A c v : ℕ) : ℕ :=
  ∑ i, PairCost.price g h positive A c v i

open Filter in
theorem main (A c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ),
      ((match solve g h with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
        (operations g h A c v : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p)) := by
  filter_upwards [PairCost.price_eventually A c v hε] with p hp
  intro hprime g h
  let _ : Fact p.Prime := ⟨hprime⟩
  exact ⟨solve_correct g h, hp hprime g h positive⟩

end DLog.FastPair
