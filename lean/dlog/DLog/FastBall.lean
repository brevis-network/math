import DLog.AdaptiveTheta
import DLog.ProductStream
import DLog.PairShellStream

/-!
# Streaming the single-coordinate ball algorithm

Generate the retained window products by a budget-pruned traversal, and
use a single rational pair at each shell node. Lattice preprocessing
and numerical error control are included in the solver's correctness.
-/

namespace DLog.FastBall

open DLog.BallPhase (Task)
open DLog.BallInterpolation (Index)
open DLog.BallWindowWork (dim)
open DLog.AdaptiveTheta (theta)

variable {p : ℕ} (g h : (ZMod p)ˣ)

def raw (T : Task) (j : Index T.N) : ℚ × ℚ :=
  ProductStream.sum T.b (BallWindow.cutoff T) T.L fun q =>
    let a := BallTheta.scale T q
    let z := BallTheta.query theta T j q
    (a * z.1, a * z.2)

theorem raw_eq (T : Task) (j : Index T.N) :
    raw T j = BallTheta.raw theta T j := by
  rw [raw, ProductStream.sum_eq]
  rfl

def sample (T : Task) (j : Index T.N) := BallTheta.roundPair (BallWindow.work T) (raw T j)

def positive : BallFourier.Evaluator :=
  fun T => (PairShellStream.counted T.b (BallTheta.nodeApprox T) (sample T)).1

theorem positive_eq : positive = BallWindowSolve.positive theta := by
  funext T
  have he : sample T = BallTheta.eval theta T := by
    funext j
    rw [sample, raw_eq, BallTheta.eval]
  simp only [positive, PairShellStream.counted_eq, he, BallWindowSolve.positive, BallWindow.evaluator]

def solve := BallFourier.solveBall g h positive

theorem solve_correct [Fact p.Prime] :
    match solve g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  rw [solve, positive_eq]
  exact BallWindowSolve.solveBall_of_correct g h AdaptiveTheta.theta_correct

/-- Uniform allowance per event in the adaptive trace. -/
def operations (A c v : ℕ) : ℕ :=
  BallWindowWork.work g h (BallTrace.counter g (dim p) positive) A c v

open Filter in
theorem main (A c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ),
      ((match solve g h with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
        (operations g h A c v : ℝ) ≤ Real.exp ((2 * Real.sqrt 2 + ε) * Cost.naturalScale p)) := by
  filter_upwards [BallWindowWork.work_eventually A c v hε] with p hp
  intro hprime g h
  let _ : Fact p.Prime := ⟨hprime⟩
  exact ⟨solve_correct g h, hp hprime g h (BallTrace.counter g (dim p) positive)⟩

end DLog.FastBall
