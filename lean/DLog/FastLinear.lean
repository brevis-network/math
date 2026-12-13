import DLog.LinearShellTheta
import DLog.FastPair

/-!
# The linear-precision shell variant

The lattice output is rounded once to obtain integer numerators. Together
with the integer interpolation this gives a third complete ball solver.
-/

namespace DLog.FastLinear

open DLog.LinearShellTheta (Evaluator ThetaSpec)
open DLog.LinearShell (decodePair)
open DLog.Precision (eps)
open DLog.RationalInput (value)

def nums (p : ℕ) (z : ℚ × ℚ) : ℤ × ℤ :=
  (round (z.1 * 2 ^ p), round (z.2 * 2 ^ p))

theorem decode_eq (p : ℕ) (z : ℚ × ℚ) :
    decodePair p (nums p z) = value (DuplicationTable.roundPair p z) := by
  apply Complex.ext <;> simp [decodePair, nums, LinearShell.decode, value,
    DuplicationTable.roundPair, DuplicationTable.grid]

def evaluator : Evaluator := fun k d F a ξ t =>
  nums t (FastPair.evaluator k d d F a ξ t)

theorem correct : ThetaSpec evaluator := by
  intro k d F a ξ t hf
  let z := FastPair.evaluator k d d F a ξ t
  have hi := Matrix.mulVec_injective_of_det_ne_zero hf.ne'
  have he : ‖value z - PairNode.lattice F a ξ‖ ≤ eps t :=
    FastPair.evaluator_correct k d d F hi a ξ t
  have hr := DuplicationTable.roundPair_error t z
  rw [norm_sub_rev] at hr
  rw [evaluator, decode_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (value z) _).trans ((add_le_add hr he).trans ?_)
  change 3 / 4 * eps t + eps t ≤ 2 * eps t
  linarith [Precision.eps_pos t]

variable {p : ℕ} (g h : (ZMod p)ˣ)

def solve := BallFourier.solveBall g h (LinearShell.evaluator (LinearShellTheta.sampler evaluator))

theorem solve_correct [Fact p.Prime] :
    match solve g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  LinearShellTheta.solveBall_correct (LinearShellTheta.accurate_of_thetaSpec correct)

end DLog.FastLinear
