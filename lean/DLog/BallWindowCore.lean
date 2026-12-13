import DLog.BallFourier
import DLog.ShellCount
import DLog.BallInterpolation
import DLog.Expansion

/-!
# The common window and samples for a signed-ball phase task

Only the filter coordinates receive the sparse Gaussian window. Its coefficients
are independent of the node used to weight the outer integer shells.
-/

namespace DLog.BallWindow

open Finset
open DLog.BallPhase (Task)

/-- Numerical bounds in addition to the exact input specification. -/
structure Good (T : Task) : Prop extends Task.Valid T where
  bits4 : 4 ≤ T.b
  dim_le : T.k ≤ T.b
  digits_le : T.d ≤ T.b

variable (T : Task)

/-- The final ladder level, with a strictly excessive precision. -/
def cutoff : ℕ := Nat.clog 2 (T.b + 1)

/-- Least positive integer shift satisfying the shell-tail inequality. -/
def shift : ℕ := Nat.sqrt ((BallInterpolation.tailBits T.N T.b - 1) / 3) + 1

/-- Number of bits for both the node and its function value. -/
def work : ℕ := BallInterpolation.workBits T.N (shift T) T.b

theorem shift_pos : 0 < shift T := Nat.succ_pos _

theorem shift_le_iff (s : ℕ) :
    shift T ≤ s ↔ BallInterpolation.tailBits T.N T.b ≤ 3 * s ^ 2 := by
  rw [shift, Nat.add_one_le_iff, Nat.sqrt_lt', Nat.div_lt_iff_lt_mul (by decide : 0 < 3)]
  have hp : 0 < BallInterpolation.tailBits T.N T.b := by unfold BallInterpolation.tailBits; omega
  omega

theorem shift_sufficient : BallInterpolation.tailBits T.N T.b ≤ 3 * shift T ^ 2 :=
  (shift_le_iff T _).mp le_rfl

theorem shift_le : shift T ≤ T.N + 4 * T.b + 1 :=
  (shift_le_iff T _).mpr (BallInterpolation.linear_shift_suffices _ _)

theorem work_pos : 0 < work T := by unfold work BallInterpolation.workBits; omega

theorem work_le : work T ≤ 64 * (T.N + T.b + 1) * (shift T + T.N) ^ 2 :=
  BallInterpolation.workBits_le _ _ (shift_pos T)

theorem Good.volume {T : Task} (h : Good T) : ∏ j, T.L j ≤ 2 ^ T.b :=
  T.volume ▸ h.box

theorem Good.maxLength {T : Task} (h : Good T) (i : Fin T.d) : T.L i ≤ 2 ^ T.b := by
  exact (Finset.single_le_prod' (f := T.L) (fun j _ => h.lengths j) (mem_univ i)).trans h.volume

theorem Good.cutoff_pos {T : Task} (h : Good T) : 0 < cutoff T :=
  Nat.clog_pos (by decide) (by have := h.bits4; omega)

theorem Good.cutoff_gt {T : Task} (h : Good T) :
    64 * T.b < 2 ^ cutoff T * Box.basePrecision T.b := by
  have he := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) (T.b + 1))
    (Box.precision_pos h.bits4)
  unfold cutoff
  omega

noncomputable section

def phase (x : Fin T.k → ℤ) (y : Fin T.d → ℤ) : ℂ :=
  WindowTheta.phase (T.A.map (Rat.cast : ℚ → ℝ)) (fun j => (T.c j : ℝ)) (Fin.append x y)

@[simp] theorem phase_norm (x : Fin T.k → ℤ) (y : Fin T.d → ℤ) : ‖phase T x y‖ = 1 :=
  WindowTheta.phase_norm _ _ _

def window : (Fin T.d → ℤ) → ℂ := Box.weight T.b (cutoff T) T.z T.L

def slice (x : Fin T.k → ℤ) : ℂ := ∑' y, phase T x y * window T y

def coeff (s : ℕ) : ℂ := ∑ x ∈ ShellCount.shell T.k s, slice T x

def sample (j : BallInterpolation.Index T.N) : ℂ :=
  BallInterpolation.series (coeff T) (BallInterpolation.node T.N (shift T) j)

theorem slice_summable (hL : ∀ i, 0 < T.L i) (x : Fin T.k → ℤ) :
    Summable (fun y => ‖phase T x y * window T y‖) :=
  Box.phase_weight_summable T.b (cutoff T) T.z T.L hL (phase T x)
    (fun y => (phase_norm T x y).le)

end
end DLog.BallWindow
