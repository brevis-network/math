import DLog.PairTensor
import DLog.PairCombine
import DLog.PairBridge

/-!
# The paired signed windows on the actual digit box

Each group of the paired algorithm is a tuple of signed axis choices.
Absolute convergence permits the finite group expansion to pass through
the lattice sum. The resulting product is the one controlled by the
coordinatewise error estimate.
-/

noncomputable section

namespace DLog.PairBox

open Finset Real DLog.AnalyticSums
open DLog.BallPhase (Task)
open DLog.PairBridge (PairedTask)
open DLog.PairCombine (Window character character_norm exactWindows)
open DLog.PairProducts (Axis GroupIndex)
open DLog.Precision (eps)

variable {p : ℕ} {T : Task}

/-- The paper's half-integer endpoints and dyadic widths on every axis.
The right-end sign contributes a factor `-1` to the whole group. -/
def windows (T : Task) (g : GroupIndex T.b T.L) : Window T.d where
  width i := PairInterval.width (g i)
  center i := PairInterval.center (T.z i) (g i)
  fine i := (g i).isSome
  sign := ∏ i, PairInterval.sign (g i)

theorem dimensions (hn : 1024 ≤ Nat.clog 2 p) (ht : PairedTask p T) : T.d ≤ T.b := by
  rw [ht.digits]
  exact (PairLimit.digits_bounds (by omega : 9 ≤ Nat.clog 2 p)).2.trans ht.bits_lower

theorem even (ht : PairedTask p T) : Even T.d := by
  rw [ht.digits]
  exact PairLimit.digits_even _

theorem widths_of_bound (ht : T.Valid)
    (hl : ∀ i, T.L i ≤ (2 : ℕ) ^ (T.b ⌈/⌉ T.d))
    (g : GroupIndex T.b T.L) (i : Fin T.d) :
    0 < (windows T g).width i ∧ (windows T g).width i ≤ side T.b T.d := by
  refine ⟨PairInterval.width_pos (ht.lengths i) (g i),
    (PairInterval.width_bounds (ht.lengths i) (g i)).2.trans ?_⟩
  unfold side
  exact_mod_cast hl i

theorem widths (hn : 1024 ≤ Nat.clog 2 p) (ht : PairedTask p T)
    (g : GroupIndex T.b T.L) (i : Fin T.d) :
    0 < (windows T g).width i ∧ (windows T g).width i ≤ side T.b T.d := by
  refine widths_of_bound ht.valid (fun j => (ht.sides j).trans ?_) g i
  rw [ht.digits, PairPrimes.baseY, FiniteField.radix]
  have hd : 0 < PairPrimes.dim p :=
    lt_of_lt_of_le (by decide : 0 < 2) (PairLimit.digits_bounds (by omega : 9 ≤ Nat.clog 2 p)).1
  apply Nat.pow_le_pow_right (by decide)
  exact (ceilDiv_le_iff_le_mul hd).mpr
    (ht.bits_lower.trans ((ceilDiv_le_iff_le_mul hd).mp le_rfl))

theorem sign_norm (T : Task) (g : GroupIndex T.b T.L) : ‖(windows T g).sign‖ = 1 := by
  simp [windows, norm_prod, PairInterval.sign_norm]

theorem signs (T : Task) (g : GroupIndex T.b T.L) : ‖(windows T g).sign‖ ≤ 1 :=
  (sign_norm T g).le

private def coeff (T : Task) (g : GroupIndex T.b T.L) (x : Lattice T.k) (y : Lattice T.d) : ℂ :=
  windowCoeff (windows T g).width (windows T g).center (windows T g).fine (character T) x y

/-- Each signed term admits an absolutely convergent sum over all integer
digits, even before the terms at distinct levels cancel. -/
theorem window_summable (ht : T.Valid) (g : GroupIndex T.b T.L) (x : Lattice T.k) :
    Summable (fun y => ‖windowCoeff (windows T g).width (windows T g).center
      (windows T g).fine (character T) x y‖) := by
  have h := gaussian_summable
    (T := (windows T g).width) (fun i => PairInterval.width_pos (ht.lengths i) (g i))
    (windows T g).center (by norm_num : (0 : ℝ) < 8)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun y => windowCoeff_bound _ _ _ (character_norm T x y).le) (h.mul_left (exp (π * T.d)))

private theorem expand (ht : T.Valid) (x : Lattice T.k) (y : Lattice T.d) :
    ∑ g, (windows T g).sign * coeff T g x y =
      character T x y * PairTensor.weight T.b T.z T.L y := by
  let f := fun (i : Fin T.d) (u : Axis T.b (T.L i)) => PairInterval.signed (T.z i) (y i) u
  have hw : PairTensor.weight T.b T.z T.L y =
      ∑ g : GroupIndex T.b T.L, ∏ i, f i (g i) := by
    rw [← Fintype.prod_sum f]
    exact prod_congr rfl fun i _ => (PairInterval.signed_sum _ _ _ (ht.lengths i)).symm
  rw [hw, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  simp only [coeff, windows, windowCoeff, coord, f, PairInterval.signed, prod_mul_distrib]
  ring

/-- Reassemble the signed windows on the full lattice before estimating
the difference from the digit box. -/
theorem exactWindows_eq (ht : T.Valid) :
    exactWindows (IntegerBall.ball T.k T.N) (character T) univ (windows T) =
      ∑ x ∈ IntegerBall.ball T.k T.N, ∑' y, character T x y * PairTensor.weight T.b T.z T.L y := by
  simp only [exactWindows, PairCombine.undamped, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hs (g : GroupIndex T.b T.L) (_ : g ∈ univ) :
      Summable (fun y => (windows T g).sign * coeff T g x y) :=
    (window_summable ht g x).of_norm.mul_left _
  simp_rw [← tsum_mul_left]
  exact (Summable.tsum_finsetSum hs).symm.trans (tsum_congr (expand ht x))

/-- The substitution error for the entire integer ball, using the actual
side lengths, the actual ball cardinality and the original bilinear phase. -/
theorem windows_error (ht : T.Valid) (hd : T.d ≤ T.b) :
    ‖T.target - exactWindows (IntegerBall.ball T.k T.N) (character T) univ (windows T)‖ ≤
      eps (26 * T.b) := by
  rw [PairCombine.task_target, BallPhase.Task.filterBox_eq, exactWindows_eq ht, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (fun x _ =>
    (PairTensor.phase_error T.b T.z ht.lengths (character T x)
      (fun y => (character_norm T x y).le)).2)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  apply PairTensor.budget ht.lattice hd
  rw [← T.volume]
  exact ht.box

theorem paired_windows_error (hn : 1024 ≤ Nat.clog 2 p) (ht : PairedTask p T) :
    ‖T.target - exactWindows (IntegerBall.ball T.k T.N) (character T) univ (windows T)‖ ≤
      eps (26 * T.b) :=
  windows_error ht.valid (dimensions hn ht)

end DLog.PairBox
