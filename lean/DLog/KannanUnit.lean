import DLog.Kannan

/-!
# Unimodularity of each rational Kannan proposal

The algebraic invariant holds independently of the local fuel bound
or any positive-definiteness assumption on the input Gram matrix.
-/

namespace DLog.Kannan

open Matrix
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (change)
open DLog.FastMatrix (tabulate)

variable {n : ℕ}

theorem onTail_unit {M : ZMat n} (h : IsUnit M) : IsUnit (onTail M) := by
  have hz (i : Fin (n+1)) (hi : i ≠ 0) : onTail M i 0 = 0 := by
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => rfl
  have hs : (onTail M).submatrix Fin.succ Fin.succ = M := by ext i j; rfl
  rw [isUnit_iff_isUnit_det, Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · rw [Fin.succAbove_zero, hs]
    simpa [onTail] using (isUnit_iff_isUnit_det _).mp h
  · intro i _ hi
    rw [hz i hi, mul_zero, zero_mul]
  · simp

theorem onPrefix_unit {k n : ℕ} {M : ZMat k} (h : IsUnit M) (hn : k ≤ n) :
    IsUnit (GramMatrix.onPrefix n M) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [GramMatrix.onPrefix_eq]
  exact Realization.extend_unit h _

theorem tailStep_unit {red : QMat n → Step n} (hr : ∀ G, IsUnit (red G).matrix)
    (G : QMat (n+1)) {x : Step (n+1)} (hx : IsUnit x.matrix) :
    IsUnit (tailStep red G x).matrix := by
  simp only [tailStep, save_matrix, FastMatrix.tabulate_eq]
  exact (hx.mul (onTail_unit (hr _))).mul (RationalLLL.sizeReduce_isUnit _)

theorem improve_unit {red : QMat (n+2) → Step (n+2)} (hr : ∀ G, IsUnit (red G).matrix)
    (G : QMat (n+3)) (fuel : ℕ) {x : Step (n+3)} (hx : IsUnit x.matrix) :
    IsUnit (improve red G fuel x).matrix := by
  induction fuel generalizing x with
  | zero => exact hx
  | succ fuel ih =>
    have hy := tailStep_unit hr G hx
    rw [improve]
    dsimp only
    split
    · exact hy
    · apply ih
      rw [save_matrix]
      exact hy.mul (onPrefix_unit (RationalLLL.gauss_isUnit _) (by omega))

theorem finish_unit {red : QMat (n+2) → Step (n+2)} (hr : ∀ G, IsUnit (red G).matrix)
    (G : QMat (n+3)) {x : Step (n+3)} (hx : IsUnit x.matrix) :
    IsUnit (finish red G x).matrix := by
  simp only [finish]
  split
  · exact hx
  · apply tailStep_unit hr
    rw [save_matrix]
    simp only [FastMatrix.tabulate_eq]
    exact (hx.mul (PrimitiveColumn.extend_unit _)).mul (RationalLLL.lll_isUnit _)

theorem reduce_unit (n : ℕ) (G : QMat n) : IsUnit (reduce n G).matrix := by
  match n with
  | 0 => rw [reduce, save_matrix]; exact isUnit_one
  | 1 => rw [reduce, save_matrix]; exact isUnit_one
  | 2 => rw [reduce, save_matrix]; exact RationalLLL.gauss_isUnit _
  | m+3 =>
    have h := reduce_unit (m+2)
    rw [reduce]
    apply finish_unit h
    apply improve_unit h
    rw [save_matrix]
    exact RationalLLL.lll_isUnit _
termination_by n

theorem proposal_unit (n : ℕ) (G : QMat n) : IsUnit (GramLoop.readTable (proposal n G)) := reduce_unit n G

theorem proposal_det (n : ℕ) (G : QMat n) : |(GramLoop.readTable (proposal n G)).det| = 1 :=
  Int.isUnit_iff_abs_eq.mp ((isUnit_iff_isUnit_det _).mp (proposal_unit n G))

end DLog.Kannan
