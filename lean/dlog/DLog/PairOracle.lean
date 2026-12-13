import DLog.PairNode

/-!
# Interface for the rectangular lattice evaluator at paired nodes
-/

namespace DLog.PairOracle

/-- The column count is the rank. The number of rows can be larger. -/
abbrev Oracle := (k d m : ℕ) → Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin d) ℚ →
  (Fin k ⊕ Fin m → ℚ) → (Fin k ⊕ Fin m → ℚ) → ℕ → ℚ × ℚ

/-- Absolute accuracy on all full-column-rank rational lattice inputs. -/
def Correct (O : Oracle) : Prop :=
  ∀ (k d m : ℕ) (F : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin d) ℚ),
    Function.Injective F.mulVec → ∀ (a ξ : Fin k ⊕ Fin m → ℚ) (t : ℕ),
      ‖BallInterpolation.value (O k d m F a ξ t) - PairNode.lattice F a ξ‖ ≤ Precision.eps t

end DLog.PairOracle
