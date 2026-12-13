import DLog.Segment

/-! # Interface for exact projected shortest-vector reduction -/

namespace DLog.Realization

open Matrix DLog.Triangular DLog.Segment

abbrev ZMat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def castMat {n : ℕ} (M : ZMat n) : Mat n := M.map (Int.castRingHom ℝ)

/-- Each nonsingular real basis admits a unimodular change of columns and an
orthogonal change of frame that put it in positive QR form with every projected
first column shortest. -/
def HKZOracle : Prop :=
  ∀ {n : ℕ} (A : Mat n), A.det ≠ 0 →
    ∃ (M : ZMat n) (U : Mat n), IsUnit M ∧ Uᵀ * U = 1 ∧
      Positive (U * (A * castMat M)) ∧ ProjectedShortest (U * (A * castMat M))

end DLog.Realization
