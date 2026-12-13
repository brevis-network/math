import DLog.RationalFrame
import DLog.RationalCenters

/-!
# Rational sphere enumeration for a realized Gaussian product

The rational back substitution uses the same centers and the same order of
orthogonal lengths as the evaluator and the weighted operation count.
-/

namespace DLog.RationalFrame

open Matrix Precision
open RationalGeometry (QCols QV castMatrix)

noncomputable section

variable {m n J : ℕ}

theorem basis_positive (A : QCols m n) (L : Fin (m + n) → ℕ)
    (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) :
    Triangular.Positive (H.U * castMatrix (basis A L p H)) := by
  rw [← basis_eq]
  exact H.triangular

theorem center_eq (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) :
    (fun xs => (RationalCenters.center H.k H.l (basis A L p H)
      (shift b z L c p H) (frequency b z L p H) xs : ℝ)) = (data b z L A c p H).center := by
  have e := RationalCenters.center_eq H.k H.l H.orthogonal (basis_positive A L p H)
    (shift b z L c p H) (frequency b z L p H)
  rw [SplitGeometry.thetaCenter, ← basis_eq, ← shift_eq b z L A c p H, ← frequency_eq b z L A p H] at e
  exact e

theorem axisSq_pos (A : QCols m n) (L : Fin (m + n) → ℕ)
    (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) :
    ∀ q ∈ RationalCenters.axisSq H.k H.l (basis A L p H), 0 < q :=
  RationalCenters.axisSq_pos H.k H.l H.orthogonal (basis_positive A L p H)

theorem axisSq_eq (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) :
    ExactBall.lengths (RationalCenters.axisSq H.k H.l (basis A L p H)) =
      ((data b z L A c p H).right ++ Enumeration.dual (data b z L A c p H).left).reverse := by
  rw [RationalCenters.axisSq_eq H.k H.l H.orthogonal (basis_positive A L p H), ← basis_eq]
  rfl

private theorem map_ball_congr {s t : List ℝ} (he : s = t)
    (center : List ℤ → ℝ) (hs : ∀ x ∈ s, 0 < x) (ht : ∀ x ∈ t, 0 < x) (R : ℝ) :
    (Precision.ball center hs R).map (ExactBall.encode s) =
      (Precision.ball center ht R).map (ExactBall.encode t) := by
  subst t
  rfl

/-- Rational traversal produces the same closed ball, encoded as integer lists. -/
theorem ball_eq (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) {B : ℚ} (hB : 0 ≤ B) :
    ExactBall.rationalBall
      (RationalCenters.center H.k H.l (basis A L p H) (shift b z L c p H) (frequency b z L p H))
      (RationalCenters.axisSq H.k H.l (basis A L p H)) B =
    ((data b z L A c p H).points (Real.sqrt B)).map
      (ExactBall.encode (H.right ++ Enumeration.dual H.left).reverse) := by
  rw [ExactBall.rationalBall_eq _ (axisSq_pos A L p H) hB, center_eq b z L A c p H]
  exact map_ball_congr (axisSq_eq b z L A c p H) _ _ _ _

/-- The integer traversal and the analytic tree charge include exactly
the same internal and terminal nodes. -/
theorem visits_eq (b : ℕ) (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (A : QCols m n) (c : QV n) (p : Box.ProductIndex (m + n) J)
    (H : Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L p)) {B : ℚ} (hB : 0 ≤ B) :
    ExactBall.rationalVisits
      (RationalCenters.center H.k H.l (basis A L p H) (shift b z L c p H) (frequency b z L p H))
      (RationalCenters.axisSq H.k H.l (basis A L p H)) B =
    Enumeration.visits
      (ExactBall.choices (H.center (fun i => (c i : ℝ)) (Box.center b z L p))
        (H.right ++ Enumeration.dual H.left).reverse (Real.sqrt B))
      (H.right ++ Enumeration.dual H.left).reverse [] := by
  rw [ExactBall.rationalVisits_eq _ (axisSq_pos A L p H) hB,
    center_eq b z L A c p H, axisSq_eq b z L A c p H]
  rfl

end

end DLog.RationalFrame
