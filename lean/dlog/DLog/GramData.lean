import DLog.RationalGeometry
import DLog.Realization

/-!
# Squared Gram–Schmidt lengths and reversed dual prefixes over the rationals

The inputs to the recursion are Gram matrices in the original column order.
Every operation below is over the rationals. The real triangular factor is
used only to prove correctness.
-/

namespace DLog.GramData

open Matrix Triangular RationalGeometry
open SplitGeometry (lengths dualR)

variable {n k l : ℕ}

/-- Leading principal block. The zero fallback makes the function total
on requests outside the available rank. -/
def leading (G : QMat n) (k : ℕ) : QMat k :=
  if hk : k ≤ n then G.submatrix (Fin.castLE hk) (Fin.castLE hk) else 0

/-- Successive ratios of leading principal determinants, first axis first. -/
def squares : {n : ℕ} → QMat n → List ℚ
  | 0, _ => []
  | n + 1, G =>
    let H := leading G n
    squares H ++ [FastMatrix.det G / FastMatrix.det H]

/-- Invert the principal Gram matrix and reverse both indices. -/
@[macro_inline] def dualPrefix (G : QMat n) (k : ℕ) : QMat k :=
  (inverse (leading G k)).submatrix Fin.rev Fin.rev

theorem leading_eq (G : QMat (k + l)) {R : Mat (k + l)}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) :
    castMatrix (leading G k) = (front k l R)ᵀ * front k l R := by
  rw [leading, dif_pos (Nat.le_add_right k l)]
  change front k l (castMatrix G) = _
  rw [hg]
  have h := gram_front (n := k) (m := l) (U := 1) (F := R) (by simp) (by simpa using hr)
  simpa only [prefixGram, Matrix.one_mul] using h

theorem last_ratio (G : QMat (n + 1)) {R : Mat (n + 1)}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) :
    ((G.det / (leading G n).det : ℚ) : ℝ) = R (Fin.last n) (Fin.last n) ^ 2 := by
  have he : R.det = (front n 1 R).det * R (Fin.last n) (Fin.last n) := by
    rw [det_of_isUpperTriangular hr.upper, det_of_isUpperTriangular hr.front_pos.upper,
      Fin.prod_univ_castSucc]
    rfl
  have hn : (front n 1 R).det ≠ 0 := hr.front_pos.det_pos.ne'
  rw [Rat.cast_div, cast_det, cast_det, hg, leading_eq G hr hg, det_mul, det_mul,
    det_transpose, det_transpose, he]
  field_simp

theorem squares_eq (G : QMat n) {R : Mat n}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) :
    (squares G).map (Rat.cast : ℚ → ℝ) = (lengths R).map (fun x => x ^ 2) := by
  induction n with
  | zero => simp [squares, lengths]
  | succ n ih =>
    rw [squares, List.map_append, ih (leading G n) hr.front_pos (leading_eq G hr hg),
      List.map_singleton, FastMatrix.det_eq, FastMatrix.det_eq, last_ratio G hr hg]
    rw [lengths, lengths, List.ofFn_succ', List.concat_eq_append, List.map_append]
    rfl

/-- The Gram of the reversed inverse transpose is the inverse Gram with
rows and columns reversed. -/
theorem dualPrefix_eq (G : QMat (k + l)) {R : Mat (k + l)}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) :
    castMatrix (dualPrefix G k) = (dualR (front k l R))ᵀ * dualR (front k l R) := by
  change (castMatrix (inverse (leading G k))).submatrix Fin.rev Fin.rev = _
  rw [cast_inverse, leading_eq G hr hg, Matrix.mul_inv_rev, dualR, transpose_submatrix,
    transpose_nonsing_inv, transpose_transpose]
  exact (submatrix_mul_equiv _ _ Fin.rev Fin.revPerm Fin.rev).symm

/-- The rational recursion always returns one square per input axis. -/
@[simp] theorem squares_length (G : QMat n) : (squares G).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [squares, ih]

theorem squares_pos (G : QMat n) {R : Mat n}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) : ∀ q ∈ squares G, 0 < q := by
  intro q hq
  have h : (q : ℝ) ∈ (squares G).map (Rat.cast : ℚ → ℝ) := List.mem_map_of_mem hq
  rw [squares_eq G hr hg] at h
  obtain ⟨x, hx, he⟩ := List.mem_map.mp h
  have hp : 0 < (q : ℝ) := he ▸ pow_pos (Segment.lengths_pos hr x hx) 2
  exact_mod_cast hp

/-- A valid prefix is exactly the active rank of the geometric recursion. -/
theorem dualPrefix_rank {R : Mat n} (hr : Positive R) (hk : k ≤ n) :
    (Realization.dualPrefix hr k).rank = k := by
  rw [Realization.dualPrefix, dif_pos hk]

theorem dualPrefix_state_heq (G : QMat n) {R : Mat n}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) (hk : k ≤ n) :
    HEq (castMatrix (dualPrefix G k))
      ((Realization.dualPrefix hr k).basisᵀ * (Realization.dualPrefix hr k).basis) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Realization.dualPrefix_split]
  exact heq_of_eq (dualPrefix_eq G hr hg)

/-- The actual Gram matrix of the state used by `Realization.procedure`.
The cast changes only its dimension proof. -/
theorem dualPrefix_state_eq (G : QMat n) {R : Mat n}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) (hk : k ≤ n) :
    castMatrix (dualPrefix G k) =
      cast (congrArg Mat (dualPrefix_rank hr hk))
        ((Realization.dualPrefix hr k).basisᵀ * (Realization.dualPrefix hr k).basis) := by
  apply eq_of_heq
  exact (dualPrefix_state_heq G hr hg hk).trans (cast_heq _ _).symm

end DLog.GramData
