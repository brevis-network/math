import DLog.VoronoiQuery
import DLog.LLLPotential

/-!
# Orthogonal suffixes for the parity-table construction

A rational upper unitriangular column operation recovers the orthogonal
Gram–Schmidt vectors, using Schur complements of the Gram matrix. One
common positive integer clears their denominators. Replacing the first
`i` columns by the original columns at the same scale gives a sequence
of nonsingular integer bases which differ in just one column at each step.
-/

namespace DLog.ParityBasis

open Matrix DLog.Triangular
open DLog.VoronoiDescent (Basis)
open DLog.Realization (castMat)
open DLog.RationalGeometry (QMat castMatrix)
open DLog.FastMatrix (tabulate tabulate_eq)

variable {n : ℕ} {B : Basis n}

/-- Extend the suffix transformation by subtracting its projections onto
the first direction. -/
private def join (u : Vector ℚ n) (M : QMat n) : QMat (n + 1) :=
  of (vecCons (vecCons 1 fun j => -∑ k, u.get k * M k j)
    fun i => vecCons 0 (M i))

private abbrev Entries (K : Type) (n : ℕ) := Vector (Vector K n) n

@[noinline] private def store {K : Type} (M : Matrix (Fin n) (Fin n) K) : Entries K n :=
  Vector.ofFn fun i => Vector.ofFn (M i)

private def read {K : Type} (T : Entries K n) : Matrix (Fin n) (Fin n) K :=
  of fun i j => (T.get i).get j

private theorem read_store {K : Type} (M : Matrix (Fin n) (Fin n) K) :
    read (store M) = M := by
  ext i j
  simp [read, store]

/-- Compute the inverse Gram–Schmidt coefficient matrix by triangular
substitution while returning from the recursion. -/
private def build : {n : ℕ} → QMat n → Entries ℚ n
  | 0, _ => store 1
  | _+1, G =>
    let u := RationalLLL.coefficients G
    let M := build (tabulate (RationalLLL.project G u))
    store (join u (read M))

private def transform (G : QMat n) : QMat n := read (build G)

private theorem transform_succ (G : QMat (n+1)) :
    transform G = join (RationalLLL.coefficients G)
      (transform (RationalLLL.project G (RationalLLL.coefficients G))) := by
  rw [transform, build, tabulate_eq, read_store]
  rfl

private theorem transform_eq {G : QMat n} {R : Mat n}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) :
    R * castMatrix (transform G) = diagonal (fun i => R i i) := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    let u := RationalLLL.coefficients G
    let M := transform (RationalLLL.project G u)
    have ht : Positive (R.submatrix Fin.succ Fin.succ) :=
      ⟨fun {_ _} h => hr.upper (Fin.succ_lt_succ_iff.mpr h), fun i => hr.diag i.succ⟩
    have he := ih ht (RationalLLL.projected_gram hr hg)
    have hc (k : Fin n) : (u.get k : ℝ) = R 0 k.succ / R 0 0 :=
      RationalLLL.coefficients_cast hr hg k
    rw [transform_succ]
    change R * castMatrix (join u M) = _
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [join, castMatrix]
      | succ j =>
        simp only [castMatrix, map_apply, join, of_apply, cons_val_zero, cons_val_succ]
        simp only [Rat.cast_neg, Rat.cast_sum, Rat.cast_mul, hc, mul_neg, Finset.mul_sum,
          ← mul_assoc, mul_div_cancel₀ _ (hr.diag 0).ne']
        simp [(Fin.succ_ne_zero j).symm]
    | succ i =>
      have hz : R i.succ 0 = 0 := hr.upper (Fin.succ_pos i)
      rw [hz, zero_mul, zero_add]
      cases j using Fin.cases with
      | zero => simp [join, castMatrix]
      | succ j =>
        have hs := congrFun (congrFun he i) j
        simpa only [Matrix.mul_apply, diagonal_apply, Fin.succ_inj,
          submatrix_apply, castMatrix, map_apply, join, of_apply, cons_val_succ, M, u] using hs

/-- Rational Gram–Schmidt columns, in the original frame. -/
@[macro_inline] def orthogonalPart (B : Basis n) : QMat n :=
  let C := tabulate (B.map (Int.castRingHom ℚ))
  let G := tabulate (Cᵀ * C)
  tabulate (C * transform G)

theorem orthogonalPart_rotate {U : Mat n} (hu : Uᵀ * U = 1)
    (hp : Positive (U * castMat B)) :
    U * castMatrix (orthogonalPart B) = diagonal (fun i => (U * castMat B) i i) := by
  let C := B.map (Int.castRingHom ℚ)
  have hc : castMatrix C = castMat B := by
    ext i j
    simp [C, castMatrix, castMat]
  have hg : castMatrix (Cᵀ * C) = (U * castMat B)ᵀ * (U * castMat B) := by
    rw [RationalGeometry.cast_mul, RationalGeometry.cast_transpose, hc, transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul]
  simp only [orthogonalPart, tabulate_eq]
  change U * castMatrix (C * transform (Cᵀ * C)) = _
  rw [RationalGeometry.cast_mul, hc, ← Matrix.mul_assoc, transform_eq hp hg]

/-- The same denominator clears the full orthogonal list for every stage. -/
def den (B : Basis n) : ℕ := RationalLLL.denominator (orthogonalPart B)

theorem den_pos (B : Basis n) : 0 < den B := RationalLLL.denominator_pos _

/-- Materialize both sets of scaled columns once. -/
@[noinline] private def prepare (B : Basis n) : Entries ℤ n × Entries ℤ n :=
  let C := orthogonalPart B
  let q := RationalLLL.denominator C
  (store ((q : ℤ) • B), store (Matrix.of fun r j => ((q : ℚ) * C r j).num))

/-- Keep `i` ordinary columns and fill the rest by their orthogonal
Gram–Schmidt vectors, all at the same integral scale. -/
@[macro_inline] def stage (B : Basis n) : ℕ → Basis n :=
  let P := prepare B
  fun i => Matrix.of fun r j => if j.val < i then read P.1 r j else read P.2 r j

private theorem stage_apply (B : Basis n) (i : ℕ) (r j : Fin n) :
    stage B i r j =
      if j.val < i then (den B : ℤ) * B r j else
        ((den B : ℚ) * orthogonalPart B r j).num := by
  simp only [stage, prepare, read_store, den, of_apply, Matrix.smul_apply, smul_eq_mul]

theorem «prefix» (B : Basis n) {i : ℕ} {j : Fin n} (hj : j.val < i) :
    (stage B i).col j = (den B : ℤ) • B.col j := by
  funext r
  simp only [col_apply, Pi.smul_apply, smul_eq_mul, stage_apply, if_pos hj]

theorem agree (B : Basis n) {i j : Fin n} (hj : j ≠ i) :
    (stage B (i.val + 1)).col j = (stage B i.val).col j := by
  funext r
  simp only [col_apply, stage_apply, show j.val < i.val + 1 ↔ j.val < i.val by omega]

theorem stage_end (B : Basis n) : stage B n = (den B : ℤ) • B := by
  ext r j
  exact congrFun («prefix» B j.isLt) r

private theorem cast_entry (B : Basis n) (i : ℕ) (r j : Fin n) :
    castMat (stage B i) r j = (den B : ℝ) *
      (if j.val < i then castMat B r j else castMatrix (orthogonalPart B) r j) := by
  by_cases hj : j.val < i
  · simp [castMat, stage_apply, hj]
  · obtain ⟨a, h⟩ := RationalLLL.denominator_integral (orthogonalPart B) r j
    change (den B : ℚ) * orthogonalPart B r j = (a : ℚ) at h
    have he := congrArg (Rat.cast : ℚ → ℝ) h
    push_cast at he
    simp [castMat, stage_apply, hj, h, castMatrix, he]

/-- In the rotated frame each suffix column becomes a single diagonal entry. -/
noncomputable def padded (R : Mat n) (i : ℕ) : Mat n :=
  of fun r j => if j.val < i then R r j else diagonal (fun k => R k k) r j

theorem stage_rotate {U : Mat n} (hu : Uᵀ * U = 1) (hp : Positive (U * castMat B)) (i : ℕ) :
    U * castMat (stage B i) = (den B : ℝ) • padded (U * castMat B) i := by
  ext r j
  rw [Matrix.smul_apply, smul_eq_mul, padded, of_apply, ← orthogonalPart_rotate hu hp]
  by_cases hj : j.val < i <;>
    simp only [Matrix.mul_apply, cast_entry, hj, if_true, if_false, Finset.mul_sum,
      mul_left_comm _ (den B : ℝ)]

private theorem padded_det {R : Mat n} (hr : Positive R) (i : ℕ) :
    (padded R i).det = R.det := by
  have h : (padded R i).IsUpperTriangular := by
    intro r j h
    change j < r at h
    simp [padded, hr.upper h, h.ne']
  rw [det_of_isUpperTriangular h, det_of_isUpperTriangular hr.upper]
  simp [padded]

private theorem padded_orthogonal {R : Mat n} (hr : Positive R) {i : ℕ} {j k : Fin n}
    (hj : i ≤ j.val) (hne : j ≠ k) : ((padded R i)ᵀ * padded R i) j k = 0 := by
  have hz : padded R i j k = 0 := by
    by_cases hk : k.val < i
    · have hkj : k < j := hk.trans_le hj
      simp [padded, hk, hr.upper hkj]
    · simp [padded, hk, hne]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [transpose_apply]
  by_cases h : r = j
  · rw [h, hz, mul_zero]
  · have he : padded R i r j = 0 := by simp [padded, not_lt.mpr hj, h]
    rw [he, zero_mul]

private theorem real_regular (hb : B.det ≠ 0) : (castMat B).det ≠ 0 := by
  have he : (B.det : ℝ) = (castMat B).det := Int.cast_det B
  rw [← he]
  exact_mod_cast hb

/-- A suffix vector is orthogonal to every other current column. -/
theorem orthogonal (hb : B.det ≠ 0) {i : ℕ} {j k : Fin n}
    (hj : i ≤ j.val) (hne : j ≠ k) :
    (stage B i).col j ⬝ᵥ (stage B i).col k = 0 := by
  obtain ⟨U, hu, hp⟩ := triangularize (real_regular hb)
  let C := castMat (stage B i)
  have he : Cᵀ * C = (U * C)ᵀ * (U * C) := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul]
  apply Int.cast_injective (α := ℝ)
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_zero]
  change (Cᵀ * C) j k = 0
  rw [he, stage_rotate hu hp, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_apply, Matrix.smul_apply, padded_orthogonal hp hj hne, smul_zero, smul_zero]

/-- All stages have exactly the same oriented determinant. -/
theorem det_eq (hb : B.det ≠ 0) (i : ℕ) :
    (stage B i).det = (den B : ℤ) ^ n * B.det := by
  obtain ⟨U, hu, hp⟩ := triangularize (real_regular hb)
  have hU : U.det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hu).ne_zero
  have h := congrArg Matrix.det (stage_rotate hu hp i)
  rw [det_mul, det_smul, Fintype.card_fin, padded_det hp, det_mul] at h
  have he (D : Basis n) : (D.det : ℝ) = (castMat D).det := Int.cast_det D
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, he, he]
  apply mul_left_cancel₀ hU
  rw [h]
  ring

theorem det_ne_zero (hb : B.det ≠ 0) (i : ℕ) : (stage B i).det ≠ 0 := by
  rw [det_eq hb]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (den_pos B).ne')) hb

end DLog.ParityBasis
