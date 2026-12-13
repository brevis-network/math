import DLog.HKZOracle
import DLog.Shortest

/-!
# Existence of exact HKZ reduction

Choose a shortest primitive column, rotate into positive QR coordinates, and
recur on the projected suffix. The two changes of basis on the suffix extend
by the identity on the first coordinate.
-/

noncomputable section

namespace DLog.HKZ

open DLog.Triangular DLog.Segment DLog.Realization Matrix

variable {n : ℕ}

def tailBlock (A : Mat (n + 1)) : Mat n := A.submatrix Fin.succ Fin.succ

theorem tailBlock_positive {A : Mat (n + 1)} (ha : Positive A) :
    Positive (tailBlock A) :=
  ⟨fun {_ _} hij => ha.upper (Fin.succ_lt_succ_iff.mpr hij), fun i => ha.diag i.succ⟩

private theorem back_cast {k d : ℕ} (e : n = k + d) (A : Mat n) (i j : Fin d) :
    back k d (e ▸ A) i j =
      A ((Fin.natAdd k i).cast e.symm) ((Fin.natAdd k j).cast e.symm) := by
  subst n
  rfl

/-- A minimum for the full lattice and the suffix conditions after one
projection give the conditions for all suffixes. -/
private theorem projected_succ {A : Mat (n + 1)} (hm : MinLength A (A 0 0))
    (ht : ProjectedShortest (tailBlock A)) : ProjectedShortest A := by
  intro k d e i hi
  dsimp only
  cases k with
  | zero =>
    have hd : d = n + 1 := by omega
    subst d
    have h : back 0 (n + 1) (e ▸ A) = A := by
      ext j l
      rw [back_cast]
      congr 1 <;> apply Fin.ext <;> simp
    rw [h, show i = 0 from Fin.ext hi]
    exact hm
  | succ k =>
    have en : n = k + d := by omega
    have h : back (k + 1) d (e ▸ A) = back k d (en ▸ tailBlock A) := by
      ext j l
      rw [back_cast, back_cast, tailBlock, submatrix_apply]
      congr 1 <;> apply Fin.ext <;> simp [Nat.succ_add]
    rw [h]
    exact ht k d en i hi

section Extend

variable {R : Type} [Semiring R]

/-- The block diagonal matrix with a scalar 1 and a trailing block. -/
def extend (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  of (vecCons (vecCons 1 0) fun i => vecCons 0 (M i))

private theorem extend_one : extend (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [extend, Matrix.one_apply, eq_comm]

private theorem extend_mul (L M : Matrix (Fin n) (Fin n) R) :
    extend (L * M) = extend L * extend M := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [extend, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem extend_transpose (M : Matrix (Fin n) (Fin n) R) :
    (extend M)ᵀ = extend Mᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

end Extend

theorem extend_isUnit {M : ZMat n} (hm : IsUnit M) : IsUnit (extend M) := by
  obtain ⟨N, hn⟩ := isUnit_iff_exists_inv.mp hm
  exact isUnit_iff_exists_inv.mpr ⟨extend N, by rw [← extend_mul, hn, extend_one]⟩

theorem extend_orthogonal {U : Mat n} (hu : Uᵀ * U = 1) :
    (extend U)ᵀ * extend U = 1 := by
  rw [extend_transpose, ← extend_mul, hu, extend_one]

private theorem cast_extend (M : ZMat n) : castMat (extend M) = extend (castMat M) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [extend, castMat]

theorem rotate_sum {U : Mat n} (hu : Uᵀ * U = 1) (x : V n) :
    (∑ i, ((U *ᵥ x) i) ^ 2) = ∑ i, (x i) ^ 2 := by
  simp only [sq]
  change U *ᵥ x ⬝ᵥ U *ᵥ x = x ⬝ᵥ x
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hu, one_mulVec]

theorem minLength_change {U A : Mat n} {M : ZMat n} {a : ℝ}
    (hu : Uᵀ * U = 1) (hm : IsUnit M) (h : MinLength A a) :
    MinLength (U * (A * castMat M)) a := by
  intro z hz
  have hne : M *ᵥ z ≠ 0 := fun e =>
    hz (mulVec_injective_of_isUnit hm (e.trans (mulVec_zero M).symm))
  have he : (fun i => ((M *ᵥ z) i : ℝ)) = castMat M *ᵥ (fun i => (z i : ℝ)) :=
    funext ((Int.castRingHom ℝ).map_mulVec M z)
  have hp : point (U * (A * castMat M)) z = U *ᵥ point A (M *ᵥ z) := by
    simp only [point, he, ← mulVec_mulVec]
  rw [hp, rotate_sum hu]
  exact h _ hne

/-- Start the reduction by putting a shortest column on the first axis. -/
private theorem first_step {A : Mat (n + 1)} (ha : A.det ≠ 0) :
    ∃ (M : ZMat (n + 1)) (U : Mat (n + 1)), IsUnit M ∧ Uᵀ * U = 1 ∧
      Positive (U * (A * castMat M)) ∧
      MinLength (U * (A * castMat M)) ((U * (A * castMat M)) 0 0) := by
  obtain ⟨M, hdet, hmin⟩ := DLog.Shortest.exists_unimodular ha
  have hm := (isUnit_iff_isUnit_det M).mpr hdet
  have hc : IsUnit (castMat M) := hm.map (Int.castRingHom ℝ).mapMatrix
  have hne : (A * castMat M).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero ha ((isUnit_iff_isUnit_det _).mp hc).ne_zero
  obtain ⟨U, hu, hp⟩ := triangularize hne
  refine ⟨M, U, hm, hu, hp, minLength_change hu hm ?_⟩
  intro z hz
  refine le_trans ?_ (hmin z hz)
  have hsum : (∑ i, ((U * (A * castMat M)) i 0) ^ 2) =
      ∑ i, ((A * castMat M) i 0) ^ 2 :=
    rotate_sum hu ((A * castMat M).col 0)
  have hz' (i : Fin n) : (U * (A * castMat M)) i.succ 0 = 0 := hp.upper (Fin.succ_pos i)
  rw [Fin.sum_univ_succ] at hsum
  simp only [hz', zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero] at hsum
  exact hsum.le

/-- Extending both transformations on a projected suffix leaves the leading
column intact, so the minimum found at the preceding step is preserved. -/
theorem combine {B : Mat (n + 1)} (hb : Positive B) (hmin : MinLength B (B 0 0))
    {M : ZMat n} {U : Mat n} (hm : IsUnit M) (hu : Uᵀ * U = 1)
    (hp : Positive (U * (tailBlock B * castMat M)))
    (hk : ProjectedShortest (U * (tailBlock B * castMat M))) :
    Positive (extend U * (B * castMat (extend M))) ∧
      ProjectedShortest (extend U * (B * castMat (extend M))) := by
  let C := extend U * (B * castMat (extend M))
  have hzero (i : Fin n) : B i.succ 0 = 0 := hb.upper (Fin.succ_pos i)
  have hhead : C 0 0 = B 0 0 := by
    simp only [C, cast_extend, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [extend]
  have hcol (i : Fin n) : C i.succ 0 = 0 := by
    simp only [C, cast_extend, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [extend, hzero]
  have htail : tailBlock C = U * (tailBlock B * castMat M) := by
    ext i j
    simp only [C, cast_extend, tailBlock, submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [extend]
  rw [← htail] at hp hk
  change Positive C ∧ ProjectedShortest C
  refine ⟨⟨?_, ?_⟩, projected_succ ?_ hk⟩
  · intro i j hij
    cases i using Fin.cases with
    | zero => exact (Fin.not_lt_zero j hij).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact hcol i
      | succ j => exact hp.upper (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    cases i using Fin.cases with
    | zero => rw [hhead]; exact hb.diag 0
    | succ i => exact hp.diag i
  · rw [hhead]
    exact minLength_change (extend_orthogonal hu) (extend_isUnit hm) hmin

/-- Every nonsingular real square basis admits an integral unimodular
change of columns and an orthogonal frame giving a positive upper triangular
matrix whose first column in each projected suffix is shortest. -/
theorem exists_reduction : HKZOracle := by
  intro n A ha
  induction n with
  | zero =>
    obtain ⟨U, hu, hp⟩ := triangularize ha
    refine ⟨1, U, isUnit_one, hu, ?_, ?_⟩
    · have hc : castMat (1 : ZMat 0) = 1 := (Int.castRingHom ℝ).mapMatrix.map_one
      rwa [hc, mul_one]
    · intro k d e i
      omega
  | succ n ih =>
    obtain ⟨M, U, hm, hu, hp, hmin⟩ := first_step ha
    obtain ⟨N, W, hn, hw, hq, hk⟩ := ih _ (tailBlock_positive hp).det_pos.ne'
    refine ⟨M * extend N, extend W * U, hm.mul (extend_isUnit hn), ?_, ?_⟩
    · rw [transpose_mul, mul_assoc, ← mul_assoc (extend W)ᵀ, extend_orthogonal hw, one_mul, hu]
    · have hc : castMat (M * extend N) = castMat M * castMat (extend N) := Matrix.map_mul
      rw [hc, ← mul_assoc A, mul_assoc (extend W), ← mul_assoc U]
      exact combine hp hmin hn hw hq hk

end DLog.HKZ
