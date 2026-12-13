import DLog.GramData
import DLog.Canonical
import DLog.HKZ

/-!
# Changing a Gram matrix and lifting an integer prefix transformation

The data needed from one local reduction are an integer matrix and the
rational input Gram matrix. The orthogonal frames in this file occur only
in proofs that the rational operations have the required geometric meaning.
-/

namespace DLog.GramMatrix

open Matrix DLog.Realization DLog.Triangular
open DLog.RationalGeometry (QMat castMatrix)
open DLog.SplitGeometry (dualR dualR_positive dualR_lengths dualR_involutive)

variable {n k l : ℕ}

/-- The input of a local call is a Gram matrix of full rank. -/
def Valid (G : QMat n) : Prop :=
  ∃ F : Mat n, F.det ≠ 0 ∧ castMatrix G = Fᵀ * F

open FastMatrix (tabulate tabulate_eq)

/-- Change the column basis by an integer matrix. -/
@[macro_inline] def change (G : QMat n) (M : ZMat n) : QMat n :=
  let N := M.map (Int.castRingHom ℚ)
  tabulate (tabulate (Nᵀ * G) * N)

theorem cast_change (G : QMat n) (M : ZMat n) :
    castMatrix (change G M) = (castMat M)ᵀ * castMatrix G * castMat M := by
  have h : castMatrix (M.map (Int.castRingHom ℚ)) = castMat M := by
    ext i j
    simp [castMatrix, castMat]
  simp only [change, tabulate_eq]
  rw [RationalGeometry.cast_mul, RationalGeometry.cast_mul,
    RationalGeometry.cast_transpose, h]

theorem gram_act {F : Mat n} {G : QMat n} (hg : castMatrix G = Fᵀ * F)
    (T : Canonical.Change n) :
    castMatrix (change G T.M) = (T.act F)ᵀ * T.act F := by
  rw [cast_change, hg, Canonical.Change.act, transpose_mul,
    Matrix.mul_assoc _ T.Uᵀ, ← Matrix.mul_assoc T.Uᵀ, T.orth, Matrix.one_mul, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem triangular_change {F : Mat n} (hf : F.det ≠ 0) {M : ZMat n} (hm : IsUnit M) :
    ∃ T : Canonical.Change n, T.M = M ∧ Positive (T.act F) := by
  have hdet : (castMat M).det ≠ 0 := by
    change (M.map (fun x => (x : ℝ))).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast ((isUnit_iff_isUnit_det M).mp hm).ne_zero
  obtain ⟨U, hu, hp⟩ := triangularize (A := F * castMat M) (by rw [det_mul]; exact mul_ne_zero hf hdet)
  exact ⟨⟨M, U, hm, hu⟩, rfl, hp⟩

theorem Valid.change {G : QMat n} (hg : Valid G) {M : ZMat n} (hm : IsUnit M) :
    Valid (GramMatrix.change G M) := by
  obtain ⟨F, hf, h⟩ := hg
  obtain ⟨T, rfl, hp⟩ := triangular_change hf hm
  exact ⟨T.act F, hp.det_pos.ne', gram_act h T⟩

theorem Valid.child {G : QMat n} (hg : Valid G) {k : ℕ} (hk : k ≤ n) :
    Valid (GramData.dualPrefix G k) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨F, hf, h⟩ := hg
  obtain ⟨U, hu, hp⟩ := triangularize hf
  have ht : castMatrix G = (U * F)ᵀ * (U * F) := by
    rw [h, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul]
  exact ⟨_, (dualR_positive hp.front_pos).det_pos.ne', GramData.dualPrefix_eq G hp ht⟩

/-- On a unimodular input the determinant is its own inverse in ℤ. -/
@[macro_inline] def reverseDual (M : ZMat n) : ZMat n :=
  tabulate ((FastMatrix.integerDet M • FastMatrix.integerAdjugate Mᵀ).submatrix Fin.revPerm Fin.revPerm)

theorem reverseDual_eq (T : Canonical.Change n) :
    reverseDual T.M = T.reverseDual.M := by
  have h : (T.Mᵀ)⁻¹ = T.M.det • T.Mᵀ.adjugate := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, Matrix.mul_adjugate, det_transpose, smul_smul,
      Int.isUnit_mul_self ((isUnit_iff_isUnit_det T.M).mp T.unit), one_smul]
  change reverseDual T.M = ((T.Mᵀ)⁻¹).submatrix Fin.revPerm Fin.revPerm
  rw [h, reverseDual, tabulate_eq, FastMatrix.integerDet_eq, FastMatrix.integerAdjugate_eq]

private def embedded (M : ZMat k) (l : ℕ) (e : n = k+l) : ZMat n := by
  subst n
  exact (fromBlocks M (0 : Matrix (Fin k) (Fin l) ℤ) 0 1).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- An explicit embedding of an integer change on the first k columns. -/
@[macro_inline] def onPrefix (n : ℕ) {k : ℕ} (M : ZMat k) : ZMat n :=
  if _h : k ≤ n then embedded M (n-k) (by omega) else 1

theorem onPrefix_eq (l : ℕ) (M : ZMat k) : onPrefix (k+l) M = Realization.extend l M := by
  rw [onPrefix, dif_pos (Nat.le_add_right _ _)]
  suffices ∀ (m : ℕ) (e : k+l = k+m), embedded M m e = Realization.extend l M from this _ _
  intro m e
  obtain rfl : l = m := Nat.add_left_cancel e
  rfl

end DLog.GramMatrix
