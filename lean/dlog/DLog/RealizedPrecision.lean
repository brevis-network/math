import DLog.ThetaPrecision
import DLog.Canonical

/-!
# From a realization of the reduction trace to the box approximation

Each active product uses the trace generated from its original block basis.
The split, both matrices and the count of reduction steps are read directly
from that trace. The output interprets the two accumulated integers with the
common power-of-two denominator.
-/

namespace DLog.Precision

open Matrix Finset Triangular Realization

noncomputable section

variable {b J m n B : ℕ}

/-- Transport the reordering along the dimension equality returned by the split. -/
theorem cast_basis {d d' : ℕ} (h : d = d') (r : Fin d ≃ Fin m ⊕ Fin n)
    (F : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    cast (congrArg Mat h) (F.submatrix r r) =
      F.submatrix ((finCongr h.symm).trans r) ((finCongr h.symm).trans r) := by
  cases h
  rfl

/-- Transport the matrix identities along the split dimension. The two
matrices, initial state and reduction trace are the ones in `T`. -/
def frameOfTrace {A : Matrix (Fin m) (Fin n) ℝ} {W : Fin (m + n) → ℝ}
    (r : Fin (m + n) ≃ Fin m ⊕ Fin n)
    (T : Canonical.TraceData ((WindowTheta.basis A W).submatrix r r)) : Frame.{0} A W where
  k := T.k
  l := T.l
  order := (finCongr T.e.symm).trans r
  M := T.M
  unimodular := T.unimodular
  U := T.U
  orthogonal := T.orthogonal
  triangular := by
    have ht := T.triangular
    rw [cast_basis T.e r] at ht
    exact ht
  space := Canonical.State
  reduction := T.G
  input := T.a
  steps := T.steps
  run := by
    have hr := T.run
    rw [cast_basis T.e r] at hr
    exact hr

theorem frameOfTrace_sizeReduced {A : Matrix (Fin m) (Fin n) ℝ} {W : Fin (m + n) → ℝ}
    (r : Fin (m + n) ≃ Fin m ⊕ Fin n)
    (T : Canonical.TraceData ((WindowTheta.basis A W).submatrix r r)) :
    SizeReduction.SizeReduced ((frameOfTrace r T).U * (frameOfTrace r T).basis) := by
  have hs := T.sizeReduced
  rw [cast_basis T.e r] at hs
  exact hs

/-- Run the recursive reduction starting from the reordered block basis.
Only the matrix and widths enter this computation. -/
def oracleTrace (oracle : HKZOracle) (A : Matrix (Fin m) (Fin n) ℝ)
    (W : Fin (m + n) → ℝ) (hW : ∀ i, 0 < W i) :
    Canonical.TraceData
      ((WindowTheta.basis A W).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) :=
  Canonical.explicitRealization oracle _ (by
    rw [det_submatrix_equiv_self]
    exact (WindowTheta.basis_det_pos A hW).ne')

theorem frame_nonempty (oracle : HKZOracle) (A : Matrix (Fin m) (Fin n) ℝ)
    {W : Fin (m + n) → ℝ} (hW : ∀ i, 0 < W i) : Nonempty (Frame.{0} A W) :=
  ⟨frameOfTrace finSumFinEquiv.symm (oracleTrace oracle A W hW)⟩

def oracleFrames (oracle : HKZOracle) (b J : ℕ)
    (L : Fin (m + n) → ℕ) (hL : ∀ i, 0 < L i) (A : Matrix (Fin m) (Fin n) ℝ)
    (p : Active b J L) : Frame.{0} A (Box.width L p.val) :=
  frameOfTrace finSumFinEquiv.symm
    (oracleTrace oracle A (Box.width L p.val) (Box.width_pos L hL p.val))

/-- The evaluator uses the split and matrices of the recursive procedure.
Its cost record counts the reduction steps of that same run. -/
theorem oracleFrames_spec (oracle : HKZOracle) (b J : ℕ)
    (L : Fin (m + n) → ℕ) (hL : ∀ i, 0 < L i) (A : Matrix (Fin m) (Fin n) ℝ)
    (p : Active b J L) :
    let T := oracleTrace oracle A (Box.width L p.val) (Box.width_pos L hL p.val)
    let H := oracleFrames oracle b J L hL A p
    H.k = T.k ∧ H.l = T.l ∧ H.M = T.M ∧ H.U = T.U ∧ H.steps = T.steps ∧
      SizeReduction.SizeReduced (H.U * H.basis) ∧
      Enumeration.Run (Canonical.procedure (Canonical.select oracle)) T.a
        H.steps H.left H.right := by
  intro T H
  exact ⟨rfl, rfl, rfl, rfl, rfl, frameOfTrace_sizeReduced finSumFinEquiv.symm T, H.run⟩

def oracleOutput (oracle : HKZOracle) (b J : ℕ) (z : Fin (m + n) → ℤ)
    (L : Fin (m + n) → ℕ) (hL : ∀ i, 0 < L i)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) : ℂ :=
  let ℓ := bits b (m + n)
  let H := oracleFrames oracle b J L hL A
  (thetaExpansion z c H (radius b (m + n)) (roundFactor ℓ)).output ℓ

theorem dyadic_oracle_error_lt {A : Matrix (Fin m) (Fin n) ℝ} {L : Fin (m + n) → ℕ}
    (oracle : HKZOracle) (hb : 4 ≤ b) (hmin : 2 ≤ m + n) (hD : m + n ≤ 2 * b)
    (hJ : 0 < J) (hcut : 64 * b < 2 ^ J * Box.basePrecision b)
    (hB : 1 ≤ B) (hBmax : B ≤ 2 ^ b) (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b))
    (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ B) (hvol : ∏ i, L i ≤ 2 ^ (2 * b))
    (ha : ∀ i j, |A i j| ≤ 1) (z : Fin (m + n) → ℤ) (c : Fin n → ℝ) :
    ‖oracleOutput oracle b J z L hL A c -
      ∑ x ∈ Fintype.piFinset (fun i => Boundary.interval (z i) (L i)), WindowTheta.phase A c x‖ <
      (1 / 2 : ℝ) ^ (20 * b) :=
  dyadic_box_error_lt hb hmin hD hJ hcut hB hBmax hbudget hL hmax hvol ha z c
    (oracleFrames oracle b J L hL A)

end
end DLog.Precision
