import DLog.PairGram

/-!
# Determinant and prefactor at a real paired node

The lower bound for the homogeneous part applies to every vector in an
orthonormal eigenbasis. This controls the determinant even when some of the
widths are much smaller than one.
-/

namespace DLog.PairGram

open Finset Matrix Real
open DLog.AnalyticSums (Pairs Sizes side)
open DLog.PairCombine (DampingIndex PhaseIndex dampingPoint phasePoint)

variable {d m n b L C : ℕ} {X : Type*} {S : Finset X}
variable (P : Pairs d m) {T : Fin d → ℝ} {ε τ B : ℝ}

theorem eigenvalue_lower (hT : ∀ i, 0 < T i) (hB : ∀ i, T i ≤ B)
    (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) (i : Fin d) :
    (B ^ 2)⁻¹ ≤ (hermitian P T ε τ).eigenvalues i := by
  let H := hermitian P T ε τ
  have hn : (∑ j, (H.eigenvectorBasis i).ofLp j ^ 2) = 1 := by
    have hv := EuclideanSpace.norm_sq_eq (H.eigenvectorBasis i)
    simpa [Real.norm_eq_abs, H.eigenvectorBasis.norm_eq_one] using hv.symm
  have h := lower_strong P hT hB hε hτ (H.eigenvectorBasis i).ofLp
  rw [hn, one_div] at h
  rw [Matrix.IsHermitian.eigenvalues_eq, star_trivial]
  exact h

theorem det_lower (hT : ∀ i, 0 < T i) (hB : ∀ i, T i ≤ B)
    (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) :
    ((B ^ 2)⁻¹) ^ d ≤ (gram P T ε τ).det := by
  rw [(hermitian P T ε τ).det_eq_prod_eigenvalues]
  have h := prod_le_prod (s := univ) (f := fun _ : Fin d => (B ^ 2)⁻¹)
    (g := (hermitian P T ε τ).eigenvalues) (fun _ _ => by positivity)
    (fun i _ => eigenvalue_lower P hT hB hε hτ i)
  rw [prod_const, card_univ, Fintype.card_fin] at h
  exact h

theorem inv_sqrt_det_le (hT : ∀ i, 0 < T i) (hB : ∀ i, T i ≤ B)
    (hb : 0 < B) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) :
    (√(gram P T ε τ).det)⁻¹ ≤ B ^ d := by
  have h := Real.sqrt_le_sqrt (det_lower P hT hB hε hτ)
  rw [inv_pow, ← pow_mul, mul_comm 2 d, pow_mul, Real.sqrt_inv,
    Real.sqrt_sq (by positivity)] at h
  simpa using one_div_le_one_div_of_le (by positivity) h

private theorem exp_three_pi_le : exp (3 * π) ≤ 2 ^ 15 := by
  calc
    _ ≤ exp (((10 : ℕ) : ℝ) * 1) := exp_le_exp.mpr (by push_cast; linarith [pi_lt_d2])
    _ = exp 1 ^ 10 := exp_nat_mul _ _
    _ ≤ (11 / 4 : ℝ) ^ 10 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
    _ ≤ _ := by norm_num

theorem exp_offset_le (e : Fin d → ℝ) (hT : ∀ i, 0 < T i)
    (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) :
    exp (-π * offset P T e ε τ) ≤ 2 ^ (15 * d) := by
  calc
    _ ≤ exp ((d : ℝ) * (3 * π)) := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (offset_lower P e hT hε hτ) pi_pos.le]
    _ ≤ _ := by
      rw [exp_nat_mul, pow_mul]
      exact pow_le_pow_left₀ (exp_pos _).le exp_three_pi_le _

/-- The positive scalar multiplying the Poisson sum, in the common bit budget. -/
theorem prefactor_le (e : Fin d → ℝ) (hs : Sizes S T n b) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) :
    exp (-π * offset P T e ε τ) / √(gram P T ε τ).det ≤ 2 ^ (17 * b) := by
  have hw : 0 < side n d := zero_lt_one.trans_le (AnalyticSums.side_ge_one n d)
  have ha := inv_sqrt_det_le P hs.width_pos hs.width_le hw hε hτ
  rw [div_eq_mul_inv]
  refine (mul_le_mul (exp_offset_le P e hs.width_pos hε hτ)
    (ha.trans (AnalyticSums.side_pow_le hs.dimension)) (by positivity) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := hs.dimension; have := hs.bits; omega)

theorem prefactor_node_le (e : Fin d → ℝ) (hs : Sizes S T n b)
    (j : DampingIndex L) (k : PhaseIndex C) :
    exp (-π * offset P T e (dampingPoint j) (phasePoint k)) /
      √(gram P T (dampingPoint j) (phasePoint k)).det ≤ 2 ^ (17 * b) :=
  prefactor_le P e hs (AnalyticSums.damping_node_ge L j) (phasePoint_abs k)

end DLog.PairGram
