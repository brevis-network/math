import DLog.PairShellTheta
import DLog.PairShellResult
import DLog.PairGramUpper

/-!
# Magnitude of the unscaled paired theta value

The lower bound on the window widths controls the largest eigenvalue of
the completed Gram matrix. This gives a uniform precision allowance for
the theta evaluator with no input-dependent determinant hypothesis.
-/

namespace DLog.PairShell

open Matrix Real Finset
open DLog.AnalyticSums (Pairs side)
open DLog.PairGram (parameters gram homogeneous)
open DLog.PairProducts (A lam)
open DLog.PairCombine (DampingIndex PhaseIndex dampingPoint phasePoint)
open DLog.BallPhase (Task)
open DLog.PairBox (windows)

variable {m d L C b : ℕ} {T : Task} {S : Fin d → ℝ} {ε τ B : ℝ}

theorem dampingPoint_le (j : DampingIndex L) : dampingPoint j ≤ 3 := by
  rw [dampingPoint, AnalyticSums.realGrid]
  have hj : (j.val : ℝ) ≤ ((8192 * L : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hh := mul_le_mul_of_nonneg_left hj
    (by positivity : (0 : ℝ) ≤ 1 / 64 / ((8192 * L : ℕ) : ℝ))
  rcases Nat.eq_zero_or_pos L with rfl | hp
  · norm_num
  rw [div_mul_cancel₀ _ (by positivity)] at hh
  linarith

theorem eigenvalue_upper (P : Pairs d m) (hb : 0 < B) (hw : ∀ i, 1 / B ≤ S i)
    (he : ε ≤ 3) (ht : |τ| ≤ 2) (i : Fin d) :
    (PairGram.hermitian P S ε τ).eigenvalues i ≤ (3 * B) ^ 2 := by
  let H := PairGram.hermitian P S ε τ
  let x := (H.eigenvectorBasis i).ofLp
  have hn : (∑ j, x j ^ 2) = 1 := by
    have hv := EuclideanSpace.norm_sq_eq (H.eigenvectorBasis i)
    simpa [x, Real.norm_eq_abs, H.eigenvectorBasis.norm_eq_one] using hv.symm
  have hs : (∑ j, (x j / S j) ^ 2) ≤ B ^ 2 := by
    calc
      _ ≤ ∑ j, (x j / (1 / B)) ^ 2 := by
        refine sum_le_sum fun j _ => ?_
        rw [div_pow, div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by positivity) (hw j) _)
      _ = B ^ 2 := by simp only [one_div, div_inv_eq_mul, mul_pow, ← sum_mul, hn, one_mul]
  rw [Matrix.IsHermitian.eigenvalues_eq, star_trivial]
  refine (PairGram.energy_upper P S ε τ x).trans ?_
  refine (mul_le_mul (show ε + (1 + |τ| / 2) ≤ 5 by linarith) hs
    (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans ?_
  nlinarith [sq_nonneg B]

theorem sqrt_det_upper (P : Pairs d m) (hb : 0 < B) (hw : ∀ i, 1 / B ≤ S i)
    (he : 2 ≤ ε) (he' : ε ≤ 3) (ht : |τ| ≤ 2) :
    √(gram P S ε τ).det ≤ (3 * B) ^ d := by
  have hg := PairGram.posDef P (fun i => lt_of_lt_of_le (by positivity) (hw i)) he ht
  rw [Real.sqrt_le_iff, (PairGram.hermitian P S ε τ).det_eq_prod_eigenvalues]
  refine ⟨by positivity, ?_⟩
  have h := prod_le_prod (s := univ)
    (f := fun i => (PairGram.hermitian P S ε τ).eigenvalues i)
    (g := fun _ => (3 * B) ^ 2)
    (fun i _ => (hg.eigenvalues_pos i).le)
    (fun i _ => eigenvalue_upper P hb hw he' ht i)
  rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2, pow_mul] at h
  exact h

/-- Every selected width is strictly above `1/(4A)`, independently of
the side length and the endpoint sign. -/
theorem sqrt_det_window (hv : T.Valid) (hd : T.d ≤ T.b) (a : PairRational.Group T)
    (P : Pairs T.d m) (j : DampingIndex L) (k : PhaseIndex C) :
    √(gram P (windows T a).width (dampingPoint j) (phasePoint k)).det ≤
      (2 : ℝ) ^ (5 * lam T.b T.d) := by
  have ha := PairInterval.A_pos T.b
  have hw (i : Fin T.d) : 1 / (4 * (A T.b : ℝ)) ≤ (windows T a).width i :=
    (PairInterval.width_bounds (hv.lengths i) (a i)).1.le
  refine (sqrt_det_upper P (by positivity) hw (AnalyticSums.damping_node_ge _ j)
    (dampingPoint_le j) (phasePoint_bound k)).trans ?_
  have h : 3 * (4 * (A T.b : ℝ)) ≤ 2 ^ 4 * (A T.b : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (A T.b)]
  refine (pow_le_pow_left₀ (by positivity) h T.d).trans ?_
  rw [PairProducts.A, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  have he := Nat.mul_le_mul_right T.d (show
    (Nat.clog 2 (PairProducts.m T.b) + 1) / 2 ≤ Nat.clog 2 (PairProducts.m T.b) by omega)
  unfold lam
  nlinarith

/-- The unscaled lattice value itself is bounded uniformly over all
frequencies, nodes, shifts and rectangular realizations of the dual form. -/
theorem theta_window {r : ℕ} (hv : T.Valid) (hd : T.d ≤ T.b) (hk : T.k ≤ T.b)
    (hl : ∀ i, T.L i ≤ 2 ^ (T.b ⌈/⌉ T.d)) (a : PairRational.Group T)
    (P : Pairs T.d m) (j : DampingIndex L) (k : PhaseIndex C)
    (l : BallInterpolation.Index T.N) (β : Fin T.d → ℝ)
    {R : PairPoisson.Rect r T.d}
    (hr : Rᵀ * R = (gram P (windows T a).width (dampingPoint j) (phasePoint k))⁻¹) :
    ‖PairPoisson.theta (PairPoisson.basis (argument T C l) (matrix T) R)
      (PairPoisson.shift T.k R (linear T)) (PairPoisson.modulation T.k R
        (gram P (windows T a).width (dampingPoint j) (phasePoint k)) β)‖ ≤
      (2 : ℝ) ^ (9 * lam T.b T.d) := by
  have hw := PairBox.widths_of_bound hv hl a
  refine (theta_le P hd (fun i => (hw i).1) (fun i => (hw i).2)
    (AnalyticSums.damping_node_ge _ j) (phasePoint_bound k) (argument_ge_one T C l)
    β (matrix T) (linear T) hr).trans ?_
  refine (mul_le_mul_of_nonneg_left (sqrt_det_window hv hd a P j k) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold lam; omega)

end DLog.PairShell
