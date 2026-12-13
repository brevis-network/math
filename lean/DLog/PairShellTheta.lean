import DLog.PairShell
import DLog.PairGramBounds
import DLog.PairPoisson

/-!
# A single lattice theta value for each true shell node

Completion of the real quadratic form and Poisson summation are applied
only in the filter coordinates. A second application of the same identity
with the constant term set to zero bounds the theta value independently
of the signed offset.
-/

namespace DLog.PairShell

open Finset Matrix Real
open DLog.BallPhase (Task)
open DLog.AnalyticSums (Pairs Lattice side)
open DLog.PairCombine (Window)
open DLog.BallInterpolation (Index)
open DLog.PairGram (gram center offset)
open DLog.PairPoisson (Rect prefactor)

variable {d k m r C : ℕ} {ε τ σ : ℝ}

theorem argument_ge_one (T : Task) (C : ℕ) (j : Index T.N) : 1 ≤ argument T C j :=
  le_trans (by exact_mod_cast shift_pos T C : (1 : ℝ) ≤ shift T C)
    (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem initial_completed (T : Task) (W : Window T.d) (P : Pairs T.d m)
    (hw : ∀ i, 0 < W.width i) (he : 2 ≤ ε) (ht : |τ| ≤ 2) (σ : ℝ) :
    initial T W P ε τ σ =
      PairPoisson.initial σ (gram P W.width ε τ) (center P W.width W.center ε τ)
        (offset P W.width W.center ε τ) (matrix T) (linear T) := by
  funext p
  rw [initial, PairGram.completed P W.center hw he ht]
  rfl

theorem sample_eq_theta (T : Task) (W : Window T.d) (P : Pairs T.d m)
    (hw : ∀ i, 0 < W.width i) (he : 2 ≤ ε) (ht : |τ| ≤ 2)
    {R : Rect r T.d} (hR : Rᵀ * R = (gram P W.width ε τ)⁻¹) (C : ℕ) (j : Index T.N) :
    sample T W P ε τ C j =
      (prefactor (gram P W.width ε τ) (offset P W.width W.center ε τ) : ℂ) *
        PairPoisson.theta (PairPoisson.basis (argument T C j) (matrix T) R)
          (PairPoisson.shift T.k R (linear T))
          (PairPoisson.modulation T.k R (gram P W.width ε τ) (center P W.width W.center ε τ)) := by
  rw [sample, initial_completed T W P hw he ht]
  exact (PairPoisson.joint_theta (argument_pos T C j) (PairGram.posDef P hw he ht)
    hR _ _ _ _).2.2

/-- A real square factor, common to all shell nodes. -/
theorem sample_square (T : Task) (W : Window T.d) (P : Pairs T.d m)
    (hw : ∀ i, 0 < W.width i) (he : 2 ≤ ε) (ht : |τ| ≤ 2) :
    ∃ R : Triangular.Mat T.d, Rᵀ * R = (gram P W.width ε τ)⁻¹ ∧ R.det ≠ 0 ∧
      ∀ (C : ℕ) (j : Index T.N), sample T W P ε τ C j =
        (prefactor (gram P W.width ε τ) (offset P W.width W.center ε τ) : ℂ) *
          PairPoisson.theta (PairPoisson.basis (argument T C j) (matrix T) R)
            (PairPoisson.shift T.k R (linear T))
            (PairPoisson.modulation T.k R (gram P W.width ε τ) (center P W.width W.center ε τ)) := by
  obtain ⟨R, hr, hd⟩ := PairPoisson.factor_exists (PairGram.posDef P hw he ht).inv
  exact ⟨R, hr, hd, sample_eq_theta T W P hw he ht hr⟩

theorem outer_mass (k : ℕ) (hs : 1 ≤ σ) :
    (∑' x : Lattice k, Poisson.sample (fun _ => σ⁻¹) 0 x) ≤ (2 : ℝ) ^ k := by
  have hσ := zero_lt_one.trans_le hs
  refine (Poisson.mass_sample (fun _ : Fin k => inv_pos.mpr hσ) 0).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (by positivity) (by linarith [inv_le_one_of_one_le₀ hs]) _

theorem filter_mass {b : ℕ} {S : Fin d → ℝ} (hd : d ≤ b) (hs : ∀ i, 0 < S i)
    (hmax : ∀ i, S i ≤ side b d) (β : Fin d → ℝ) :
    (∑' y, Poisson.sample S β y) ≤ (2 : ℝ) ^ (3 * b) := by
  refine (Poisson.mass_sample hs β).trans ?_
  have hl := AnalyticSums.side_ge_one b d
  calc
    _ ≤ ∏ _i : Fin d, 2 * side b d :=
      prod_le_prod (fun i _ => by have := hs i; positivity) (fun i _ => by linarith [hmax i])
    _ = 2 ^ d * side b d ^ d := by rw [prod_const, card_univ, Fintype.card_fin, mul_pow]
    _ ≤ (2 : ℝ) ^ b * 2 ^ (2 * b) := mul_le_mul
      (pow_le_pow_right₀ (by norm_num) hd) (AnalyticSums.side_pow_le hd)
      (pow_nonneg (zero_le_one.trans hl) _) (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- Without the constant term the full Gaussian is dominated by a product
of shifted, axis-aligned Gaussians at the original filter widths. -/
theorem noOffset_le (P : Pairs d m) (S β : Fin d → ℝ) (he : 2 ≤ ε) (ht : |τ| ≤ 2)
    (σ : ℝ) (A : Rect k d) (c : Fin d → ℝ) (p : Lattice k × Lattice d) :
    ‖PairPoisson.initial σ (gram P S ε τ) β 0 A c p‖ ≤
      Poisson.sample (fun _ => σ⁻¹) 0 p.1 * Poisson.sample S β p.2 := by
  rw [PairPoisson.initial, norm_mul, Poisson.norm_e, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le, add_zero, mul_add, exp_add, ← outer_eq]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (PairGram.energy_le P S he ht (realVec p.2 - β)) (neg_nonpos.mpr pi_pos.le))

theorem noOffset_mass {b : ℕ} (P : Pairs d m) {S : Fin d → ℝ} (hd : d ≤ b)
    (hw : ∀ i, 0 < S i) (hmax : ∀ i, S i ≤ side b d) (he : 2 ≤ ε) (ht : |τ| ≤ 2)
    (hs : 1 ≤ σ) (β : Fin d → ℝ) (A : Rect k d) (c : Fin d → ℝ) :
    (∑' p, ‖PairPoisson.initial σ (gram P S ε τ) β 0 A c p‖) ≤ (2 : ℝ) ^ (k + 3 * b) := by
  have hσ := zero_lt_one.trans_le hs
  have h := (PairPoisson.joint hσ (PairGram.posDef P hw he ht) β 0 A c).1
  have hx := (Poisson.hasSum_sample (fun _ : Fin k => inv_pos.mpr hσ) 0).summable
  have hy := (Poisson.hasSum_sample hw β).summable
  have hxy := hx.mul_of_nonneg hy (fun x => (Poisson.sample_pos _ _ x).le)
    (fun y => (Poisson.sample_pos _ _ y).le)
  refine (h.tsum_le_tsum (noOffset_le P S β he ht σ A c) hxy).trans ?_
  rw [hxy.tsum_prod, pow_add]
  simp_rw [tsum_mul_left, tsum_mul_right]
  exact mul_le_mul (outer_mass k hs) (filter_mass hd hw hmax β)
    (tsum_nonneg fun y => (Poisson.sample_pos _ _ y).le) (by positivity)

/-- The theta component alone, before multiplication by the prefactor.
The bound does not depend on the affine constant or the factor's row count. -/
theorem theta_le {b : ℕ} (P : Pairs d m) {S : Fin d → ℝ} (hd : d ≤ b)
    (hw : ∀ i, 0 < S i) (hmax : ∀ i, S i ≤ side b d) (he : 2 ≤ ε) (ht : |τ| ≤ 2)
    (hs : 1 ≤ σ) (β : Fin d → ℝ) (A : Rect k d) (c : Fin d → ℝ)
    {R : Rect r d} (hr : Rᵀ * R = (gram P S ε τ)⁻¹) :
    ‖PairPoisson.theta (PairPoisson.basis σ A R) (PairPoisson.shift k R c)
      (PairPoisson.modulation k R (gram P S ε τ) β)‖ ≤
        (2 : ℝ) ^ (k + 3 * b) * √(gram P S ε τ).det := by
  have hg := PairGram.posDef P hw he ht
  have hp := Real.sqrt_pos.mpr hg.det_pos
  obtain ⟨hl, _, hsum⟩ := PairPoisson.joint_theta (zero_lt_one.trans_le hs) hg hr β 0 A c
  have h := (norm_tsum_le_tsum_norm hl).trans (noOffset_mass P hd hw hmax he ht hs β A c)
  rw [hsum, norm_mul, Complex.norm_real, prefactor, mul_zero, exp_zero,
    Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ hp, mul_comm] at h
  exact h

end DLog.PairShell
