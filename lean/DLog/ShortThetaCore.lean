import DLog.ShortThetaData

/-!
# Analytical bounds for the rank-one test

The three vectors in the ball have norms squared zero or one. Outside
this ball the squared norm is at least four. Dividing the residual by
the first Gaussian weight therefore leaves an exponentially small tail.
-/

noncomputable section

namespace DLog.ShortTheta

open Finset Matrix Real
open DLog.IntegerBall (ball normSq)
open DLog.Precision (eps)
open DLog.DuplicationTable (eps_add)

abbrev Line := Fin 1 → ℤ

def z (b : ℕ) : ℝ := exp (-π * (step b : ℝ) ^ 2)

def phase (u : ℚ) (x : Line) : ℂ := Poisson.e ((u : ℝ) * (x 0 : ℝ))

def low (u : ℚ) : ℂ := ∑ x ∈ ball 1 1, phase u x

def term (b : ℕ) (u : ℚ) (x : Line) : ℂ :=
  (Poisson.sample (fun _ => (step b : ℝ)⁻¹) 0 x : ℂ) * phase u x

def theta (b : ℕ) (u : ℚ) : ℂ := BallTheta.lattice (basis b) 0 (freq b u)

theorem step_pos (b : ℕ) : 0 < step b := Nat.succ_pos _

theorem step_sq (b : ℕ) : 8 * b < step b ^ 2 := Nat.lt_succ_sqrt' _

theorem basis_det (b : ℕ) : (basis b).det ≠ 0 := by
  rw [det_fin_one]
  exact Nat.cast_ne_zero.mpr (step_pos b).ne'

theorem z_pos (b : ℕ) : 0 < z b := exp_pos _

theorem z_le (b : ℕ) : z b ≤ eps (3 * step b ^ 2) := by
  rw [z, ← Nat.cast_pow]
  exact BallInterpolation.exp_neg_pi_le_pow _

theorem z_lower (b : ℕ) : eps (8 * step b ^ 2) ≤ z b := by
  rw [z, neg_mul, Real.exp_neg, eps, one_div, inv_pow, inv_le_inv₀ (by positivity) (exp_pos _)]
  rw [← Nat.cast_pow]
  exact BallInterpolation.exp_pi_le_pow _

theorem phase_norm (u : ℚ) (x : Line) : ‖phase u x‖ = 1 := Poisson.norm_e _

theorem low_norm (u : ℚ) : ‖low u‖ ≤ 3 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [phase_norm, sum_const, nsmul_eq_mul, show (ball 1 1).card = 3 by decide]
  norm_num

theorem term_norm (b : ℕ) (u : ℚ) (x : Line) :
    ‖term b u x‖ = Poisson.sample (fun _ => (step b : ℝ)⁻¹) 0 x := by
  rw [term, norm_mul, phase_norm, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Poisson.sample_pos _ _ _).le]

theorem term_summable (b : ℕ) (u : ℚ) : Summable (fun x => ‖term b u x‖) := by
  simp only [term_norm]
  have := step_pos b
  exact (Poisson.hasSum_sample (fun _ => by positivity) 0).summable

theorem line_term (b : ℕ) (u : ℚ) (x : Line) :
    Poisson.thetaTerm (fun i => (freq b u i : ℝ))
      (Poisson.latticePoint ((basis b).map (Rat.cast : ℚ → ℝ)) 0 x) = term b u x := by
  have hs : (step b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (step_pos b).ne'
  simp only [Poisson.thetaTerm, Poisson.latticePoint, basis, freq, term, phase,
    add_zero, dotProduct, Fin.sum_univ_one, mulVec, Matrix.map_apply, Matrix.of_apply,
    Rat.cast_natCast, Rat.cast_div, Poisson.sample, Poisson.gauss, Pi.zero_apply,
    sub_zero, div_inv_eq_mul, div_mul_eq_mul_div]
  congr 2 <;> field_simp

theorem theta_eq (b : ℕ) (u : ℚ) : theta b u = ∑' x, term b u x := by
  have hf : ((basis b).map (Rat.cast : ℚ → ℝ)).det ≠ 0 := by
    rw [det_fin_one]
    exact Rat.cast_ne_zero.mpr (by simpa only [det_fin_one] using basis_det b)
  have hs : Summable (fun x => ‖Poisson.thetaTerm (fun i => (freq b u i : ℝ))
      (Poisson.latticePoint ((basis b).map (Rat.cast : ℚ → ℝ)) 0 x)‖) := by
    simp only [line_term]
    exact term_summable b u
  have h := (Poisson.theta_reindex hf _ _ hs).2.symm
  simp only [line_term] at h
  simp only [theta, BallTheta.lattice, Pi.zero_apply, Rat.cast_zero]
  exact h

theorem sample_eq (a : ℝ) (x : Line) :
    Poisson.sample (fun _ => a⁻¹) 0 x = exp (-π * (a ^ 2 * (normSq x : ℝ))) := by
  rw [Poisson.sample, Poisson.gauss, Fin.sum_univ_one, IntegerBall.normSq_cast, Fin.sum_univ_one]
  simp only [Pi.zero_apply, sub_zero, div_inv_eq_mul, mul_pow, mul_comm (x 0 : ℝ) _]

theorem normSq_eq (x : Line) : normSq x = (x 0).natAbs ^ 2 := by
  rw [normSq, Fin.sum_univ_one]

theorem normSq_pos {x : Line} (hx : x ≠ 0) : 0 < normSq x := by
  have he : x 0 ≠ 0 := by
    intro he
    apply hx
    funext i
    rw [Subsingleton.elim i 0]
    exact he
  rw [normSq_eq]
  exact Nat.pow_pos (Int.natAbs_pos.mpr he)

theorem normSq_outside {x : Line} (hx : x ∉ ball 1 1) : 4 ≤ normSq x := by
  rw [IntegerBall.mem_ball, normSq_eq] at hx
  have h : 2 ≤ (x 0).natAbs := by
    by_contra! he
    exact hx (Nat.pow_le_pow_left (show (x 0).natAbs ≤ 1 by omega) 2)
  rw [normSq_eq]
  exact Nat.pow_le_pow_left h 2

theorem low_eq (b : ℕ) (u : ℚ) :
    ∑ x ∈ ball 1 1, term b u x = 1 + (z b : ℂ) * (low u - 1) := by
  have hx : (0 : Line) ∈ ball 1 1 := IntegerBall.mem_ball.mpr (by simp [normSq_eq])
  have h (x : Line) (he : x ∈ ball 1 1) :
      term b u x = (z b : ℂ) * phase u x + if x = 0 then (1 - (z b : ℂ)) else 0 := by
    by_cases h0 : x = 0
    · subst x
      simp [term, sample_eq, normSq_eq, phase]
    · have hi := IntegerBall.mem_ball.mp he
      have hp := normSq_pos h0
      rw [if_neg h0, add_zero, term, sample_eq, show normSq x = 1 by omega,
        Nat.cast_one, mul_one, z]
  rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos hx, low]
  ring

theorem tail_term (b : ℕ) (u : ℚ) {x : Line} (hx : x ∉ ball 1 1) :
    ‖term b u x‖ ≤ z b ^ 2 * Poisson.sample (fun _ => 2) 0 x := by
  have h₁ : 4 ≤ (normSq x : ℝ) := by exact_mod_cast normSq_outside hx
  have h₂ : 1 ≤ (step b : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast step_pos b)
  have he : 2 * (step b : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 * normSq x ≤
      (step b : ℝ) ^ 2 * normSq x := by
    nlinarith [(mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁))]
  rw [term_norm, sample_eq, show (2 : ℝ) = (1/2 : ℝ)⁻¹ by norm_num, sample_eq, z,
    sq (exp _), ← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left he pi_pos.le]

/-- The whole tail, before division, is at most three times the square
of the first Gaussian weight. -/
theorem tail_error (b : ℕ) (u : ℚ) :
    ‖theta b u - (1 + (z b : ℂ) * (low u - 1))‖ ≤ z b ^ 2 * 3 := by
  let f : Line → ℂ := fun x => if x ∈ ball 1 1 then term b u x else 0
  have hf : Summable f := by
    refine summable_of_hasFiniteSupport ((ball 1 1).finite_toSet.subset ?_)
    intro x hx
    by_contra he
    exact hx (if_neg he)
  have hl : (∑' x, f x) = 1 + (z b : ℂ) * (low u - 1) := by
    rw [tsum_eq_sum (s := ball 1 1) (fun x hx => if_neg hx), ← low_eq]
    exact sum_congr rfl fun _ hx => if_pos hx
  have hd (x : Line) : ‖term b u x - f x‖ ≤
      z b ^ 2 * Poisson.sample (fun _ => 2) 0 x := by
    by_cases hx : x ∈ ball 1 1
    · rw [show f x = term b u x from if_pos hx, sub_self, norm_zero]
      exact mul_nonneg (sq_nonneg _) (Poisson.sample_pos _ _ _).le
    · rw [show f x = 0 from if_neg hx, sub_zero]
      exact tail_term b u hx
  have hw := Poisson.hasSum_sample (fun _ : Fin 1 => by norm_num : ∀ _ : Fin 1, (0 : ℝ) < 2) 0
  have hn := ((term_summable b u).of_norm.sub hf).norm
  rw [theta_eq, ← hl, ← (term_summable b u).of_norm.tsum_sub hf]
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hd
    (hw.summable.mul_left _)).trans ?_)
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hm := Poisson.mass_sample (T := fun _ : Fin 1 => 2) (fun _ => by norm_num) 0
  exact hm.trans (by norm_num [Fin.prod_univ_one])

/-- The true first Gaussian weight leaves a tail of at most
`2^(-(22b+2))` after division. -/
theorem residual {b : ℕ} (hb : 0 < b) (u : ℚ) :
    ‖theta b u - (1 + (z b : ℂ) * (low u - 1))‖ ≤ z b * eps (22 * b + 2) := by
  have he : 3 * z b ≤ eps (22 * b + 2) := by
    have hh := (z_le b).trans
      (Precision.eps_anti (show 22 * b + 2 + 2 ≤ 3 * step b ^ 2 by have := step_sq b; omega))
    rw [eps_add (22 * b + 2)] at hh
    linarith [z_pos b]
  refine (tail_error b u).trans ?_
  rw [sq, mul_assoc, mul_comm (z b) 3]
  exact mul_le_mul_of_nonneg_left he (z_pos _).le

theorem tail_after_division {b : ℕ} (hb : 0 < b) (u : ℚ) :
    ‖1 + (theta b u - 1) / (z b : ℂ) - low u‖ ≤ eps (22 * b + 2) := by
  have hp := z_pos b
  have hn : (z b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [show 1 + (theta b u - 1) / (z b : ℂ) - low u =
    (theta b u - (1 + (z b : ℂ) * (low u - 1))) / (z b : ℂ) by field_simp; ring,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_iff₀ hp, mul_comm _ (z b)]
  exact residual hb u

end DLog.ShortTheta
end
