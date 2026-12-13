import DLog.Precision

/-!
# Relative perturbations of Gaussian energies

A one-sided relative enlargement of a nonnegative energy decreases the
Gaussian factor. Half of its exponential decay controls the sensitivity to
the energy, and the other half supplies a summable majorant. The index type
can be any lattice, and the phase is kept fixed.
-/

noncomputable section

namespace DLog.SquareStability

open Real

variable {ι : Type*}

def kernel (a : ι → ℝ) (θ : ι → ℂ) (z : ι) : ℂ := (exp (-π * a z) : ℂ) * θ z

def envelope (a : ι → ℝ) (z : ι) : ℝ := exp (-π * a z / 2)

/-- A factor of the energy can be absorbed by halving the decay rate. -/
theorem absorb (x : ℝ) : x * exp (-x) ≤ 2 * exp (-x / 2) := by
  have h : x / 2 * exp (-(x / 2)) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
    linarith [add_one_le_exp (x / 2)]
  calc
    _ = 2 * (x / 2 * exp (-(x / 2))) * exp (-x / 2) := by
      rw [mul_assoc 2, mul_assoc (x / 2), ← exp_add,
        show -(x / 2) + -x / 2 = -x by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) h) (exp_pos _).le

/-- The bound applies to arbitrary relative tolerances, including zero. -/
theorem exp_error {x y δ : ℝ} (hδ : 0 ≤ δ) (hxy : x ≤ y) (hy : y ≤ (1 + δ) * x) :
    |exp (-y) - exp (-x)| ≤ 2 * δ * exp (-x / 2) := by
  have h : 1 - exp (x - y) ≤ δ * x := by linarith [add_one_le_exp (x - y)]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg hxy)))]
  calc
    _ = (1 - exp (x - y)) * exp (-x) := by
      rw [sub_mul, one_mul, ← exp_add, show x - y + -x = -y by ring]
    _ ≤ δ * x * exp (-x) := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ ≤ 2 * δ * exp (-x / 2) := by
      rw [mul_assoc, mul_comm 2 δ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (absorb x) hδ

variable {a b : ι → ℝ} {θ : ι → ℂ}

theorem kernel_summable (ha : ∀ z, 0 ≤ a z) (hab : ∀ z, a z ≤ b z)
    (hu : ∀ z, ‖θ z‖ ≤ 1) (hs : Summable (envelope a)) :
    Summable (kernel b θ) := by
  refine hs.of_norm_bounded fun z => ?_
  rw [kernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine (mul_le_of_le_one_right (exp_pos _).le (hu z)).trans (exp_le_exp.mpr ?_)
  have h := mul_le_mul_of_nonneg_left (hab z) pi_pos.le
  linarith [mul_nonneg pi_pos.le (ha z)]

theorem pointwise {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ z, a z ≤ b z ∧ b z ≤ (1 + δ) * a z)
    (hu : ∀ z, ‖θ z‖ ≤ 1) (z : ι) :
    ‖kernel b θ z - kernel a θ z‖ ≤ 2 * δ * envelope a z := by
  rw [kernel, kernel, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hu z)).trans ?_
  rw [envelope, neg_mul, neg_mul]
  exact exp_error hδ (mul_le_mul_of_nonneg_left (hb z).1 pi_pos.le)
    ((mul_le_mul_of_nonneg_left (hb z).2 pi_pos.le).trans_eq (mul_left_comm _ _ _))

/-- Absolute convergence and the bound on the entire error series hold
even for phase factors of modulus below one. -/
theorem perturb_l1 {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ z, a z ≤ b z ∧ b z ≤ (1 + δ) * a z)
    (hu : ∀ z, ‖θ z‖ ≤ 1) (hs : Summable (envelope a)) :
    Summable (fun z => ‖kernel b θ z - kernel a θ z‖) ∧
    (∑' z, ‖kernel b θ z - kernel a θ z‖) ≤ 2 * δ * ∑' z, envelope a z := by
  have hm := hs.mul_left (2 * δ)
  have he := hm.of_nonneg_of_le (fun _ => norm_nonneg _) (pointwise hδ hb hu)
  rw [← tsum_mul_left]
  exact ⟨he, he.tsum_le_tsum (pointwise hδ hb hu) hm⟩

theorem perturb {p : ℕ} (ha : ∀ z, 0 ≤ a z)
    (hb : ∀ z, a z ≤ b z ∧ b z ≤ (1 + (1 / 2 : ℝ) ^ p) * a z)
    (hu : ∀ z, ‖θ z‖ = 1) (hs : Summable (envelope a)) :
    ‖(∑' z, kernel b θ z) - ∑' z, kernel a θ z‖ ≤
      2 * (1 / 2 : ℝ) ^ p * (∑' z, envelope a z) := by
  have hθ (z) := (hu z).le
  have h₁ := kernel_summable ha (fun _ => le_rfl) hθ hs
  have h₂ := kernel_summable ha (fun z => (hb z).1) hθ hs
  have he := perturb_l1 (by positivity) hb hθ hs
  rw [← h₂.tsum_sub h₁]
  exact (norm_tsum_le_tsum_norm he.1).trans he.2

/-- With envelope mass at most `2^u`, relative precision `t+u+2`
spends at most half of the final `2^(-t)` error budget. -/
theorem perturb_eps {t u : ℕ} (ha : ∀ z, 0 ≤ a z)
    (hb : ∀ z, a z ≤ b z ∧ b z ≤ (1 + (1 / 2 : ℝ) ^ (t + u + 2)) * a z)
    (hu : ∀ z, ‖θ z‖ = 1) (hs : Summable (envelope a))
    (hm : (∑' z, envelope a z) ≤ (2 : ℝ) ^ u) :
    ‖(∑' z, kernel b θ z) - ∑' z, kernel a θ z‖ ≤ Precision.eps (t + 1) := by
  refine (perturb ha hb hu hs).trans
    ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_)
  rw [mul_right_comm, ← pow_succ']
  exact Precision.scale_eps (i := u + 1) (j := t + u + 2) (by omega)

end DLog.SquareStability
