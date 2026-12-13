import DLog.PairReference
import DLog.DuplicationArithmetic

/-!
# Bounds for a rectangular theta series and its constant factor

Only the left-inverse width from the direct reference is used. The algorithms
below do not form or enumerate its enclosing box.
-/

namespace DLog.SquareSeries

open Matrix Real
open DLog.Precision (eps)
open DLog.Triangular (Z)
open DLog.PairNode (embed vector lattice)
open DLog.PairReference (energy position majorant plan)
open DLog.RationalInput (value)

variable {ι : Type} [Fintype ι] {n : ℕ} {F : Matrix ι (Fin n) ℚ}

/-- Logarithmic bound for the widened Gaussian, computed over the rationals. -/
def height (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) : ℕ :=
  Nat.clog 2 ((1 + (plan F a).width)^n)

theorem mass (hf : Function.Injective F.mulVec) (a : ι → ℚ) :
    Summable (majorant F a) ∧ (∑' z, majorant F a z) ≤ (2 : ℝ) ^ height F a := by
  obtain ⟨hs, hm⟩ := PairReference.sum_majorant hf a
  refine ⟨hs, hm.trans ?_⟩
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ((1 + (plan F a).width)^n)

noncomputable def term (F : Matrix ι (Fin n) ℚ) (a ξ : ι → ℚ) (z : Z n) : ℂ :=
  (exp (-π * (energy F a z : ℝ)) : ℂ) * Poisson.e ((ξ ⬝ᵥ position F a z : ℚ) : ℝ)

theorem norm_term (F : Matrix ι (Fin n) ℚ) (a ξ : ι → ℚ) (z : Z n) :
    ‖term F a ξ z‖ = exp (-π * (energy F a z : ℝ)) := by
  rw [term, norm_mul, Poisson.norm_e, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le]

theorem dominated (F : Matrix ι (Fin n) ℚ) (a ξ : ι → ℚ) (z : Z n) :
    ‖term F a ξ z‖ ≤ majorant F a z := by
  rw [norm_term, majorant, exp_le_exp]
  have hx : 0 ≤ (energy F a z : ℝ) := Rat.cast_nonneg.mpr (PairReference.energy_nonneg ..)
  linarith only [mul_nonneg pi_pos.le hx]

theorem term_sum (hf : Function.Injective F.mulVec) (a ξ : ι → ℚ) :
    (∑' z, term F a ξ z) = lattice F a ξ := by
  have hs := (mass hf a).1.of_nonneg_of_le (fun _ => norm_nonneg _) (dominated F a ξ)
  have he (z : Z n) :
      term F a ξ z = Poisson.thetaTerm (vector ξ) (PairPoisson.point (embed F) (vector a) z) := by
    have hd (x y : ι → ℚ) : ((x ⬝ᵥ y : ℚ) : ℝ) = vector x ⬝ᵥ vector y :=
      (Rat.castHom ℝ).map_dotProduct x y
    simp only [term, energy, hd, PairReference.position_eq, Poisson.thetaTerm]
  simp_rw [he] at hs ⊢
  exact (PairPoisson.theta_reindex (PairReference.embed_injective hf) (vector a) (vector ξ) hs).2

theorem norm_lattice (hf : Function.Injective F.mulVec) (a ξ : ι → ℚ) :
    ‖lattice F a ξ‖ ≤ (2 : ℝ) ^ height F a := by
  obtain ⟨hs, hm⟩ := mass hf a
  have he := hs.of_nonneg_of_le (fun _ => norm_nonneg _) (dominated F a ξ)
  rw [← term_sum hf]
  exact (norm_tsum_le_tsum_norm he).trans ((he.tsum_le_tsum (dominated F a ξ) hs).trans hm)

noncomputable def scalar (δ α : ℚ) : ℂ :=
  (exp (-π * (δ : ℝ)) : ℂ) * Poisson.e (α : ℝ)

theorem norm_scalar {δ : ℚ} (hd : 0 ≤ δ) (α : ℚ) : ‖scalar δ α‖ ≤ 1 := by
  rw [scalar, norm_mul, Poisson.norm_e, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (Rat.cast_nonneg.mpr hd)

open DuplicationTable (times unit factor)

/-- The phase and real Gaussian are first approximated on a slightly finer grid. -/
def gain (δ α : ℚ) (p : ℕ) : ℚ × ℚ :=
  times (factor (p+4) δ) (unit (p+4) α)

theorem gain_error {δ : ℚ} (hd : 0 ≤ δ) (α : ℚ) (p : ℕ) :
    ‖value (gain δ α p) - scalar δ α‖ ≤ eps p := by
  have hu : ‖value (unit (p+4) α) - Poisson.e (α : ℝ)‖ ≤ eps (p+4) := by
    rw [norm_sub_rev, Poisson.e, Complex.ofReal_ratCast]
    exact DuplicationTable.unit_error _ _
  have hf : ‖((factor (p+4) δ : ℝ) : ℂ) - (exp (-π * (δ : ℝ)) : ℂ)‖ ≤ eps (p+4) := by
    rw [norm_sub_rev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact DuplicationTable.factor_error _ hd
  have hx : ‖(exp (-π * (δ : ℝ)) : ℂ)‖ ≤ (2 : ℝ)^0 := by
    rw [pow_zero, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (Rat.cast_nonneg.mpr hd)
  have hy : ‖Poisson.e (α : ℝ)‖ ≤ (2 : ℝ)^0 := by simp
  rw [gain, DuplicationTable.value_times, scalar]
  exact (PairNode.product_error (T := p) (by omega) hx hy hf hu).trans
    (Precision.eps_anti (by omega))

end DLog.SquareSeries
