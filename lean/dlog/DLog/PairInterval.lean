import DLog.AnalyticSums
import DLog.Finest
import DLog.PairProducts
import DLog.Precision
import DLog.Sparse

/-!
# Signed dyadic windows for a single interval

The jump of the interval indicator is half a lattice step from every sample.
Translating a Gaussian tail bounds the error of each smoothed jump. The
coarse window and both signed detail windows then telescope to the smoothed
interval at the final scale.
-/

noncomputable section

namespace DLog.PairInterval

open Real MeasureTheory Set
open DLog.Plackett (Φ)
open DLog.Boundary (interval leftEnd scale)
open DLog.PairProducts (m A levels Axis)
open DLog.Precision (eps)

variable {b L : ℕ} {s a : ℝ}

/-- Reflection in zero exchanges the two Gaussian tails. -/
theorem phi_reflect (t : ℝ) : Φ t + Φ (-t) = 1 := by
  have h := integrable_exp_neg_mul_sq pi_pos
  have he := intervalIntegral.integral_Iic_add_Ioi (b := t) h.integrableOn h.integrableOn
  rw [integral_gaussian, div_self pi_pos.ne', sqrt_one] at he
  unfold Φ
  rw [← integral_comp_neg_Ioi]
  simpa only [neg_sq] using he

/-- Translate the negative tail to the negative half-line. -/
theorem phi_tail {t : ℝ} (ht : 0 ≤ t) : Φ (-t) ≤ exp (-π * t ^ 2) / 2 := by
  let f := fun u : ℝ => exp (-π * u ^ 2)
  have hf : Integrable f := integrable_exp_neg_mul_sq pi_pos
  have he : Φ (-t) = ∫ u in Iic (0 : ℝ), f (u - t) := by
    change (∫ u in Iic (-t), f u) = _
    rw [← integral_indicator measurableSet_Iic, ← integral_sub_right_eq_self _ t,
      ← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    simp only [indicator, mem_Iic, show u - t ≤ -t ↔ u ≤ 0 by constructor <;> intro <;> linarith]
  rw [he]
  calc
    _ ≤ ∫ u in Iic (0 : ℝ), exp (-π * t ^ 2) * f u := by
      apply setIntegral_mono_on (hf.comp_sub_right t).integrableOn
        (hf.const_mul _).integrableOn measurableSet_Iic
      intro u hu
      have hu' : u ≤ 0 := hu
      simp only [f, ← exp_add, exp_le_exp]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg pi_pos.le ht) hu']
    _ = _ := by
      rw [integral_const_mul]
      change exp _ * Φ 0 = _
      rw [Plackett.Phi_zero]
      ring

private def jump (z x : ℤ) : ℝ := if z ≤ x then 1 else 0

private def smooth (z : ℤ) (s : ℝ) (x : ℤ) : ℝ :=
  Φ (((x : ℝ) - leftEnd z) / s)

private theorem jump_error (hs : 0 < s) (z x : ℤ) :
    |jump z x - smooth z s x| ≤ Gaussian.G s (leftEnd z) x / 2 := by
  let t := ((x : ℝ) - leftEnd z) / s
  have hpos (u : ℝ) : 0 ≤ Φ u := integral_nonneg fun _ => exp_nonneg _
  have hG : Gaussian.G s (leftEnd z) x = exp (-π * t ^ 2) := by
    rw [Gaussian.G, show t = _ from rfl, div_pow, mul_div_assoc]
  rw [hG]
  change |jump z x - Φ t| ≤ _
  by_cases h : z ≤ x
  · have ht : 0 ≤ t := by
      have h' : (z : ℝ) ≤ x := by exact_mod_cast h
      exact div_nonneg (by unfold leftEnd; linarith) hs.le
    rw [jump, if_pos h, sub_eq_iff_eq_add'.mpr (phi_reflect t).symm, abs_of_nonneg (hpos _)]
    exact phi_tail ht
  · have ht : 0 ≤ -t := by
      have h' : (x : ℝ) + 1 ≤ z := by exact_mod_cast (show x + 1 ≤ z by omega)
      exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by unfold leftEnd; linarith) hs.le)
    rw [jump, if_neg h, zero_sub, abs_neg, abs_of_nonneg (hpos _)]
    simpa only [neg_neg, neg_sq] using phi_tail ht

private theorem grid_mass (ha : 1 ≤ a) (hs : 0 < s) (hsa : s * a ≤ 1 / 2) (z : ℤ) :
    (∑' x : ℤ, Gaussian.G s (leftEnd z) x) ≤ 3 * exp (-π * a ^ 2) := by
  have he : s ≤ a := calc
    s ≤ s * a := le_mul_of_one_le_right hs.le ha
    _ ≤ 1 / 2 := hsa
    _ ≤ a := by linarith
  have h := Boundary.two_tails (Gaussian.G_summable hs (leftEnd z))
    (fun _ => (Gaussian.G_pos _ _ _).le) z 0 (exp_pos (-π * a ^ 2)).le
  have hl (k : ℕ) : Gaussian.G s (leftEnd z) (↑(z - 1 - (k : ℤ))) ≤
      exp (-π * a ^ 2) * (1 / 4) ^ k := by
    apply Boundary.gaussian_tail_le hs he k
    unfold leftEnd
    push_cast
    exact le_trans (by linarith) (neg_le_abs _)
  have hr (k : ℕ) : Gaussian.G s (leftEnd z) (↑(z + (↑(0 : ℕ) : ℤ) + k)) ≤
      exp (-π * a ^ 2) * (1 / 4) ^ k := by
    apply Boundary.gaussian_tail_le hs he k
    unfold leftEnd
    push_cast
    exact le_trans (by linarith) (le_abs_self _)
  simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using (abs_le.mp (h hl hr)).2

private def residual (z : ℤ) (s : ℝ) (x : ℤ) : ℂ := (jump z x - smooth z s x : ℝ)

private theorem residual_l1 (ha : 1 ≤ a) (hs : 0 < s) (hsa : s * a ≤ 1 / 2) (z : ℤ) :
    Sparse.L1Bound (residual z s) (3 * exp (-π * a ^ 2) / 2) := by
  intro S
  calc
    _ ≤ ∑ x ∈ S, Gaussian.G s (leftEnd z) x / 2 := by
      apply Finset.sum_le_sum
      intro x _
      rw [residual, Complex.norm_real, Real.norm_eq_abs]
      exact jump_error hs z x
    _ ≤ _ := by
      rw [← Finset.sum_div]
      have h := (Gaussian.G_summable hs (leftEnd z)).sum_le_tsum S
        (fun _ _ => (Gaussian.G_pos _ _ _).le)
      exact div_le_div_of_nonneg_right (h.trans (grid_mass ha hs hsa z)) (by norm_num)

/-- The difference of the smoothed jumps at the two half-integer endpoints. -/
def smoothed (z : ℤ) (L : ℕ) (s : ℝ) (x : ℤ) : ℂ :=
  (smooth z s x - smooth (z + L) s x : ℝ)

private theorem interval_residual (z : ℤ) (L : ℕ) (s : ℝ) (x : ℤ) :
    Sparse.indicator (interval z L) x - smoothed z L s x =
      residual z s x - residual (z + L) s x := by
  have he : Sparse.indicator (interval z L) x = (jump z x - jump (z + L) x : ℝ) := by
    simp only [Sparse.indicator, interval, Finset.mem_Ico, jump]
    split_ifs <;> first | omega | norm_num
  rw [he, smoothed, residual, residual]
  push_cast
  ring

/-- A uniform absolute error for the whole integer line. -/
theorem smoothed_l1 (ha : 1 ≤ a) (hs : 0 < s) (hsa : s * a ≤ 1 / 2)
    (z : ℤ) (L : ℕ) :
    Sparse.L1Bound (fun x => Sparse.indicator (interval z L) x - smoothed z L s x)
      (3 * exp (-π * a ^ 2)) := by
  simp only [interval_residual]
  exact ((residual_l1 ha hs hsa z).sub (residual_l1 ha hs hsa (z + L))).mono (by linarith)

/-- At the last dyadic level the endpoint margin is at least `A` widths. -/
theorem last_scale (b L : ℕ) : scale L (levels b L) * A b ≤ 1 / 2 := by
  rw [Boundary.scale, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  have h : 2 * (A b : ℝ) * L ≤ (2 : ℝ) ^ levels b L := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2 * A b * L)
  linarith

theorem A_pos (b : ℕ) : 0 < A b := by
  unfold PairProducts.A
  positivity

theorem last_precision (b : ℕ) : 3 * exp (-π * (A b : ℝ) ^ 2) ≤ eps (m b) := by
  have hm : (m b : ℝ) ≤ (A b : ℝ) ^ 2 := by exact_mod_cast (PairProducts.A_spec b).1
  have ha : 1 ≤ (A b : ℝ) := by exact_mod_cast A_pos b
  have hp : (↑(m b + 2) : ℝ) ≤ π * (A b : ℝ) ^ 2 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg (A b : ℝ))]
  have h := Gaussian.exp_neg_le_two_pow_inv hp
  rw [neg_mul, Precision.eps, one_div, inv_pow]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
  rw [pow_add, mul_inv_rev]
  nlinarith [show 0 ≤ ((2 : ℝ) ^ m b)⁻¹ by positivity]

/-- The actual finest interval used in the paired expansion. -/
def approx (b : ℕ) (z : ℤ) (L : ℕ) : ℤ → ℂ :=
  smoothed z L (scale L (levels b L))

theorem approx_l1 (b : ℕ) (z : ℤ) (hL : 0 < L) :
    Sparse.L1Bound (fun x => Sparse.indicator (interval z L) x - approx b z L x)
      (eps (m b)) := by
  have ha : 1 ≤ (A b : ℝ) := by exact_mod_cast A_pos b
  exact (smoothed_l1 ha (Boundary.scale_pos hL _) (last_scale b L) z L).mono (last_precision b)

/-! ## The signed axis index -/

/-- An absent index represents the coarse width. Fine indices start at level one. -/
def level : Axis b L → ℕ
  | none => 0
  | some (_, j) => j.val + 1

def width (g : Axis b L) : ℝ := scale L (level g)

/-- A true endpoint bit selects the upper endpoint with negative sign. -/
def endpoint (z : ℤ) : Axis b L → ℤ
  | none => z
  | some (right, _) => if right then z + L else z

def center (z : ℤ) (g : Axis b L) : ℝ := leftEnd (endpoint z g)

def sign : Axis b L → ℂ
  | none => 1
  | some (right, _) => if right then -1 else 1

theorem sign_norm (g : Axis b L) : ‖sign g‖ = 1 := by
  rcases g with _ | ⟨r, j⟩
  · simp [sign]
  · cases r <;> simp [sign]

theorem level_le (g : Axis b L) : level g ≤ levels b L := by
  rcases g with _ | ⟨r, j⟩
  · exact Nat.zero_le _
  · exact j.isLt

/-- All widths lie in the interval required by the paired quadrature. -/
theorem width_bounds (hL : 0 < L) (g : Axis b L) :
    1 / (4 * (A b : ℝ)) < width g ∧ width g ≤ L := by
  have hA := A_pos b
  have h : 1 < 2 * A b * L := by nlinarith
  have hp : 2 ^ level g < 4 * A b * L := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (level_le g)).trans_lt ?_
    exact (Boundary.pow_clog_lt (by decide : 1 < 2) h).trans_eq (by ring)
  rw [width, Boundary.scale, div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
    mul_comm (L : ℝ)]
  exact ⟨by exact_mod_cast hp, div_le_self (by positivity) (one_le_pow₀ (by norm_num))⟩

theorem width_pos (hL : 0 < L) (g : Axis b L) : 0 < width g := Boundary.scale_pos hL _

/-- The algebraic sign is kept outside the local window function. -/
def signed (z x : ℤ) (g : Axis b L) : ℂ :=
  sign g * (AnalyticSums.window g.isSome (((x : ℝ) - center z g) / width g) : ℂ)

private theorem coarse (b : ℕ) (z x : ℤ) (hL : 0 < L) :
    signed z x (none : Axis b L) = smoothed z L (scale L 0) x := by
  have h : ((x : ℝ) - leftEnd z) / scale L 0 - 1 =
      ((x : ℝ) - leftEnd (z + L)) / scale L 0 := by
    have hp : (L : ℝ) ≠ 0 := by positivity
    simp only [Boundary.scale, pow_zero, div_one, Boundary.leftEnd]
    push_cast
    field_simp
    ring
  simp [signed, sign, center, endpoint, width, level, AnalyticSums.window,
    AnalyticSums.lowerArgument, smoothed, smooth, h]

private theorem fine (z x : ℤ) (L j : ℕ) :
    AnalyticSums.window true (((x : ℝ) - leftEnd z) / scale L (j + 1)) =
      smooth z (scale L (j + 1)) x - smooth z (scale L j) x := by
  simp only [smooth, AnalyticSums.window, AnalyticSums.lowerArgument, if_true,
    Boundary.scale_succ L j]
  rw [div_div, mul_comm 2]

private theorem two_endpoints (z x : ℤ) (j : Fin (levels b L)) :
    signed z x (some (true, j) : Axis b L) + signed z x (some (false, j) : Axis b L) =
      smoothed z L (scale L (j.val + 1)) x - smoothed z L (scale L j.val) x := by
  simp only [signed, sign, center, endpoint, width, level, Option.isSome_some,
    if_true, Bool.false_eq_true, if_false, fine, smoothed]
  push_cast
  ring

/-- The coarse term and the two signs at each level give the finest
smoothed interval exactly. -/
theorem signed_sum (b : ℕ) (z x : ℤ) (hL : 0 < L) :
    (∑ g : Axis b L, signed z x g) = approx b z L x := by
  rw [Fintype.sum_option, coarse b z x hL, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  simp_rw [two_endpoints]
  let f := fun j => smoothed z L (scale L j) x
  change f 0 + (∑ j : Fin (levels b L), (f (j.val + 1) - f j.val)) = f (levels b L)
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j + 1) - f j), Finset.sum_range_sub]
  abel

end DLog.PairInterval
