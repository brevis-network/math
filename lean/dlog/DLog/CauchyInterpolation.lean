import Mathlib

/-!
# Cauchy interpolation and equidistant real nodes

We evaluate the Lagrange interpolant on `ℓ + 1` nodes. The Cauchy remainder
identity is valid even when the target coincides with one of the nodes.
The weight estimate for equally spaced real nodes also allows complex targets.
-/

noncomputable section

namespace DLog.CauchyInterpolation

open Finset Metric
open scoped Real

variable {ℓ : ℕ}

/-- Evaluation of the ordinary Lagrange basis at the target. -/
def weight (x : Fin (ℓ + 1) → ℂ) (j : Fin (ℓ + 1)) (z : ℂ) : ℂ :=
  (Lagrange.basis univ x j).eval z

/-- Evaluate the interpolating polynomial formed from the supplied values. -/
def interp (x y : Fin (ℓ + 1) → ℂ) (z : ℂ) : ℂ :=
  (Lagrange.interpolate univ x y).eval z

section Algebra

variable {x : Fin (ℓ + 1) → ℂ} {w z : ℂ}

theorem interp_eq_sum (x y : Fin (ℓ + 1) → ℂ) (z : ℂ) :
    interp x y z = ∑ j, weight x j z * y j := by
  simp only [interp, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, weight]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem interp_node (hx : Function.Injective x) (y : Fin (ℓ + 1) → ℂ)
    (j : Fin (ℓ + 1)) : interp x y (x j) = y j :=
  Lagrange.eval_interpolate_at_node y hx.injOn (mem_univ j)

theorem interp_degree_le (hx : Function.Injective x) (y : Fin (ℓ + 1) → ℂ) :
    (Lagrange.interpolate univ x y).degree ≤ ↑ℓ := by
  simpa only [card_univ, Fintype.card_fin, Nat.add_sub_cancel] using
    (Lagrange.degree_interpolate_le (s := univ) y hx.injOn)

/-- Exactness on polynomials of degree at most the number of nodes minus one. -/
theorem interp_exact (hx : Function.Injective x) (P : Polynomial ℂ)
    (hP : P.degree ≤ ↑ℓ) (z : ℂ) :
    interp x (fun j => P.eval (x j)) z = P.eval z := by
  have hd : P.degree < ↑(univ : Finset (Fin (ℓ + 1))).card := by
    rw [card_univ, Fintype.card_fin]
    exact hP.trans_lt (by exact_mod_cast Nat.lt_succ_self ℓ)
  rw [interp, ← Lagrange.eq_interpolate hx.injOn hd]

theorem weight_prod (x : Fin (ℓ + 1) → ℂ) (j : Fin (ℓ + 1)) (z : ℂ) :
    weight x j z =
      (∏ k ∈ univ.erase j, (z - x k)) / ∏ k ∈ univ.erase j, (x j - x k) := by
  simp only [weight, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    prod_mul_distrib, prod_inv_distrib, div_eq_inv_mul]

theorem sum_weight (hx : Function.Injective x) (z : ℂ) : ∑ j, weight x j z = 1 := by
  unfold weight
  rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hx.injOn univ_nonempty,
    Polynomial.eval_one]

private theorem weight_mul_sub (x : Fin (ℓ + 1) → ℂ) (j : Fin (ℓ + 1)) (z : ℂ) :
    weight x j z * (z - x j) =
      (∏ k, (z - x k)) / ∏ k ∈ univ.erase j, (x j - x k) := by
  rw [weight_prod, div_mul_eq_mul_div, prod_erase_mul univ (fun k => z - x k) (mem_univ j)]

/-- The ratio identity avoids division by a difference between the target
and a node, so the target can be a node. -/
private theorem weight_ratio (hw : ∀ j, w ≠ x j) (j : Fin (ℓ + 1)) (z : ℂ) :
    weight x j z * ((z - x j) / (w - x j)) =
      (∏ k, (z - x k) / (w - x k)) * weight x j w := by
  have hp : (∏ k, (w - x k)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hw k)
  rw [← mul_div_assoc, div_eq_iff (sub_ne_zero.mpr (hw j)), mul_assoc,
    weight_mul_sub, weight_mul_sub, prod_div_distrib, ← mul_div_assoc, div_mul_cancel₀ _ hp]

/-- Partial fractions for the interpolation error in the Cauchy kernel. -/
theorem partial_fraction (hx : Function.Injective x) (hw : ∀ j, w ≠ x j) (hwz : w ≠ z) :
    (w - z)⁻¹ - ∑ j, weight x j z * (w - x j)⁻¹ =
      (∏ j, (z - x j) / (w - x j)) * (w - z)⁻¹ := by
  calc
    _ = ∑ j, weight x j z * ((w - z)⁻¹ - (w - x j)⁻¹) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sum_weight hx, one_mul]
    _ = ∑ j, ((∏ k, (z - x k) / (w - x k)) * weight x j w) * (w - z)⁻¹ := by
      refine sum_congr rfl fun j _ => ?_
      have hd : (w - z)⁻¹ - (w - x j)⁻¹ =
          (z - x j) / (w - x j) * (w - z)⁻¹ := by
        have hz := sub_ne_zero.mpr hwz
        have hj := sub_ne_zero.mpr (hw j)
        field_simp
        ring
      rw [hd, ← weight_ratio hw, mul_assoc]
    _ = _ := by rw [← sum_mul, ← mul_sum, sum_weight hx, mul_one]

end Algebra

section Cauchy

variable {x : Fin (ℓ + 1) → ℂ} {F : ℂ → ℂ} {c w z a : ℂ} {M R r₀ D : ℝ}

private theorem sphere_separation (hw : w ∈ sphere c R) (ha : ‖a - c‖ ≤ r₀) :
    R - r₀ ≤ ‖w - a‖ := by
  rw [mem_sphere, dist_eq_norm] at hw
  linarith [norm_sub_le_norm_sub_add_norm_sub w a c]

private theorem sphere_ne (hw : w ∈ sphere c R) (ha : ‖a - c‖ < R) : w ≠ a := by
  rw [mem_sphere, dist_eq_norm] at hw
  rintro rfl
  exact ha.ne hw

private def kernel (F : ℂ → ℂ) (a w : ℂ) : ℂ := (w - a)⁻¹ * F w

private theorem kernel_integrable (hF : AnalyticOnNhd ℂ F (closedBall c R))
    (ha : ‖a - c‖ < R) : CircleIntegrable (kernel F a) c R := by
  apply ContinuousOn.circleIntegrable ((norm_nonneg _).trans ha.le)
  have h : ContinuousOn (fun w : ℂ => (w - a)⁻¹) (sphere c R) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun _ hw => sub_ne_zero.mpr (sphere_ne hw ha)
  exact h.mul (hF.differentiableOn.continuousOn.mono sphere_subset_closedBall)

private theorem kernel_integral (hF : AnalyticOnNhd ℂ F (closedBall c R))
    (ha : ‖a - c‖ < R) :
    (2 * π * Complex.I : ℂ)⁻¹ • (∮ w in C(c, R), kernel F a w) = F a := by
  have ha' : a ∈ ball c R := by rwa [mem_ball, dist_eq_norm]
  have h := hF.differentiableOn.diffContOnCl_ball (Set.Subset.refl _)
  exact h.two_pi_i_inv_smul_circleIntegral_sub_inv_smul ha'

/-- The interpolation remainder as a single normalized Cauchy integral. -/
theorem cauchy_remainder (hF : AnalyticOnNhd ℂ F (closedBall c R))
    (hx : Function.Injective x) (hnode : ∀ j, ‖x j - c‖ < R) (hz : ‖z - c‖ < R) :
    F z - interp x (F ∘ x) z =
      (2 * π * Complex.I : ℂ)⁻¹ • (∮ w in C(c, R),
        (∏ j, (z - x j) / (w - x j)) * (F w / (w - z))) := by
  have hR := (norm_nonneg _).trans hz.le
  let G : Fin (ℓ + 1) → ℂ → ℂ := fun j w => weight x j z * kernel F (x j) w
  have hG : ∀ j ∈ univ, CircleIntegrable (G j) c R :=
    fun j _ => (kernel_integrable hF (hnode j)).const_fun_smul (a := weight x j z)
  have hsum : (2 * π * Complex.I : ℂ)⁻¹ • (∮ w in C(c, R), ∑ j, G j w) =
      interp x (F ∘ x) z := by
    rw [circleIntegral.integral_fun_sum hG, smul_sum, interp_eq_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [G, Function.comp_apply]
    rw [circleIntegral.integral_const_mul, smul_eq_mul, mul_left_comm]
    exact congrArg (weight x j z * ·) (kernel_integral hF (hnode j))
  have heq : Set.EqOn (fun w => kernel F z w - ∑ j, G j w)
      (fun w => (∏ j, (z - x j) / (w - x j)) * (F w / (w - z))) (sphere c R) := by
    intro w hw
    simp only [G, kernel, div_eq_inv_mul, ← mul_assoc, ← sum_mul, ← sub_mul]
    rw [partial_fraction hx (fun j => sphere_ne hw (hnode j)) (sphere_ne hw hz)]
    simp only [div_eq_inv_mul]
  rw [← circleIntegral.integral_congr hR heq,
    circleIntegral.integral_sub (kernel_integrable hF hz) (CircleIntegrable.fun_sum univ hG),
    smul_sub, hsum, kernel_integral hF hz]

/-- Cauchy's interpolation estimate on a disk. The numerator bound `D` can
be the largest node-to-target distance or any common upper bound. -/
theorem cauchy_error (hF : AnalyticOnNhd ℂ F (closedBall c R))
    (hM : ∀ w ∈ closedBall c R, ‖F w‖ ≤ M)
    (hx : Function.Injective x) (hnodes : ∀ j, ‖x j - c‖ ≤ r₀) (hr : r₀ < R)
    (hz : ‖z - c‖ < R) (hD : ∀ j, ‖z - x j‖ ≤ D) :
    ‖F z - interp x (F ∘ x) z‖ ≤
      R * M / (R - ‖z - c‖) * (D / (R - r₀)) ^ (ℓ + 1) := by
  have hR := (norm_nonneg _).trans hz.le
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_closedBall_self hR))
  have hD₀ := (norm_nonneg _).trans (hD 0)
  have hden : 0 < R - r₀ := sub_pos.mpr hr
  have hprod (w : ℂ) (hw : w ∈ sphere c R) :
      ‖∏ j, (z - x j) / (w - x j)‖ ≤ (D / (R - r₀)) ^ (ℓ + 1) := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _j : Fin (ℓ + 1), D / (R - r₀) := by
        refine prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
        rw [norm_div]
        exact div_le_div₀ hD₀ (hD j) hden (sphere_separation hw (hnodes j))
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  have hbound (w : ℂ) (hw : w ∈ sphere c R) :
      ‖(∏ j, (z - x j) / (w - x j)) * (F w / (w - z))‖ ≤
        (D / (R - r₀)) ^ (ℓ + 1) * (M / (R - ‖z - c‖)) := by
    rw [norm_mul, norm_div]
    exact mul_le_mul (hprod w hw)
      (div_le_div₀ hM₀ (hM w (sphere_subset_closedBall hw)) (sub_pos.mpr hz)
        (sphere_separation hw le_rfl)) (by positivity) (by positivity)
  rw [cauchy_remainder hF hx (fun j => (hnodes j).trans_lt hr) hz]
  exact (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR hbound).trans_eq
    (by ring)

end Cauchy

section Spacing

/-- The nodes `a, a + s, ..., a + ℓs` on the real axis. -/
def realNodes (ℓ : ℕ) (a s : ℝ) (j : Fin (ℓ + 1)) : ℂ :=
  ((a + s * j.val : ℝ) : ℂ)

variable {a s D : ℝ} {z : ℂ}

theorem realNodes_injective (ℓ : ℕ) (a : ℝ) (hs : 0 < s) :
    Function.Injective (realNodes ℓ a s) := by
  intro i j he
  unfold realNodes at he
  apply Fin.ext
  exact_mod_cast mul_left_cancel₀ hs.ne' (add_left_cancel (Complex.ofReal_injective he))

theorem realNodes_dist (a : ℝ) (hs : 0 < s) (i j : Fin (ℓ + 1)) :
    ‖realNodes ℓ a s i - realNodes ℓ a s j‖ = s * |(i.val : ℝ) - j.val| := by
  rw [realNodes, realNodes, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hs]

private theorem dist_prod_nat (j : ℕ) (hj : j ≤ ℓ) :
    (∏ k ∈ range (ℓ + 1), if k = j then (1 : ℝ) else |(j : ℝ) - k|) =
      (j.factorial : ℝ) * (ℓ - j).factorial := by
  let f (k : ℕ) := if k = j then (1 : ℝ) else |(j : ℝ) - k|
  have hleft : ∏ k ∈ range j, f k = (j.factorial : ℝ) := by
    rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl fun k hk => ?_
    have hkj := mem_range.mp hk
    unfold f
    rw [if_neg hkj.ne, Nat.cast_sub hkj.le,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkj.le))]
  have hright : ∏ k ∈ range (ℓ - j), f (j + 1 + k) = ((ℓ - j).factorial : ℝ) := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    refine prod_congr rfl fun k _ => ?_
    unfold f
    rw [if_neg (by omega : j + 1 + k ≠ j),
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (by omega : j ≤ j + 1 + k)))]
    push_cast
    ring
  change (∏ k ∈ range (ℓ + 1), f k) = _
  rw [show ℓ + 1 = (j + 1) + (ℓ - j) by omega, prod_range_add, prod_range_succ,
    hleft, hright, show f j = 1 by simp [f], mul_one]

private theorem dist_prod (j : Fin (ℓ + 1)) :
    (∏ k ∈ univ.erase j, |(j.val : ℝ) - k.val|) =
      (j.val.factorial : ℝ) * (ℓ - j.val).factorial := by
  let f (k : ℕ) := if k = j.val then (1 : ℝ) else |(j.val : ℝ) - k|
  calc
    _ = ∏ k : Fin (ℓ + 1), f k.val := by
      rw [← prod_erase_mul univ (fun k : Fin (ℓ + 1) => f k.val) (mem_univ j),
        show f j.val = 1 by simp [f], mul_one]
      exact prod_congr rfl fun k hk => (if_neg (mt Fin.ext (mem_erase.mp hk).1)).symm
    _ = ∏ k ∈ range (ℓ + 1), f k := Fin.prod_univ_eq_prod_range f _
    _ = _ := dist_prod_nat j.val (Nat.le_of_lt_succ j.isLt)

/-- The exact denominator at node number `j`, including both endpoint cases. -/
theorem denominator_norm (a : ℝ) (hs : 0 < s) (j : Fin (ℓ + 1)) :
    ‖∏ k ∈ univ.erase j, (realNodes ℓ a s j - realNodes ℓ a s k)‖ =
      s ^ ℓ * ((j.val.factorial : ℝ) * (ℓ - j.val).factorial) := by
  rw [norm_prod]
  simp_rw [realNodes_dist a hs]
  rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, dist_prod]

theorem weight_le_choose (hs : 0 < s)
    (hD : ∀ j, ‖z - realNodes ℓ a s j‖ ≤ D) (j : Fin (ℓ + 1)) :
    ‖weight (realNodes ℓ a s) j z‖ ≤
      (D / s) ^ ℓ / (ℓ.factorial : ℝ) * (ℓ.choose j.val : ℝ) := by
  have hnum : ‖∏ k ∈ univ.erase j, (z - realNodes ℓ a s k)‖ ≤ D ^ ℓ := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _k ∈ univ.erase j, D :=
        prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => hD k
      _ = _ := by
        rw [prod_const, card_erase_of_mem (mem_univ _), card_univ,
          Fintype.card_fin, Nat.add_sub_cancel]
  rw [weight_prod, norm_div, denominator_norm a hs]
  apply (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
  rw [div_pow, Nat.cast_choose ℝ (Nat.le_of_lt_succ j.isLt)]
  field_simp

/-- Absolute sum of Lagrange weights on an equidistant real grid, for an
arbitrary complex target, including extrapolation off the real axis. -/
theorem sum_norm_weight_le (hs : 0 < s)
    (hD : ∀ j, ‖z - realNodes ℓ a s j‖ ≤ D) :
    (∑ j, ‖weight (realNodes ℓ a s) j z‖) ≤ (2 * D / s) ^ ℓ / ℓ.factorial := by
  have hchoose : (∑ j : Fin (ℓ + 1), (ℓ.choose j.val : ℝ)) = 2 ^ ℓ := by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (Nat.choose ℓ), Nat.sum_range_choose]
    push_cast
    rfl
  apply (sum_le_sum (s := univ) (fun j _ => weight_le_choose hs hD j)).trans_eq
  rw [← mul_sum, hchoose, div_pow, div_pow, mul_pow]
  ring

end Spacing

section Perturbation

variable {a s D ε M r₀ R : ℝ} {c z : ℂ} {F : ℂ → ℂ}

/-- A uniform absolute perturbation of the samples is amplified by at most
the sum of the absolute values of the weights. -/
theorem interp_perturbation (x : Fin (ℓ + 1) → ℂ) (z : ℂ)
    {y y' : Fin (ℓ + 1) → ℂ} (he : ∀ j, ‖y j - y' j‖ ≤ ε) :
    ‖interp x y z - interp x y' z‖ ≤ (∑ j, ‖weight x j z‖) * ε := by
  rw [interp_eq_sum, interp_eq_sum, ← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (he j) (norm_nonneg _)

theorem realNodes_perturbation (hs : 0 < s)
    (hD : ∀ j, ‖z - realNodes ℓ a s j‖ ≤ D)
    {y y' : Fin (ℓ + 1) → ℂ} (he : ∀ j, ‖y j - y' j‖ ≤ ε) :
    ‖interp (realNodes ℓ a s) y z - interp (realNodes ℓ a s) y' z‖ ≤
      (2 * D / s) ^ ℓ / ℓ.factorial * ε :=
  (interp_perturbation _ _ he).trans
    (mul_le_mul_of_nonneg_right (sum_norm_weight_le hs hD) ((norm_nonneg _).trans (he 0)))

/-- Total error with noisy samples on a real arithmetic progression. -/
theorem realNodes_error (hF : AnalyticOnNhd ℂ F (closedBall c R))
    (hM : ∀ w ∈ closedBall c R, ‖F w‖ ≤ M) (hs : 0 < s)
    (hnodes : ∀ j, ‖realNodes ℓ a s j - c‖ ≤ r₀) (hr : r₀ < R)
    (hz : ‖z - c‖ < R) (hD : ∀ j, ‖z - realNodes ℓ a s j‖ ≤ D)
    {y : Fin (ℓ + 1) → ℂ} (he : ∀ j, ‖F (realNodes ℓ a s j) - y j‖ ≤ ε) :
    ‖F z - interp (realNodes ℓ a s) y z‖ ≤
      R * M / (R - ‖z - c‖) * (D / (R - r₀)) ^ (ℓ + 1) +
        (2 * D / s) ^ ℓ / ℓ.factorial * ε := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (interp (realNodes ℓ a s) (F ∘ realNodes ℓ a s) z) _).trans ?_
  exact add_le_add (cauchy_error hF hM (realNodes_injective ℓ a hs) hnodes hr hz hD)
    (realNodes_perturbation hs hD he)

end Perturbation

section Grid

variable {a r₀ M R ε : ℝ} {z : ℂ} {F : ℂ → ℂ}

/-- The grid subdividing `[a, a + r₀]` into `ℓ` equal subintervals. -/
def grid (ℓ : ℕ) (a r₀ : ℝ) := realNodes ℓ a (r₀ / ℓ)

theorem grid_radius (a : ℝ) (hr : 0 < r₀) (hℓ : 0 < ℓ) (j : Fin (ℓ + 1)) :
    ‖grid ℓ a r₀ j - (a : ℂ)‖ ≤ r₀ := by
  have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hj : (j.val : ℝ) ≤ ℓ := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  rw [grid, realNodes, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ r₀ / ℓ)).trans_eq
    (div_mul_cancel₀ _ hℓ'.ne')

/-- The elementary bound `ℓ^ℓ / ℓ! ≤ exp(ℓ)` converts the factorial
estimate into a geometric one for a grid of fixed extent. -/
theorem grid_weight_bound {D : ℝ} (hr : 0 < r₀) (hℓ : 0 < ℓ)
    (hD : ∀ j, ‖z - grid ℓ a r₀ j‖ ≤ D) :
    (∑ j, ‖weight (grid ℓ a r₀) j z‖) ≤ (2 * D / r₀ * Real.exp 1) ^ ℓ := by
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have he := Real.exp_nat_mul 1 ℓ
  rw [mul_one] at he
  have hn : 2 * D / (r₀ / ℓ) = 2 * D / r₀ * ℓ := by rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  refine (sum_norm_weight_le (by positivity : 0 < r₀ / ℓ) hD).trans ?_
  rw [hn, mul_pow, mul_div_assoc, mul_pow, ← he]
  exact mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp ℓ (Nat.cast_nonneg _) ℓ) (by positivity)

/-- A binary bound on the amplification, used in both extrapolations. -/
theorem grid_weight_pow {D : ℝ} {k : ℕ} (hr : 0 < r₀) (hℓ : 0 < ℓ)
    (hD : ∀ j, ‖z - grid ℓ a r₀ j‖ ≤ D) (hk : 2 * D / r₀ * 3 ≤ (2 : ℝ) ^ k) :
    (∑ j, ‖weight (grid ℓ a r₀) j z‖) ≤ 2 ^ (k * ℓ) := by
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  apply (grid_weight_bound hr hℓ hD).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (by positivity)).trans hk) _

/-- A disk centered at the left endpoint needs only the radius of the
grid and the target distance to control every numerator. -/
theorem grid_error {k : ℕ} (hℓ : 0 < ℓ)
    (hF : AnalyticOnNhd ℂ F (closedBall (a : ℂ) R))
    (hM : ∀ w ∈ closedBall (a : ℂ) R, ‖F w‖ ≤ M)
    (hr : 0 < r₀) (hrR : r₀ < R) (hz : ‖z - (a : ℂ)‖ < R)
    (hk : 2 * (‖z - (a : ℂ)‖ + r₀) / r₀ * 3 ≤ (2 : ℝ) ^ k)
    {y : Fin (ℓ + 1) → ℂ} (he : ∀ j, ‖F (grid ℓ a r₀ j) - y j‖ ≤ ε) :
    ‖F z - interp (grid ℓ a r₀) y z‖ ≤
      R * M / (R - ‖z - (a : ℂ)‖) * ((‖z - (a : ℂ)‖ + r₀) / (R - r₀)) ^ (ℓ + 1) +
        2 ^ (k * ℓ) * ε := by
  have hD (j : Fin (ℓ + 1)) : ‖z - grid ℓ a r₀ j‖ ≤ ‖z - (a : ℂ)‖ + r₀ := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (a : ℂ) _).trans
    rw [norm_sub_rev (a : ℂ) (grid _ _ _ j)]
    exact add_le_add le_rfl (grid_radius a hr hℓ j)
  have hx : Function.Injective (grid ℓ a r₀) := realNodes_injective ℓ a (by positivity)
  have hn := (norm_nonneg _).trans (he 0)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (interp (grid ℓ a r₀) (F ∘ grid ℓ a r₀) z) _).trans ?_
  refine add_le_add (cauchy_error hF hM hx (grid_radius a hr hℓ) hrR hz hD) ?_
  exact (interp_perturbation (grid ℓ a r₀) z (y := F ∘ grid ℓ a r₀) he).trans
    (mul_le_mul_of_nonneg_right (grid_weight_pow hr hℓ hD hk) hn)

end Grid

/-! ## The two extrapolation parameters

The function bounds on the two disks and the absolute sample accuracies
are inputs here. The grid geometry and the amplification bounds follow
from the preceding theorems.
-/

section Parameters

private theorem scale_half {j m n : ℕ} (h : j + m ≤ n) :
    (2 : ℝ) ^ j * (1 / 2) ^ n ≤ (1 / 2) ^ m := by
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h)
    (by positivity : 0 ≤ (2 : ℝ) ^ j)).trans_eq
  rw [pow_add, ← mul_assoc, ← mul_pow]
  norm_num

private theorem two_errors {m n : ℕ} (h : m + 1 < n) :
    (1 / 2 : ℝ) ^ n + (1 / 2) ^ n < (1 / 2) ^ m := by
  rw [← two_mul]
  calc
    _ < 2 * (1 / 2 : ℝ) ^ (m + 1) :=
      mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h)
        (by norm_num)
    _ = _ := by rw [pow_succ]; ring

private theorem ratio_power {ρ : ℝ} {n t : ℕ} (m : ℕ) (h₀ : 0 ≤ ρ)
    (h₁ : ρ ≤ 1) (h : ρ ^ n ≤ (1 / 2 : ℝ) ^ t) :
    ρ ^ (n * m + 1) ≤ (1 / 2 : ℝ) ^ (t * m) := by
  rw [pow_succ, pow_mul, pow_mul]
  exact (mul_le_of_le_one_right (by positivity) h₁).trans
    (pow_le_pow_left₀ (by positivity) h _)

variable {L b B : ℕ} {F : ℂ → ℂ}

private theorem damping_tail (hL : 0 < L) (hb : b ≤ L) :
    33 * (2 : ℝ) ^ (10 * b) * (129 / 131) ^ (8192 * L + 1) ≤
      (1 / 2 : ℝ) ^ (112 * L) := by
  have h₁ : 33 * (2 : ℝ) ^ (10 * b) ≤ 2 ^ (6 + 10 * b) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h₂ : (129 / 131 : ℝ) ^ (8192 * L + 1) ≤ (1 / 2) ^ (128 * L) := by
    have h : (129 / 131 : ℝ) ^ 64 ≤ (1 / 2) ^ 1 := by norm_num
    rw [show 8192 * L = 64 * (128 * L) by omega]
    simpa only [one_mul] using ratio_power (128 * L) (by norm_num) (by norm_num) h
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans (scale_half (by omega))

/-- Extrapolate the common damping parameter to zero, using
`8192 L + 1` real nodes between `2` and `2 + 1/64`.
Here `L` is the manuscript's precision parameter λ. -/
theorem damping_error (hL : 0 < L) (hb : b ≤ L)
    (hF : AnalyticOnNhd ℂ F (closedBall 2 (33 / 16)))
    (hM : ∀ w ∈ closedBall 2 (33 / 16), ‖F w‖ ≤ 2 ^ (10 * b))
    {y : Fin (8192 * L + 1) → ℂ}
    (he : ∀ j, ‖F (grid (8192 * L) 2 (1 / 64) j) - y j‖ ≤
      (1 / 2 : ℝ) ^ (2 ^ 20 * L / 8)) :
    ‖F 0 - interp (grid (8192 * L) 2 (1 / 64)) y 0‖ < (1 / 2 : ℝ) ^ (109 * L) := by
  have hn : ‖(0 : ℂ) - ((2 : ℝ) : ℂ)‖ = 2 := by norm_num
  have h := grid_error (a := 2) (z := 0) (k := 10) (ℓ := 8192 * L) (F := F)
    (R := 33 / 16) (M := 2 ^ (10 * b)) (r₀ := 1 / 64) (by omega)
    (by simpa only [Complex.ofReal_ofNat] using hF)
    (by simpa only [Complex.ofReal_ofNat] using hM)
    (by norm_num) (by norm_num) (by rw [hn]; norm_num) (by rw [hn]; norm_num) he
  have hfac (m : ℝ) : 33 / 16 * m / (33 / 16 - 2) = 33 * m := by ring
  rw [hn, hfac, show ((2 : ℝ) + 1 / 64) / (33 / 16 - 1 / 64) = 129 / 131 by norm_num] at h
  have he' : (2 : ℝ) ^ (10 * (8192 * L)) * (1 / 2) ^ (2 ^ 20 * L / 8) ≤
      (1 / 2) ^ (112 * L) := by
    apply scale_half
    norm_num
    omega
  exact h.trans_lt ((add_le_add (damping_tail hL hb) he').trans_lt (two_errors (by omega)))

private theorem imaginary_tail (hB : 20 * b + 1 ≤ B) :
    2 * (2 : ℝ) ^ (20 * b) * (5 / 7) ^ (64 * B + 1) ≤ (1 / 2 : ℝ) ^ (23 * B) := by
  have h : (5 / 7 : ℝ) ^ 64 ≤ (1 / 2) ^ 24 := by norm_num
  have h₂ := ratio_power B (by norm_num) (by norm_num) h
  rw [← pow_succ' (2 : ℝ)]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (scale_half (by omega))

/-- Extrapolate the common complex parameter to `I` using `64 B + 1`
real nodes between `0` and `1/4`. The required condition on `B` holds
in particular for `B = 2^20 L` with `L ≥ max b 1`. -/
theorem imaginary_error (hB : 20 * b + 1 ≤ B)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 2))
    (hM : ∀ w ∈ closedBall 0 2, ‖F w‖ ≤ 2 ^ (20 * b))
    {y : Fin (64 * B + 1) → ℂ}
    (he : ∀ j, ‖F (grid (64 * B) 0 (1 / 4) j) - y j‖ ≤ (1 / 2 : ℝ) ^ (384 * B)) :
    ‖F Complex.I - interp (grid (64 * B) 0 (1 / 4)) y Complex.I‖ <
      (1 / 2 : ℝ) ^ (19 * B) := by
  have hn : ‖Complex.I - ((0 : ℝ) : ℂ)‖ = 1 := by simp
  have h := grid_error (a := 0) (z := Complex.I) (k := 5) (ℓ := 64 * B) (F := F)
    (R := 2) (M := 2 ^ (20 * b)) (r₀ := 1 / 4) (by omega)
    (by simpa only [Complex.ofReal_zero] using hF)
    (by simpa only [Complex.ofReal_zero] using hM)
    (by norm_num) (by norm_num) (by rw [hn]; norm_num) (by rw [hn]; norm_num) he
  rw [hn, show (2 : ℝ) - 1 = 1 by norm_num, div_one,
    show ((1 : ℝ) + 1 / 4) / (2 - 1 / 4) = 5 / 7 by norm_num] at h
  have he' : (2 : ℝ) ^ (5 * (64 * B)) * (1 / 2) ^ (384 * B) ≤
      (1 / 2) ^ (23 * B) := scale_half (by omega)
  exact h.trans_lt ((add_le_add (imaginary_tail hB) he').trans_lt (two_errors (by omega)))

end Parameters

end DLog.CauchyInterpolation

end
