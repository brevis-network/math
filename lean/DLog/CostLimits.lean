import DLog.Cost

/-!
# Leading terms for the rounded parameters

The parameter limits are unconditional. A bound on the number of operations
is an explicit hypothesis of the final implication.
-/

namespace DLog.Cost

open Filter
open scoped Topology

noncomputable section

variable {c n : ℕ}

private theorem log_pos (hn : 2 ≤ n) : 0 < Real.logb 2 n :=
  Real.logb_pos (by norm_num) (by exact_mod_cast hn : (1 : ℝ) < n)

theorem X_pos (hn : 2 ≤ n) : 0 < X n :=
  Real.sqrt_pos.mpr (mul_pos (by positivity) (log_pos hn))

theorem X_sq (hn : 2 ≤ n) : X n ^ 2 = n * Real.logb 2 n :=
  Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (log_pos hn).le)

theorem log_tendsto : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop

theorem clog_ratio_tendsto :
    Tendsto (fun n : ℕ => (Nat.clog 2 n : ℝ) / Real.logb 2 n) atTop (𝓝 1) := by
  refine (tendsto_nat_ceil_div_atTop.comp log_tendsto).congr' ?_
  filter_upwards with n
  have he : ⌈Real.logb 2 n⌉₊ = Nat.clog 2 n := by
    simpa using Real.natCeil_logb_natCast 2 n
  simp only [Function.comp_apply, he]

theorem log_div_X_tendsto :
    Tendsto (fun n : ℕ => Real.logb 2 n / X n) atTop (𝓝 0) := by
  have h := ((Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hl := log_pos hn
  have hx := X_pos hn
  change Real.sqrt (Real.logb 2 n / n) = _
  have he : Real.logb 2 n / n = (Real.logb 2 n / X n) ^ 2 := by
    rw [div_pow, X_sq hn]
    field_simp
  rw [he, Real.sqrt_sq (by positivity)]

theorem clog_div_X_tendsto :
    Tendsto (fun n : ℕ => (Nat.clog 2 n : ℝ) / X n) atTop (𝓝 0) := by
  have h := clog_ratio_tendsto.mul log_div_X_tendsto
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [div_mul_div_cancel₀ (log_pos hn).ne']

theorem inv_X_tendsto : Tendsto (fun n : ℕ => (X n)⁻¹) atTop (𝓝 0) := by
  have h := log_div_X_tendsto.mul log_tendsto.inv_tendsto_atTop
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  change Real.logb 2 n / X n * (Real.logb 2 n)⁻¹ = _
  have hl := log_pos hn
  have hx := X_pos hn
  field_simp

/-- An additive rounding error smaller than one vanishes under a weight tending to zero. -/
private theorem ceiling_limit {a w : ℕ → ℝ} {z : ℝ}
    (ha : ∀ᶠ n in atTop, 0 ≤ a n) (hw : ∀ᶠ n in atTop, 0 ≤ w n)
    (hw0 : Tendsto w atTop (𝓝 0)) (haz : Tendsto (fun n => a n * w n) atTop (𝓝 z)) :
    Tendsto (fun n => (⌈a n⌉₊ : ℝ) * w n) atTop (𝓝 z) := by
  have hu := haz.add hw0
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' haz hu ?_ ?_
  · filter_upwards [hw] with n hw'
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hw'
  · filter_upwards [ha, hw] with n ha' hw'
    simpa only [add_mul, one_mul] using
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one ha').le hw'

/-- The integer dimension has the same normalized limit as its real optimum. -/
theorem dimension_limit (hc : 0 < c) :
    Tendsto (fun n : ℕ => (dimension n c : ℝ) * Real.logb 2 n / X n)
      atTop (𝓝 (Real.sqrt (8 / (c : ℝ)))) := by
  let a (n : ℕ) := Real.sqrt (8 * (n : ℝ) / (c * (Nat.clog 2 n : ℝ)))
  let w (n : ℕ) := Real.logb 2 n / X n
  have ha : ∀ᶠ n in atTop, 0 ≤ a n := Eventually.of_forall fun _ => Real.sqrt_nonneg _
  have hw : ∀ᶠ n in atTop, 0 ≤ w n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_nonneg (log_pos hn).le (X_pos hn).le
  have haz : Tendsto (fun n => a n * w n) atTop (𝓝 (Real.sqrt (8 / (c : ℝ)))) := by
    have h := ((tendsto_const_nhds (x := 8 / (c : ℝ))).div clog_ratio_tendsto one_ne_zero).sqrt
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hl := log_pos hn
    have he := (clog_bounds hn).1
    have hx := X_pos hn
    have heq : 8 / (c : ℝ) / ((Nat.clog 2 n : ℝ) / Real.logb 2 n) =
        8 * (n : ℝ) / (c * (Nat.clog 2 n : ℝ)) * (Real.logb 2 n / X n) ^ 2 := by
      rw [div_pow, X_sq hn]
      field_simp
    rw [Pi.div_apply, heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  refine (ceiling_limit ha hw log_div_X_tendsto haz).congr' ?_
  filter_upwards [eventually_ge_atTop 8] with n hn
  have hn' : 2 ≤ n := by omega
  rw [dimension_eq_ceilDigits hn' (hn.trans (Nat.le_mul_of_pos_left n hc)), ceilDigits_eq hn' hc,
    mul_div_assoc]

theorem ceilDiv_eq_ceil (n : ℕ) {d : ℕ} (hd : 0 < d) :
    n ⌈/⌉ d = ⌈(n : ℝ) / d⌉₊ := by
  apply eq_of_forall_ge_iff
  intro k
  rw [ceilDiv_le_iff_le_mul hd, Nat.ceil_le, div_le_iff₀ (by positivity : 0 < (d : ℝ)),
    mul_comm d k]
  norm_cast

/-- The exponent in the radix has the reciprocal normalized limit. -/
theorem radix_exponent_limit (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((n ⌈/⌉ dimension n c : ℕ) : ℝ) / X n)
      atTop (𝓝 (Real.sqrt (8 / (c : ℝ)))⁻¹) := by
  let a (n : ℕ) := (n : ℝ) / dimension n c
  have ha : ∀ᶠ n in atTop, 0 ≤ a n := Eventually.of_forall fun _ => by unfold a; positivity
  have hw : ∀ᶠ n in atTop, 0 ≤ (X n)⁻¹ :=
    Eventually.of_forall fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
  have haz : Tendsto (fun n => a n * (X n)⁻¹) atTop (𝓝 (Real.sqrt (8 / (c : ℝ)))⁻¹) := by
    refine ((dimension_limit hc).inv₀ (by positivity)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hl := log_pos hn
    have hx := X_pos hn
    have hd := (dimension_bounds hn c).1
    unfold a
    field_simp
    rw [X_sq hn, mul_comm]
  refine (ceiling_limit ha hw inv_X_tendsto haz).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [ceilDiv_eq_ceil n (dimension_bounds hn c).1, div_eq_mul_inv]

theorem H_lower (hn : 2 ≤ n) {d : ℕ} (hd : 0 < d) :
    2 ^ (2 * (n ⌈/⌉ d)) ≤ H n d := by
  have hd' : 0 < d ^ 2 := by positivity
  rw [mul_comm 2, pow_mul]
  unfold H DLog.FiniteField.height
  refine le_trans (Nat.le_mul_of_pos_left _ hd') ?_
  refine le_trans (Nat.le_add_right _ (d * 2 ^ (n ⌈/⌉ d))) ?_
  refine le_trans (Nat.le_mul_of_pos_left _ (show 0 < n by omega)) ?_
  exact Nat.le_add_left _ _

theorem H_log_bounds (hn : 2 ≤ n) (c : ℕ) :
    2 * ((n ⌈/⌉ dimension n c : ℕ) : ℝ) ≤ Real.logb 2 (H n (dimension n c)) ∧
    Real.logb 2 (H n (dimension n c)) ≤
      3 + 3 * (Nat.clog 2 n : ℝ) + 2 * ((n ⌈/⌉ dimension n c : ℕ) : ℝ) := by
  obtain ⟨hd, hdn⟩ := dimension_bounds hn c
  have hl := H_lower hn hd
  have hu := H_le_unbalanced hn hdn
  have hp : 0 < (H n (dimension n c) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hl)
  constructor
  · have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (2 : ℝ) ^ (2 * (n ⌈/⌉ dimension n c))) hp).mpr
        (by exact_mod_cast hl)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    push_cast at h
    exact h
  · have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hp
      (by positivity : 0 < (2 : ℝ) ^ (3 + 3 * Nat.clog 2 n + 2 * (n ⌈/⌉ dimension n c)))).mpr
        (by exact_mod_cast hu)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    push_cast at h
    exact h

/-- Polynomial factors in the height do not affect its leading exponent. -/
theorem H_log_limit (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.logb 2 (H n (dimension n c)) / X n)
      atTop (𝓝 (2 * (Real.sqrt (8 / (c : ℝ)))⁻¹)) := by
  have hl := (radix_exponent_limit hc).const_mul 2
  have hu := ((inv_X_tendsto.const_mul 3).add (clog_div_X_tendsto.const_mul 3)).add hl
  rw [mul_zero, add_zero, zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (H_log_bounds hn c).1 (X_pos hn).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    convert div_le_div_of_nonneg_right (H_log_bounds hn c).2 (X_pos hn).le using 1
    ring

/-- The leading part of the larger of two exponents. The two costs represented
here are `H² n^((c/2)d)` and `H³`, with `c` the integer used in the dimension. -/
def workExponent (n c : ℕ) : ℝ :=
  let h := Real.logb 2 (H n (dimension n c))
  max (2 * h + (c : ℝ) / 2 * dimension n c * Real.logb 2 n) (3 * h)

theorem leading_coefficient {b : ℝ} (hb : 0 < b) :
    let u := Real.sqrt (8 / b)
    max (2 * (2 * u⁻¹) + b / 2 * u) (3 * (2 * u⁻¹)) = 2 * Real.sqrt (2 * b) := by
  let u := Real.sqrt (8 / b)
  have hu : 0 < u := by unfold u; positivity
  have hu2 : u ^ 2 = 8 / b := Real.sq_sqrt (by positivity)
  have he : b / 2 * u = 4 * u⁻¹ := by
    field_simp
    rw [hu2]
    field_simp
    norm_num
  change max (2 * (2 * u⁻¹) + b / 2 * u) (3 * (2 * u⁻¹)) = _
  rw [he, max_eq_left (by linarith [inv_pos.mpr hu] :
    3 * (2 * u⁻¹) ≤ 2 * (2 * u⁻¹) + 4 * u⁻¹)]
  calc
    _ = 8 * u⁻¹ := by ring
    _ = _ := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, inv_pow, hu2, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring

/-- Leading exponent of the cost expression with both rounds of integer ceilings. -/
theorem work_exponent_limit (hc : 0 < c) :
    Tendsto (fun n => workExponent n c / X n) atTop (𝓝 (2 * Real.sqrt (2 * (c : ℝ)))) := by
  have hH := H_log_limit hc
  have hd := dimension_limit hc
  have h := ((hH.const_mul 2).add (hd.const_mul ((c : ℝ) / 2))).max (hH.const_mul 3)
  have he := leading_coefficient (by exact_mod_cast hc : 0 < (c : ℝ))
  dsimp only at he
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  unfold workExponent
  dsimp only
  rw [← max_div_div_right (X_pos hn).le]
  congr 1 <;> ring

theorem work_exponent_limit_five :
    Tendsto (fun n => workExponent n 5 / X n) atTop (𝓝 (2 * Real.sqrt 10)) := by
  simpa only [show (2 : ℝ) * (5 : ℕ) = 10 by norm_num] using
    work_exponent_limit (by decide : 0 < 5)

theorem work_exponent_limit_three :
    Tendsto (fun n => workExponent n 3 / X n) atTop (𝓝 (2 * Real.sqrt 6)) := by
  simpa only [show (2 : ℝ) * (3 : ℕ) = 6 by norm_num] using
    work_exponent_limit (by decide : 0 < 3)

/-- A separate cost analysis must justify `ht`. Given that estimate and a vanishing
normalized remainder, every fixed positive slack is valid for all sufficiently large inputs. -/
theorem sharp_cost_eventually {τ : ℕ → ℕ} {err : ℕ → ℝ} (hc : 0 < c)
    (herr : Tendsto err atTop (𝓝 0))
    (ht : ∀ᶠ n in atTop, (τ n : ℝ) ≤ (2 : ℝ) ^ (workExponent n c + err n * X n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (τ n : ℝ) ≤ (2 : ℝ) ^ ((2 * Real.sqrt (2 * (c : ℝ)) + ε) * X n) := by
  have hlim := (work_exponent_limit hc).add herr
  rw [add_zero] at hlim
  filter_upwards [ht, eventually_ge_atTop 2, hlim.eventually_lt_const
    (lt_add_of_pos_right _ hε)] with n hτ hn he
  refine hτ.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hx := X_pos hn
  have h := mul_le_mul_of_nonneg_right he.le hx.le
  rwa [add_mul, div_mul_cancel₀ _ hx.ne'] at h

/-- The parameter in the natural-logarithm convention for subexponential bounds. -/
def naturalScale (p : ℕ) : ℝ :=
  Real.sqrt (Real.log p * Real.log (Real.log p))

theorem bit_length_tendsto : Tendsto (Nat.clog 2) atTop atTop := by
  refine (tendsto_nat_ceil_atTop.comp log_tendsto).congr' ?_
  filter_upwards with p
  simpa only [Function.comp_apply, Nat.cast_ofNat] using Real.natCeil_logb_natCast 2 p

private theorem ln_tendsto : Tendsto (fun p : ℕ => Real.log p) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem ln_ln_tendsto : Tendsto (fun p : ℕ => Real.log (Real.log p)) atTop atTop :=
  Real.tendsto_log_atTop.comp ln_tendsto

theorem ln_bit_length_ratio :
    Tendsto (fun p : ℕ => Real.log (Nat.clog 2 p) / Real.log (Real.log p)) atTop (𝓝 1) := by
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlen : Tendsto (fun p : ℕ => (Nat.clog 2 p : ℝ) / Real.log p)
      atTop (𝓝 (1 / Real.log 2)) := by
    refine (clog_ratio_tendsto.div_const (Real.log 2)).congr' ?_
    filter_upwards [ln_tendsto.eventually_gt_atTop 0] with p hp
    unfold Real.logb
    field_simp
  have h := ((hlen.log (by positivity)).div_atTop ln_ln_tendsto).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [bit_length_tendsto.eventually_gt_atTop 0, ln_tendsto.eventually_gt_atTop 0,
    ln_ln_tendsto.eventually_gt_atTop 0] with p hn hl hll
  rw [Real.log_div (by positivity) hl.ne']
  field_simp
  ring

/-- Replacing the bit length by the modulus and base two by base `e` preserves
the leading coefficient. The ceiling in the bit length is included. -/
theorem scale_conversion :
    Tendsto (fun p : ℕ => Real.log 2 * X (Nat.clog 2 p) / naturalScale p) atTop (𝓝 1) := by
  have h := (clog_ratio_tendsto.mul ln_bit_length_ratio).sqrt
  rw [one_mul, Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [bit_length_tendsto.eventually_ge_atTop 2, ln_tendsto.eventually_gt_atTop 0,
    ln_ln_tendsto.eventually_gt_atTop 0] with p hn hl hll
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hx := X_pos hn
  have hs : 0 < naturalScale p := Real.sqrt_pos.mpr (mul_pos hl hll)
  have he : (Nat.clog 2 p : ℝ) / Real.logb 2 p *
      (Real.log (Nat.clog 2 p) / Real.log (Real.log p)) =
      (Real.log 2 * X (Nat.clog 2 p) / naturalScale p) ^ 2 := by
    rw [div_pow, mul_pow, X_sq hn]
    unfold naturalScale Real.logb
    rw [Real.sq_sqrt (mul_pos hl hll).le]
    field_simp
  rw [he, Real.sqrt_sq (by positivity)]

/-- The conditional bound in terms of the modulus, with one fixed positive slack.
The cost and error hypotheses may depend on the full modulus. -/
theorem sharp_cost_natural {τ : ℕ → ℕ} {err : ℕ → ℝ} (hc : 0 < c)
    (herr : Tendsto err atTop (𝓝 0))
    (ht : ∀ᶠ p in atTop, (τ p : ℝ) ≤
      (2 : ℝ) ^ (workExponent (Nat.clog 2 p) c + err p * X (Nat.clog 2 p)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in atTop, (τ p : ℝ) ≤ Real.exp ((2 * Real.sqrt (2 * (c : ℝ)) + ε) * naturalScale p) := by
  have hlim := (((work_exponent_limit hc).comp bit_length_tendsto).add herr).mul scale_conversion
  rw [add_zero, mul_one] at hlim
  filter_upwards [ht, bit_length_tendsto.eventually_ge_atTop 2,
    ln_tendsto.eventually_gt_atTop 0, ln_ln_tendsto.eventually_gt_atTop 0,
    hlim.eventually_lt_const (lt_add_of_pos_right _ hε)] with p hτ hn hl hll he
  have hx := X_pos hn
  have hs : 0 < naturalScale p := Real.sqrt_pos.mpr (mul_pos hl hll)
  refine hτ.trans ?_
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_right he.le hs.le
  simp only [Function.comp_apply] at h
  refine le_trans (le_of_eq ?_) h
  field_simp

end

end DLog.Cost
