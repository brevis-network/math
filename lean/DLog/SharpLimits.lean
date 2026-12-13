import DLog.CostLimits

/-!
# The leading coefficient for an explicit integer cost expression

All powers in `weighted` are natural-number powers. We take logarithms only
after the integer arithmetic has been specified. Both the rounded scale and
the rounded dimension enter the limit. A machine cost upper bounded by this
expression inherits the upper bound, without a separate remainder hypothesis.
-/

namespace DLog.SharpLimits

open Filter DLog.Cost
open scoped Topology

variable {n c K : ℕ}

/-- Per-digit base of the factor raised to the chosen number of digits. -/
def factor (n c K k : ℕ) : ℕ := K * scale n ^ c * Nat.clog 2 n ^ k

/-- A polynomial multiplier, a cubic height contribution, and a quadratic height
contribution multiplied by a dimension-dependent factor. -/
def weighted (n c a K k : ℕ) : ℕ :=
  let d := dimension n c
  let h := H n d
  n ^ a * (h ^ 3 + h ^ 2 * factor n c K k ^ d)

theorem weighted_eq (n c a K k : ℕ) :
    let d := dimension n c
    let h := H n d
    weighted n c a K k =
      n ^ a * (h ^ 3 + h ^ 2 * (K * scale n ^ c * Nat.clog 2 n ^ k) ^ d) := rfl

private theorem log_pos (hn : 2 ≤ n) : 0 < Real.logb 2 n :=
  Real.logb_pos (by norm_num) (by exact_mod_cast hn : (1 : ℝ) < n)

private theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; omega

private theorem H_pos (n d : ℕ) : 0 < H n d := by
  unfold H DLog.FiniteField.height
  omega

private theorem factor_pos (hn : 2 ≤ n) (hK : 1 ≤ K) (c k : ℕ) :
    0 < factor n c K k := by
  have hs := scale_pos n
  have hl := (clog_bounds hn).1
  unfold factor
  positivity

theorem weighted_pos (hn : 2 ≤ n) (c a K k : ℕ) : 0 < weighted n c a K k := by
  have hh := H_pos n (dimension n c)
  unfold weighted
  dsimp only
  positivity

/-- Even after rounding up the inner logarithm, its logarithm is lower order. -/
theorem log_clog_ratio :
    Tendsto (fun n : ℕ => Real.logb 2 (Nat.clog 2 n) / Real.logb 2 n) atTop (𝓝 0) := by
  have hcast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp bit_length_tendsto
  have h := ((Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp hcast).mul
    clog_ratio_tendsto
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hl := (clog_bounds hn).1
  simp only [Function.comp_apply, id_eq]
  rw [div_mul_div_cancel₀ (by positivity : (Nat.clog 2 n : ℝ) ≠ 0)]

theorem scale_square_bounds (hn : 2 ≤ n) :
    n ≤ scale n ^ 2 ∧ scale n ^ 2 ≤ 4 * n * Nat.clog 2 n := by
  let m := n * Nat.clog 2 n
  have hm : n ≤ m := Nat.le_mul_of_pos_right n (clog_bounds hn).1
  have hs : 1 ≤ m.sqrt := Nat.le_sqrt.mpr (by omega)
  constructor
  · rw [scale, Nat.add_comm 1]
    exact hm.trans (Nat.lt_succ_sqrt' m).le
  · calc
      scale n ^ 2 ≤ (2 * m.sqrt) ^ 2 :=
        Nat.pow_le_pow_left (show 1 + m.sqrt ≤ 2 * m.sqrt by omega) 2
      _ = 4 * m.sqrt ^ 2 := by ring
      _ ≤ 4 * m := Nat.mul_le_mul_left 4 (Nat.sqrt_le' m)
      _ = _ := (Nat.mul_assoc _ _ _).symm

/-- The rounded scale still contributes half a power of the bit length. -/
theorem log_scale_ratio :
    Tendsto (fun n : ℕ => Real.logb 2 (scale n) / Real.logb 2 n) atTop (𝓝 (1 / 2)) := by
  have hu := (((tendsto_const_nhds (x := Real.logb 2 4)).div_atTop log_tendsto).add_const 1).add
    log_clog_ratio
  rw [zero_add, add_zero] at hu
  have hs : Tendsto (fun n : ℕ => Real.logb 2 ((scale n : ℝ) ^ 2) / Real.logb 2 n)
      atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hp := scale_pos n
      rw [le_div_iff₀ (log_pos hn), one_mul]
      exact (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr
        (by exact_mod_cast (scale_square_bounds hn).1)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hp := scale_pos n
      have hl := (clog_bounds hn).1
      have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
        (by positivity : 0 < (scale n : ℝ) ^ 2)
        (by positivity : 0 < (4 : ℝ) * n * Nat.clog 2 n)).mpr
        (by exact_mod_cast (scale_square_bounds hn).2)
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
        (by positivity)] at h
      refine le_trans (div_le_div_of_nonneg_right h (log_pos hn).le) (le_of_eq ?_)
      rw [add_div, add_div, div_self (log_pos hn).ne']
  refine (hs.div_const 2).congr' ?_
  filter_upwards with n
  rw [Real.logb_pow]
  push_cast
  ring

/-- A fixed coefficient and a fixed power of the rounded logarithm do not change
the leading power `c/2` contributed by the factor. -/
theorem factor_log_ratio (c : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun n : ℕ => Real.logb 2 (factor n c K k) / Real.logb 2 n)
      atTop (𝓝 ((c : ℝ) / 2)) := by
  have h := (((tendsto_const_nhds (x := Real.logb 2 K)).div_atTop log_tendsto).add
    (log_scale_ratio.const_mul (c : ℝ))).add (log_clog_ratio.const_mul (k : ℝ))
  rw [zero_add, mul_zero, add_zero, ← mul_div_assoc, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp := scale_pos n
  have hl := (clog_bounds hn).1
  unfold factor
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
    (by positivity), Real.logb_pow, Real.logb_pow]
  ring

/-- Adding two positive costs differs from taking the larger binary logarithm
by at most one bit. -/
theorem log_add_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    max (Real.logb 2 x) (Real.logb 2 y) ≤ Real.logb 2 (x + y) ∧
    Real.logb 2 (x + y) ≤ max (Real.logb 2 x) (Real.logb 2 y) + 1 := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hxy : 0 < x + y := by positivity
  have hmax : 0 < max x y := lt_of_lt_of_le hx (le_max_left _ _)
  have he : Real.logb 2 (max x y) = max (Real.logb 2 x) (Real.logb 2 y) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right ((Real.logb_le_logb hb hx hy).mpr h)]
    · rw [max_eq_left h, max_eq_left ((Real.logb_le_logb hb hy hx).mpr h)]
  rw [← he]
  constructor
  · exact (Real.logb_le_logb hb hmax hxy).mpr (max_le (by linarith) (by linarith))
  · have h := (Real.logb_le_logb hb hxy (by positivity : 0 < max x y * 2)).mpr
      (by linarith [le_max_left x y, le_max_right x y])
    rwa [Real.logb_mul hmax.ne' (by norm_num), Real.logb_self_eq_one hb] at h

private theorem log_add_limit {u v : ℕ → ℝ} {A B : ℝ}
    (hu : ∀ n ≥ 2, 0 < u n) (hv : ∀ n ≥ 2, 0 < v n)
    (hA : Tendsto (fun n => Real.logb 2 (u n) / X n) atTop (𝓝 A))
    (hB : Tendsto (fun n => Real.logb 2 (v n) / X n) atTop (𝓝 B)) :
    Tendsto (fun n => Real.logb 2 (u n + v n) / X n) atTop (𝓝 (max A B)) := by
  have hmax := hA.max hB
  have hi := hmax.add inv_X_tendsto
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [max_div_div_right (X_pos hn).le]
    exact div_le_div_of_nonneg_right (log_add_bounds (hu n hn) (hv n hn)).1 (X_pos hn).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [max_div_div_right (X_pos hn).le, ← one_div, ← add_div]
    exact div_le_div_of_nonneg_right (log_add_bounds (hu n hn) (hv n hn)).2 (X_pos hn).le

/-- The exact limit of the complete binary logarithm, including both summands
and the polynomial outside the parentheses. -/
theorem weighted_log_limit (hc : 0 < c) (a : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun n => Real.logb 2 (weighted n c a K k) / X n)
      atTop (𝓝 (2 * Real.sqrt (2 * (c : ℝ)))) := by
  let h (n : ℕ) := (H n (dimension n c) : ℝ)
  let u (n : ℕ) := h n ^ 2 * (factor n c K k : ℝ) ^ dimension n c
  let v (n : ℕ) := h n ^ 3
  let w := Real.sqrt (8 / (c : ℝ))
  have hh (n : ℕ) : 0 < h n := Nat.cast_pos.mpr (H_pos _ _)
  have hu (n : ℕ) (hn : 2 ≤ n) : 0 < u n :=
    mul_pos (pow_pos (hh n) _) (pow_pos (Nat.cast_pos.mpr (factor_pos hn hK c k)) _)
  have hv (n : ℕ) (_ : 2 ≤ n) : 0 < v n := pow_pos (hh n) _
  have hA : Tendsto (fun n => Real.logb 2 (u n) / X n) atTop
      (𝓝 (2 * (2 * w⁻¹) + (c : ℝ) / 2 * w)) := by
    refine (((H_log_limit hc).const_mul 2).add
      ((factor_log_ratio c hK k).mul (dimension_limit hc))).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hp := hh n
    have hf := factor_pos hn hK c k
    have hl := log_pos hn
    have hx := X_pos hn
    unfold u
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
    unfold h
    push_cast
    field_simp
  have hB : Tendsto (fun n => Real.logb 2 (v n) / X n) atTop (𝓝 (3 * (2 * w⁻¹))) := by
    refine ((H_log_limit hc).const_mul 3).congr' ?_
    filter_upwards with n
    unfold v h
    rw [Real.logb_pow, mul_div_assoc]
    push_cast
    rfl
  have hs := log_add_limit hu hv hA hB
  have he := leading_coefficient (by exact_mod_cast hc : 0 < (c : ℝ))
  change max (2 * (2 * w⁻¹) + (c : ℝ) / 2 * w) (3 * (2 * w⁻¹)) = _ at he
  rw [he] at hs
  have hfull := (log_div_X_tendsto.const_mul (a : ℝ)).add hs
  rw [mul_zero, zero_add] at hfull
  refine hfull.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hu' := hu n hn
  have hv' := hv n hn
  have hw : (weighted n c a K k : ℝ) = (n : ℝ) ^ a * (u n + v n) := by
    unfold weighted u v h
    dsimp only
    push_cast
    rw [add_comm]
  rw [hw, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, add_div, mul_div_assoc]

/-- The leading coefficient is unchanged when passing to the modulus and natural logs. -/
theorem weighted_natural_limit (hc : 0 < c) (a : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun p : ℕ => Real.log (weighted (Nat.clog 2 p) c a K k) / naturalScale p)
      atTop (𝓝 (2 * Real.sqrt (2 * (c : ℝ)))) := by
  have h := ((weighted_log_limit hc a hK k).comp bit_length_tendsto).mul scale_conversion
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [bit_length_tendsto.eventually_ge_atTop 2] with p hn
  have hx := X_pos hn
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simp only [Function.comp_apply, Real.logb]
  field_simp

/-- All fixed polynomial and logarithmic factors are included in this bound.
There is no primality requirement on `p` for this numerical implication. -/
theorem weighted_eventually (hc : 0 < c) (a : ℕ) (hK : 1 ≤ K) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, (weighted (Nat.clog 2 p) c a K k : ℝ) ≤
      Real.exp ((2 * Real.sqrt (2 * (c : ℝ)) + ε) * naturalScale p) := by
  have h := weighted_natural_limit hc a hK k
  filter_upwards [h.eventually_lt_const (lt_add_of_pos_right _ hε),
    bit_length_tendsto.eventually_ge_atTop 2, scale_conversion.eventually_const_lt zero_lt_one]
    with p he hn hs
  have hpos : 0 < naturalScale p := by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) ?_
    intro hz
    rw [← hz, div_zero] at hs
    exact lt_irrefl _ hs
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (weighted_pos hn c a K k))).mp
    ((div_lt_iff₀ hpos).mp he).le

/-- Pointwise interface for any integer operation count already bounded by `weighted`.
The eventual threshold is independent of that count. -/
theorem of_le_weighted (hc : 0 < c) (a : ℕ) (hK : 1 ≤ K) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ t : ℕ, t ≤ weighted (Nat.clog 2 p) c a K k →
      (t : ℝ) ≤ Real.exp ((2 * Real.sqrt (2 * (c : ℝ)) + ε) * naturalScale p) := by
  filter_upwards [weighted_eventually hc a hK k hε] with p hp
  exact fun _ ht => (Nat.cast_le.mpr ht).trans hp

theorem weighted_five (a : ℕ) (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, (weighted (Nat.clog 2 p) 5 a K 2 : ℝ) ≤
      Real.exp ((2 * Real.sqrt 10 + ε) * naturalScale p) := by
  simpa only [show (2 : ℝ) * (5 : ℕ) = 10 by norm_num] using
    weighted_eventually (by decide : 0 < 5) a hK 2 hε

theorem of_le_five (a : ℕ) (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ t : ℕ, t ≤ weighted (Nat.clog 2 p) 5 a K 2 →
      (t : ℝ) ≤ Real.exp ((2 * Real.sqrt 10 + ε) * naturalScale p) := by
  simpa only [show (2 : ℝ) * (5 : ℕ) = 10 by norm_num] using
    of_le_weighted (by decide : 0 < 5) a hK 2 hε

theorem weighted_three (a : ℕ) (hK : 1 ≤ K) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, (weighted (Nat.clog 2 p) 3 a K k : ℝ) ≤
      Real.exp ((2 * Real.sqrt 6 + ε) * naturalScale p) := by
  simpa only [show (2 : ℝ) * (3 : ℕ) = 6 by norm_num] using
    weighted_eventually (by decide : 0 < 3) a hK k hε

theorem of_le_three (a : ℕ) (hK : 1 ≤ K) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ t : ℕ, t ≤ weighted (Nat.clog 2 p) 3 a K k →
      (t : ℝ) ≤ Real.exp ((2 * Real.sqrt 6 + ε) * naturalScale p) := by
  simpa only [show (2 : ℝ) * (3 : ℕ) = 6 by norm_num] using
    of_le_weighted (by decide : 0 < 3) a hK k hε

end DLog.SharpLimits
