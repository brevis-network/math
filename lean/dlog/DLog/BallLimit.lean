import DLog.SharpLimits
import DLog.BallLift
import DLog.BallSearchBounds

/-!
# Leading constant for the ball-and-box count

The integer expression `budget` has one side with an integer-ball overhead
and one side with a product cost raised to the number of filter digits.
The result is conditional on an upper bound by this expression. All
parameters in that bound, including both rounding operations, are explicit.
-/

namespace DLog.BallLimit

open Filter DLog.Cost
open scoped Topology

variable {n K : ℕ}

/-- Exact integer ceiling of the square root, also at zero. -/
def outer (n : ℕ) : ℕ := if n = 0 then 0 else BallSearch.axes n

/-- The filter digit count uses `8/4 = 2` in the general dimension formula. -/
def digits (n : ℕ) : ℕ := dimension n 4

def radix (n d : ℕ) : ℕ := 2 ^ (n ⌈/⌉ d)

/-- The cubic scan and transform charges share the outer overhead with the
quadratic charge times the Gaussian product count. -/
def budget (n d C c K k : ℕ) : ℕ :=
  2 ^ (C * outer n) * n ^ c *
    (radix n d ^ 3 + radix n d ^ 2 * SharpLimits.factor n 2 K k ^ d)

def weighted (n C c K k : ℕ) : ℕ := budget n (digits n) C c K k

theorem weighted_eq (n C c K k : ℕ) :
    let d := digits n
    let B := 2 ^ (n ⌈/⌉ d)
    weighted n C c K k =
      2 ^ (C * outer n) * n ^ c *
        (B ^ 3 + B ^ 2 * (K * scale n ^ 2 * Nat.clog 2 n ^ k) ^ d) := rfl

theorem outer_eq_axes (hn : 0 < n) : outer n = BallSearch.axes n :=
  if_neg hn.ne'

theorem outer_eq (n : ℕ) : outer n = ⌈Real.sqrt n⌉₊ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [outer]
  · exact (outer_eq_axes hn).trans (BallSearch.axes_eq hn)

theorem digits_eq (hn : 2 ≤ n) :
    digits n = ⌈Real.sqrt (2 * (n : ℝ) / Nat.clog 2 n)⌉₊ := by
  rw [digits, dimension_eq_ceilDigits hn (by omega), ceilDigits_eq hn (by decide)]
  congr 2
  push_cast
  ring

theorem digits_limit :
    Tendsto (fun n : ℕ => (digits n : ℝ) * Real.logb 2 n / X n)
      atTop (𝓝 (Real.sqrt 2)) := by
  simpa only [digits, show 8 / ((4 : ℕ) : ℝ) = 2 by norm_num] using
    dimension_limit (by decide : 0 < 4)

theorem radix_limit :
    Tendsto (fun n : ℕ => ((n ⌈/⌉ digits n : ℕ) : ℝ) / X n)
      atTop (𝓝 (Real.sqrt 2)⁻¹) := by
  simpa only [digits, show 8 / ((4 : ℕ) : ℝ) = 2 by norm_num] using
    radix_exponent_limit (by decide : 0 < 4)

private theorem log_pos (hn : 2 ≤ n) : 0 < Real.logb 2 n :=
  Real.logb_pos (by norm_num) (by exact_mod_cast hn : (1 : ℝ) < n)

/-- Rounding an exponent up adds at most one bit, which vanishes after
normalization by the subexponential scale. -/
private theorem ceil_limit {f : ℕ → ℝ} {v : ℝ} (hf : ∀ n, 0 ≤ f n)
    (hl : Tendsto (fun n => f n / X n) atTop (𝓝 v)) :
    Tendsto (fun n => (⌈f n⌉₊ : ℝ) / X n) atTop (𝓝 v) := by
  have hu := hl.add inv_X_tendsto
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) (X_pos hn).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [← one_div, ← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (hf n)).le (X_pos hn).le

theorem outer_limit : Tendsto (fun n : ℕ => (outer n : ℝ) / X n) atTop (𝓝 0) := by
  simp_rw [outer_eq]
  refine ceil_limit (fun n => Real.sqrt_nonneg _) ?_
  have h := log_tendsto.inv_tendsto_atTop.sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have ht : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  change Real.sqrt (Real.logb 2 n)⁻¹ = _
  rw [X, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_inv]
  field_simp

/-- The leading contribution of the ceiling division is the reciprocal
of the digit contribution for any asymptotically proportional digit count. -/
theorem radix_limit_of_digits {d : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (hd : Tendsto (fun n => (d n : ℝ) * Real.logb 2 n / X n) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ => ((n ⌈/⌉ d n : ℕ) : ℝ) / X n) atTop (𝓝 w⁻¹) := by
  have hpos : ∀ᶠ n in atTop, 0 < d n := by
    filter_upwards [hd.eventually_const_lt hw] with n hn
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, zero_mul, zero_div] at hn
    exact lt_irrefl _ hn
  have hdiv : Tendsto (fun n : ℕ => ((n : ℝ) / d n) / X n) atTop (𝓝 w⁻¹) := by
    refine (hd.inv₀ hw.ne').congr' ?_
    filter_upwards [hpos, eventually_ge_atTop 2] with n hdn hn
    have hl := log_pos hn
    have hx := X_pos hn
    field_simp
    rw [X_sq hn, mul_comm]
  refine (ceil_limit (fun n => by positivity) hdiv).congr' ?_
  filter_upwards [hpos] with n hdn
  rw [ceilDiv_eq_ceil _ hdn]

/-- Competing contributions from the cubic scan and the quadratic
frequency loop with a single product expansion. -/
noncomputable def leading (w : ℝ) : ℝ := max (3 / w) (2 / w + w)

theorem leading_sqrt_two : leading (Real.sqrt 2) = 2 * Real.sqrt 2 := by
  have h : 0 < Real.sqrt 2 := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hA : 3 / Real.sqrt 2 ≤ 2 * Real.sqrt 2 := (div_le_iff₀ h).mpr (by nlinarith)
  have hB : 2 / Real.sqrt 2 = Real.sqrt 2 := (div_eq_iff h.ne').mpr (by nlinarith)
  rw [leading, hB, ← two_mul, max_eq_right hA]

theorem leading_min {w : ℝ} (hw : 0 < w) : 2 * Real.sqrt 2 ≤ leading w := by
  refine le_max_of_le_right ?_
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h : 2 * Real.sqrt 2 - w ≤ 2 / w :=
    (le_div_iff₀ hw).mpr (by nlinarith [sq_nonneg (w - Real.sqrt 2)])
  linarith

/-- The minimum among positive proportionality constants is unique. -/
theorem leading_eq_iff {w : ℝ} (hw : 0 < w) :
    leading w = 2 * Real.sqrt 2 ↔ w = Real.sqrt 2 := by
  constructor
  · intro he
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h : 2 / w + w ≤ 2 * Real.sqrt 2 := (le_max_right _ _).trans_eq he
    have h' := (div_le_iff₀ hw).mp (show 2 / w ≤ 2 * Real.sqrt 2 - w by linarith)
    have hz : (w - Real.sqrt 2) ^ 2 = 0 := by nlinarith [sq_nonneg (w - Real.sqrt 2)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · rintro rfl
    exact leading_sqrt_two

theorem budget_pos (hn : 2 ≤ n) (d C c K k : ℕ) : 0 < budget n d C c K k := by
  unfold budget radix
  positivity

theorem log_radix (n d : ℕ) :
    Real.logb 2 (radix n d) = ((n ⌈/⌉ d : ℕ) : ℝ) := by
  rw [radix, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- The factor `2^(C ⌈√n⌉) n^c` contributes zero for arbitrary fixed
natural constants `C` and `c`. -/
theorem overhead_limit (C c : ℕ) :
    Tendsto (fun n : ℕ => Real.logb 2 ((2 : ℝ) ^ (C * outer n) * n ^ c) / X n)
      atTop (𝓝 0) := by
  have h := (outer_limit.const_mul (C : ℝ)).add (log_div_X_tendsto.const_mul (c : ℝ))
  rw [mul_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, Nat.cast_mul]
  ring

section General

variable {d : ℕ → ℕ} {w : ℝ}

/-- Raising the per-coordinate factor to the number of filter digits,
including any fixed power of the rounded logarithm, contributes `w`. -/
theorem product_limit (hd : Tendsto (fun n => (d n : ℝ) * Real.logb 2 n / X n)
    atTop (𝓝 w)) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun n : ℕ => Real.logb 2 ((SharpLimits.factor n 2 K k : ℝ) ^ d n) / X n)
      atTop (𝓝 w) := by
  have h := (SharpLimits.factor_log_ratio 2 hK k).mul hd
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hl := log_pos hn
  rw [Real.logb_pow]
  field_simp

private theorem factor_pos (hn : 2 ≤ n) (hK : 1 ≤ K) (k : ℕ) :
    0 < (SharpLimits.factor n 2 K k : ℝ) := by
  have hs : 0 < scale n := by unfold scale; omega
  have hl := (clog_bounds hn).1
  unfold SharpLimits.factor
  positivity

/-- Normalized binary logarithms take sums of positive costs to the
maximum of the two limits, up to an additive `1 / X n`. -/
private theorem sum_limit {u v : ℕ → ℝ} {A B : ℝ}
    (hu : ∀ n ≥ 2, 0 < u n) (hv : ∀ n ≥ 2, 0 < v n)
    (hA : Tendsto (fun n => Real.logb 2 (u n) / X n) atTop (𝓝 A))
    (hB : Tendsto (fun n => Real.logb 2 (v n) / X n) atTop (𝓝 B)) :
    Tendsto (fun n => Real.logb 2 (u n + v n) / X n) atTop (𝓝 (max A B)) := by
  have hl := hA.max hB
  have hh := hl.add inv_X_tendsto
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [max_div_div_right (X_pos hn).le]
    exact div_le_div_of_nonneg_right
      (SharpLimits.log_add_bounds (hu n hn) (hv n hn)).1 (X_pos hn).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [max_div_div_right (X_pos hn).le, ← one_div, ← add_div]
    exact div_le_div_of_nonneg_right
      (SharpLimits.log_add_bounds (hu n hn) (hv n hn)).2 (X_pos hn).le

theorem budget_log_limit (hw : 0 < w)
    (hd : Tendsto (fun n => (d n : ℝ) * Real.logb 2 n / X n) atTop (𝓝 w))
    (C c : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun n : ℕ => Real.logb 2 (budget n (d n) C c K k) / X n)
      atTop (𝓝 (leading w)) := by
  let u (n : ℕ) := (radix n (d n) : ℝ) ^ 3
  let v (n : ℕ) := (radix n (d n) : ℝ) ^ 2 * (SharpLimits.factor n 2 K k : ℝ) ^ d n
  have hr (n : ℕ) : 0 < (radix n (d n) : ℝ) := by unfold radix; positivity
  have hu (n : ℕ) (_ : 2 ≤ n) : 0 < u n := pow_pos (hr _) _
  have hv (n : ℕ) (hn : 2 ≤ n) : 0 < v n :=
    mul_pos (pow_pos (hr _) _) (pow_pos (factor_pos hn hK k) _)
  have hrad := radix_limit_of_digits hw hd
  have hA : Tendsto (fun n => Real.logb 2 (u n) / X n) atTop (𝓝 (3 / w)) := by
    rw [div_eq_mul_inv 3 w]
    refine (hrad.const_mul 3).congr' ?_
    filter_upwards with n
    unfold u
    rw [Real.logb_pow, log_radix, mul_div_assoc, Nat.cast_ofNat]
  have hB : Tendsto (fun n => Real.logb 2 (v n) / X n) atTop (𝓝 (2 / w + w)) := by
    rw [div_eq_mul_inv 2 w]
    refine ((hrad.const_mul 2).add (product_limit hd hK k)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    unfold v
    conv_rhs => rw [Real.logb_mul (pow_pos (hr n) _).ne' (pow_pos (factor_pos hn hK k) _).ne',
      Real.logb_pow, log_radix, add_div, mul_div_assoc, Nat.cast_ofNat]
  have h := (overhead_limit C c).add (sum_limit hu hv hA hB)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have e : (budget n (d n) C c K k : ℝ) = (2 : ℝ) ^ (C * outer n) * n ^ c * (u n + v n) := by
    unfold budget u v
    push_cast
    rfl
  rw [e, Real.logb_mul (by positivity) (add_pos (hu n hn) (hv n hn)).ne', add_div]

/-- Conversion from the binary logarithm at bit length `n` to the natural
logarithm at modulus `p`, including the ceiling in `n = ⌈log₂ p⌉`. -/
theorem budget_natural_limit (hw : 0 < w)
    (hd : Tendsto (fun n => (d n : ℝ) * Real.logb 2 n / X n) atTop (𝓝 w))
    (C c : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun p : ℕ => Real.log (budget (Nat.clog 2 p) (d (Nat.clog 2 p)) C c K k) /
      naturalScale p) atTop (𝓝 (leading w)) := by
  have h := ((budget_log_limit hw hd C c hK k).comp bit_length_tendsto).mul scale_conversion
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [bit_length_tendsto.eventually_ge_atTop 2] with p hn
  have hx := X_pos hn
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simp only [Function.comp_apply, Real.logb]
  field_simp

theorem budget_mono {K K' : ℕ} (hK : K ≤ K') (n d C c k : ℕ) :
    budget n d C c K k ≤ budget n d C c K' k := by
  unfold budget SharpLimits.factor
  gcongr

/-- The upper bound is valid even when the supplied constant `K` is zero.
The exact logarithm limit above requires `K ≥ 1`. -/
theorem budget_eventually (hw : 0 < w)
    (hd : Tendsto (fun n => (d n : ℝ) * Real.logb 2 n / X n) atTop (𝓝 w))
    (C c K k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, (budget (Nat.clog 2 p) (d (Nat.clog 2 p)) C c K k : ℝ) ≤
      Real.exp ((leading w + ε) * naturalScale p) := by
  have h := budget_natural_limit hw hd C c (Nat.succ_pos K) k
  filter_upwards [h.eventually_lt_const (lt_add_of_pos_right _ hε),
    bit_length_tendsto.eventually_ge_atTop 2, scale_conversion.eventually_const_lt zero_lt_one]
    with p he hn hs
  have hpos : 0 < naturalScale p := by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) ?_
    intro hz
    rw [← hz, div_zero] at hs
    exact lt_irrefl _ hs
  refine (Nat.cast_le.mpr (budget_mono (Nat.le_succ K) _ _ _ _ _)).trans ?_
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (budget_pos hn _ _ _ _ _))).mp
    ((div_lt_iff₀ hpos).mp he).le

end General

/-- Exact binary leading coefficient of the balanced integer expression. -/
theorem weighted_log_limit (C c : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun n : ℕ => Real.logb 2 (weighted n C c K k) / X n)
      atTop (𝓝 (2 * Real.sqrt 2)) := by
  rw [← leading_sqrt_two]
  exact budget_log_limit (by positivity) digits_limit C c hK k

/-- The balanced expression has precisely the same leading constant in
the natural logarithm convention for subexponential complexity. -/
theorem weighted_natural_limit (C c : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun p : ℕ => Real.log (weighted (Nat.clog 2 p) C c K k) / naturalScale p)
      atTop (𝓝 (2 * Real.sqrt 2)) := by
  rw [← leading_sqrt_two]
  exact budget_natural_limit (by positivity) digits_limit C c hK k

theorem weighted_eventually (C c K k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, (weighted (Nat.clog 2 p) C c K k : ℝ) ≤
      Real.exp ((2 * Real.sqrt 2 + ε) * naturalScale p) := by
  rw [← leading_sqrt_two]
  exact budget_eventually (by positivity) digits_limit C c K k hε

/-- Uniform in every count satisfying the displayed integer bound.
No primality assumption is needed for this implication. -/
theorem of_le_weighted (C c K k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ t : ℕ, t ≤ weighted (Nat.clog 2 p) C c K k →
      (t : ℝ) ≤ Real.exp ((2 * Real.sqrt 2 + ε) * naturalScale p) := by
  filter_upwards [weighted_eventually C c K k hε] with p hp
  exact fun _ ht => (Nat.cast_le.mpr ht).trans hp

/-- Apply the bound when the number of Gaussian products is available as
a separate estimate for the filtering side only. Setting `K = 2^80` and
`k = 1` gives the usual conservative per-coordinate allowance. -/
theorem of_le_products (C c K k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ P t : ℕ,
      let n := Nat.clog 2 p
      let d := digits n
      let B := 2 ^ (n ⌈/⌉ d)
      P ≤ (K * scale n ^ 2 * Nat.clog 2 n ^ k) ^ d →
      t ≤ 2 ^ (C * outer n) * n ^ c * (B ^ 3 + B ^ 2 * P) →
      (t : ℝ) ≤ Real.exp ((2 * Real.sqrt 2 + ε) * naturalScale p) := by
  filter_upwards [of_le_weighted C c K k hε] with p hp
  intro P t n d B hP ht
  refine hp t (ht.trans ?_)
  rw [weighted_eq]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hP) _)

theorem count_eventually {T : ℕ → ℕ} (C c K k : ℕ)
    (hT : ∀ᶠ p : ℕ in atTop, T p ≤ weighted (Nat.clog 2 p) C c K k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, (T p : ℝ) ≤
      Real.exp ((2 * Real.sqrt 2 + ε) * Real.sqrt (Real.log p * Real.log (Real.log p))) := by
  filter_upwards [of_le_weighted C c K k hε, hT] with p hp ht
  exact hp _ ht

/-! ## Height and query overhead for the actual ball parameters -/

variable {p q P : ℕ}

/-- The common exponent bound for the positive lift at all smaller ranks. -/
def height (p : ℕ) : ℕ :=
  let n := Nat.clog 2 p
  BallLift.uniformHeight p (BallSearch.axes n) (BallSearch.ballBase n) (digits n)

/-- The candidate-query bound, before the direct tests of small exponents. -/
def calls (p : ℕ) : ℕ :=
  let n := Nat.clog 2 p
  BallSearch.callBudget (p - 1) (BallSearch.axes n) (BallSearch.ballBase n)

/-- An allowance for the number of ordinary products at one frequency. -/
def products (n K k : ℕ) : ℕ := SharpLimits.factor n 2 K k ^ digits n

/-- One setup, all direct trials and the `q` modular ball queries. Each
is charged at the same per-query allowance. The variable `P` bounds the
number of Gaussian products for a single filter box. -/
def charge (p C c P q : ℕ) : ℕ :=
  let n := Nat.clog 2 p
  let a := BallSearch.axes n
  let h := height p
  (1 + 4 * a * BallSearch.ballBase n + q) *
    (2 ^ (C * outer n) * n ^ c * (h ^ 3 + h ^ 2 * P))

/-- The explicit numerical budget using the worst-case number of queries. -/
def envelope (p C c K k : ℕ) : ℕ :=
  charge p C c (products (Nat.clog 2 p) K k) (calls p)

theorem run_le_calls (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p) :
    (BallSearch.run g h f).1 ≤ calls p := by
  unfold BallSearch.run calls
  dsimp only
  split
  · exact (BallSearch.solveCounted_spec (BallSearch.axes_pos _) _ _ _ _ _).1
  · exact Nat.zero_le _

theorem charge_le_envelope {K k : ℕ} (hP : P ≤ products (Nat.clog 2 p) K k)
    (hq : q ≤ calls p) (C c : ℕ) :
    charge p C c P q ≤ envelope p C c K k := by
  unfold envelope charge
  dsimp only
  gcongr

theorem height_eq (p : ℕ) :
    let n := Nat.clog 2 p
    let a := BallSearch.axes n
    let d := digits n
    let W := a * BallSearch.ballBase n
    let B := radix n d
    height p = 1 + 2 * n + n * (2 * a * d * W * B + d * B) := rfl

theorem height_lower (hn : 2 ≤ Nat.clog 2 p) :
    radix (Nat.clog 2 p) (digits (Nat.clog 2 p)) ≤ height p := by
  have hd := (dimension_bounds hn 4).1
  rw [height_eq]
  exact le_trans
    (Nat.le_mul_of_pos_left _ hd)
    ((Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ (by omega :
      0 < Nat.clog 2 p)).trans (Nat.le_add_left _ _)))

theorem height_le (hn : 2 ≤ Nat.clog 2 p) :
    let n := Nat.clog 2 p
    height p ≤ 2 ^ (2 * outer n) * n ^ 6 * radix n (digits n) := by
  intro n
  have hn' : 2 ≤ n := hn
  have hpos : 0 < n := by omega
  let a := BallSearch.axes n
  let d := digits n
  let B := radix n d
  let R := 2 ^ (2 * a)
  let M := n ^ 3 * R * B
  have hB : 0 < B := by unfold B radix; positivity
  have hR : 0 < R := by unfold R; positivity
  have ha : a ≤ n := by
    unfold a BallSearch.axes
    have := Nat.sqrt_le_self (n - 1)
    omega
  have hd : d ≤ n := (dimension_bounds hn' 4).2
  have hW : a * BallSearch.ballBase n ≤ R := BallSearch.width_le n
  have hm : n ≤ M := by
    refine (Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) _).trans ?_
    exact (Nat.le_mul_of_pos_right _ hR).trans (Nat.le_mul_of_pos_right _ hB)
  have hm' : n ^ 2 * B ≤ M :=
    Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right hpos (by decide : 2 ≤ 3)).trans
      (Nat.le_mul_of_pos_right _ hR))
  rw [outer_eq_axes hpos, height_eq]
  change 1 + 2 * n + n * (2 * a * d * (a * BallSearch.ballBase n) * B + d * B) ≤ R * n ^ 6 * B
  calc
    _ ≤ 1 + 2 * n + n * (2 * n * n * R * B + n * B) := by gcongr
    _ = 1 + 2 * n + 2 * M + n ^ 2 * B := by unfold M; ring
    _ ≤ 6 * M := by omega
    _ ≤ n ^ 3 * M := Nat.mul_le_mul_right _ (by nlinarith [Nat.pow_le_pow_left hn' 3])
    _ = _ := by unfold M; ring

theorem calls_le (p : ℕ) :
    calls p ≤ 2 ^ (11 * BallSearch.axes (Nat.clog 2 p) + 5) :=
  BallSearch.callBudget_le ((Nat.sub_le _ _).trans (Nat.le_pow_clog (by decide) p))

theorem query_factor_le (hn : 0 < n) (hq : q ≤ 2 ^ (11 * BallSearch.axes n + 5)) :
    1 + 4 * BallSearch.axes n * BallSearch.ballBase n + q ≤ 2 ^ (18 * outer n) := by
  let a := BallSearch.axes n
  let Q := 2 ^ (11 * a + 5)
  have ha : 0 < a := BallSearch.axes_pos n
  have hq' : q ≤ Q := hq
  have hp : 0 < Q := by unfold Q; positivity
  have he : 4 * BallSearch.axes n * BallSearch.ballBase n ≤ Q :=
    (BallSearch.direct_trials_le n).trans (Nat.pow_le_pow_right (by decide) (by unfold a; omega))
  rw [outer_eq_axes hn]
  calc
    _ ≤ 4 * Q := by omega
    _ = 2 ^ (2 + (11 * a + 5)) := by rw [pow_add]; rfl
    _ ≤ 2 ^ (18 * a) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem absorb (a n C c : ℕ) :
    2 ^ (18 * a) * (2 ^ (C * a) * n ^ c) * (2 ^ (2 * a) * n ^ 6) ^ 3 =
      2 ^ ((C + 24) * a) * n ^ (c + 18) := by
  rw [mul_pow, ← pow_mul, ← pow_mul,
    show (C + 24) * a = 18 * a + C * a + 2 * a * 3 by ring,
    pow_add 2 (_ + _) _, pow_add 2 (18 * a) _, pow_add n c 18]
  ac_rfl

/-- Replacing the radix by the actual uniform height adds at most
`6a + 18 log₂ n` bits. Setup, direct trials and all queries together add
at most another `18a` bits. -/
theorem charge_le (hn : 2 ≤ Nat.clog 2 p)
    (hq : q ≤ 2 ^ (11 * BallSearch.axes (Nat.clog 2 p) + 5))
    {K k : ℕ} (hP : P ≤ products (Nat.clog 2 p) K k) (C c : ℕ) :
    charge p C c P q ≤ weighted (Nat.clog 2 p) (C + 24) (c + 18) K k := by
  let n := Nat.clog 2 p
  let a := outer n
  let B := radix n (digits n)
  let A := 2 ^ (2 * a) * n ^ 6
  let R := products n K k
  have hn' : 2 ≤ n := hn
  have hA : 0 < A := by unfold A; positivity
  have hH : height p ≤ A * B := height_le hn
  have h₂ : height p ^ 2 ≤ A ^ 3 * B ^ 2 := by
    refine (Nat.pow_le_pow_left hH 2).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA (by decide))
  have h₃ : height p ^ 3 ≤ A ^ 3 * B ^ 3 := (Nat.pow_le_pow_left hH 3).trans_eq (mul_pow _ _ _)
  have hs : height p ^ 3 + height p ^ 2 * P ≤ A ^ 3 * (B ^ 3 + B ^ 2 * R) := by
    rw [mul_add, ← mul_assoc]
    exact Nat.add_le_add h₃ (Nat.mul_le_mul h₂ hP)
  have hq' := query_factor_le (by omega : 0 < Nat.clog 2 p) hq
  refine (Nat.mul_le_mul hq' (Nat.mul_le_mul_left (2 ^ (C * a) * n ^ c) hs)).trans_eq ?_
  change 2 ^ (18 * a) * (2 ^ (C * a) * n ^ c * (A ^ 3 * (B ^ 3 + B ^ 2 * R))) =
    2 ^ ((C + 24) * a) * n ^ (c + 18) * (B ^ 3 + B ^ 2 * R)
  rw [← mul_assoc, ← mul_assoc, ← absorb]

theorem charge_lower (hn : 2 ≤ Nat.clog 2 p) (q C c K k : ℕ) :
    weighted (Nat.clog 2 p) C c K k ≤
      charge p C c (products (Nat.clog 2 p) K k) q := by
  have hh := height_lower hn
  unfold charge
  dsimp only
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.pow_le_pow_left hh _)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)))

theorem envelope_le (hn : 2 ≤ Nat.clog 2 p) (C c K k : ℕ) :
    envelope p C c K k ≤ weighted (Nat.clog 2 p) (C + 24) (c + 18) K k :=
  charge_le hn (calls_le p) le_rfl C c

/-- The leading coefficient of the full expression with the actual lift
height and any admissible query count, including the worst-case budget. -/
theorem charge_natural_limit {Q : ℕ → ℕ}
    (hQ : ∀ᶠ p : ℕ in atTop, Q p ≤ 2 ^ (11 * BallSearch.axes (Nat.clog 2 p) + 5))
    (C c : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun p : ℕ =>
      Real.log (charge p C c (products (Nat.clog 2 p) K k) (Q p)) / naturalScale p)
        atTop (𝓝 (2 * Real.sqrt 2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (weighted_natural_limit C c hK k) (weighted_natural_limit (C + 24) (c + 18) hK k) ?_ ?_
  · filter_upwards [bit_length_tendsto.eventually_ge_atTop 2] with p hn
    refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) (Real.sqrt_nonneg _)
    · exact Nat.cast_pos.mpr (budget_pos hn _ _ _ _ _)
    · exact Nat.cast_le.mpr (charge_lower hn _ _ _ _ _)
  · filter_upwards [bit_length_tendsto.eventually_ge_atTop 2, hQ] with p hn hq
    refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) (Real.sqrt_nonneg _)
    · exact Nat.cast_pos.mpr ((budget_pos hn (digits _) C c K k).trans_le
        (charge_lower hn _ _ _ _ _))
    · exact Nat.cast_le.mpr (charge_le hn hq le_rfl C c)

theorem envelope_natural_limit (C c : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun p : ℕ => Real.log (envelope p C c K k) / naturalScale p)
      atTop (𝓝 (2 * Real.sqrt 2)) :=
  charge_natural_limit (Q := calls) (Eventually.of_forall calls_le) C c hK k

/-- Conditional on the per-query cost expression, with the full search
budget and the actual lift height substituted. -/
theorem of_le_envelope (C c K k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ t : ℕ, t ≤ envelope p C c K k →
      (t : ℝ) ≤ Real.exp ((2 * Real.sqrt 2 + ε) * naturalScale p) := by
  filter_upwards [bit_length_tendsto.eventually_ge_atTop 2,
    of_le_weighted (C + 24) (c + 18) K k hε] with p hn hp
  exact fun t ht => hp t (ht.trans (envelope_le hn C c K k))

/-- Uniform over the input group elements and all modular counters.
The number of counted queries is read from the search itself. -/
theorem of_le_run (C c K k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p) (P t : ℕ),
      P ≤ products (Nat.clog 2 p) K k →
      t ≤ charge p C c P (BallSearch.run g h f).1 →
      (t : ℝ) ≤ Real.exp ((2 * Real.sqrt 2 + ε) * naturalScale p) := by
  filter_upwards [of_le_envelope C c K k hε] with p hp
  intro g h f P t hP ht
  exact hp t (ht.trans (charge_le_envelope hP (run_le_calls g h f) C c))

/-- The chosen height applies uniformly to every admissible search rank,
including rank zero, once the modular ball branch is active. -/
theorem lift_lt_height [Fact p.Prime] (g h : (ZMod p)ˣ) (C : ℤ) {j N : ℕ}
    (hn : 58 ≤ Nat.clog 2 p) (hj : j ≤ BallSearch.axes (Nat.clog 2 p))
    (hN : N ≤ BallSearch.axes (Nat.clog 2 p) * BallSearch.ballBase (Nat.clog 2 p) ^ 2) :
    let n := Nat.clog 2 p
    BallLift.lift g h (BallSearch.axes n) (BallSearch.ballBase n) (digits n) C j N <
      2 ^ height p := by
  have hb := BallSearch.ballBase_ge_two hn
  exact BallLift.lift_lt_uniform g h C _ hb hj hN
    (BallSearch.ballBase_safe (Fact.out : p.Prime).one_lt hb)

/-- The exact binary logarithm asymptotic of the uniform lift height. -/
theorem height_log_limit :
    Tendsto (fun p : ℕ => Real.logb 2 (height p) / X (Nat.clog 2 p))
      atTop (𝓝 (Real.sqrt 2)⁻¹) := by
  have hr := radix_limit.comp bit_length_tendsto
  have hu := ((overhead_limit 2 6).comp bit_length_tendsto).add hr
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr hu ?_ ?_
  · filter_upwards [bit_length_tendsto.eventually_ge_atTop 2] with p hn
    let n := Nat.clog 2 p
    have hb : 0 < radix n (digits n) := by unfold radix; positivity
    have hh := hb.trans_le (height_lower hn)
    apply div_le_div_of_nonneg_right _ (X_pos hn).le
    change ((n ⌈/⌉ digits n : ℕ) : ℝ) ≤ Real.logb 2 (height p)
    rw [← log_radix]
    exact (Real.logb_le_logb (by norm_num) (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hh)).mpr
      (Nat.cast_le.mpr (height_lower hn))
  · filter_upwards [bit_length_tendsto.eventually_ge_atTop 2] with p hn
    let n := Nat.clog 2 p
    have hn' : 2 ≤ n := hn
    have hb : 0 < radix n (digits n) := by unfold radix; positivity
    have hh := hb.trans_le (height_lower hn)
    have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hh)
      (by positivity : 0 < (2 : ℝ) ^ (2 * outer n) * n ^ 6 * (radix n (digits n) : ℝ))).mpr
        (by exact_mod_cast (height_le hn))
    rw [Real.logb_mul (by positivity) (by positivity), log_radix] at h
    simpa only [Function.comp_apply, add_div] using
      div_le_div_of_nonneg_right h (X_pos hn).le

theorem height_natural_limit :
    Tendsto (fun p : ℕ => Real.log (height p) / naturalScale p)
      atTop (𝓝 (Real.sqrt 2)⁻¹) := by
  have h := height_log_limit.mul scale_conversion
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [bit_length_tendsto.eventually_ge_atTop 2] with p hn
  have hx := X_pos hn
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simp only [Real.logb]
  field_simp

end DLog.BallLimit
