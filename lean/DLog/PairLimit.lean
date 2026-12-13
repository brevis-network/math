import DLog.BallLimit

/-!
# Leading constant for paired coordinates in the ball search

The digit count is rounded up to an even integer. One product factor of
degree three in the rounded square-root scale is charged per pair. The
integer budgets below include the uniform lift height and the actual count
of modular queries returned by the search. The cost implication assumes
bounds on the number of products and on the work charged to each query.
-/

namespace DLog.PairLimit

open Filter DLog.Cost
open DLog.BallLimit (outer outer_eq_axes radix log_radix overhead_limit
  radix_limit_of_digits calls run_le_calls calls_le query_factor_le)
open scoped Topology

variable {n K : ℕ}

/-- Smallest even integer greater than or equal to the rounded dimension. -/
def digits (n : ℕ) : ℕ := 2 * ((dimension n 3 + 1) / 2)

theorem digits_even (n : ℕ) : Even (digits n) :=
  ⟨(dimension n 3 + 1) / 2, by unfold digits; omega⟩

theorem digits_round (n : ℕ) :
    dimension n 3 ≤ digits n ∧ digits n ≤ dimension n 3 + 1 := by
  unfold digits
  omega

theorem digits_eq (hn : 3 ≤ n) :
    digits n = 2 * ((⌈Real.sqrt (8 * (n : ℝ) / (3 * (Nat.clog 2 n : ℝ)))⌉₊ + 1) / 2) := by
  rw [digits, dimension_eq_ceilDigits (by omega : 2 ≤ n) (by omega),
    ceilDigits_eq (by omega : 2 ≤ n) (by decide)]
  push_cast
  rfl

theorem digits_twice (n : ℕ) : 2 * (digits n / 2) = digits n := by
  unfold digits
  omega

private theorem sq_upper (hn : 2 ≤ n) : dimension n 3 ^ 2 ≤ 8 * n :=
  (Nat.le_mul_of_pos_right _ (clog_bounds hn).1).trans
    (dimension_square_bounds hn le_rfl (by decide)).2

theorem digits_bounds (hn : 9 ≤ n) : 2 ≤ digits n ∧ digits n ≤ n := by
  have hd := (dimension_bounds (by omega : 2 ≤ n) 3).1
  have hs := sq_upper (by omega : 2 ≤ n)
  have h : dimension n 3 < n := by
    by_contra! he
    nlinarith [Nat.pow_le_pow_left he 2]
  unfold digits
  omega

theorem digits_le_axes (hn : 2 ≤ n) : digits n ≤ 4 * BallSearch.axes n := by
  have h : dimension n 3 ≤ 3 * BallSearch.axes n := by
    by_contra! he
    nlinarith [Nat.pow_le_pow_left he.le 2, BallSearch.axes_lower n, sq_upper hn]
  have ha := BallSearch.axes_pos n
  have hd := (digits_round n).2
  omega

private theorem log_pos (hn : 2 ≤ n) : 0 < Real.logb 2 n :=
  Real.logb_pos (by norm_num) (by exact_mod_cast hn : (1 : ℝ) < n)

theorem digits_limit :
    Tendsto (fun n : ℕ => (digits n : ℝ) * Real.logb 2 n / X n)
      atTop (𝓝 (Real.sqrt (8 / 3))) := by
  have hl := dimension_limit (by decide : 0 < 3)
  rw [Nat.cast_ofNat] at hl
  have hu := hl.add log_div_X_tendsto
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (digits_round n).1) (log_pos hn).le)
      (X_pos hn).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [← add_div, ← add_one_mul]
    have hd := Nat.cast_le (α := ℝ) |>.mpr (digits_round n).2
    rw [Nat.cast_add, Nat.cast_one] at hd
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd (log_pos hn).le)
      (X_pos hn).le

theorem radix_limit :
    Tendsto (fun n : ℕ => ((n ⌈/⌉ digits n : ℕ) : ℝ) / X n)
      atTop (𝓝 (Real.sqrt (8 / 3))⁻¹) :=
  radix_limit_of_digits (by positivity) digits_limit

/-- The cubic scan competes with two frequency loops and one expansion
per pair. For a dimension constant `w`, this costs `3w/4` in products. -/
noncomputable def leading (w : ℝ) : ℝ := max (3 / w) (2 / w + 3 * w / 4)

private theorem sqrt_relation : Real.sqrt (8 / 3) = 2 * Real.sqrt 6 / 3 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 3)
  have h' := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  nlinarith [Real.sqrt_nonneg (8 / 3), Real.sqrt_nonneg 6]

theorem leading_optimum : leading (Real.sqrt (8 / 3)) = Real.sqrt 6 := by
  have hw : 0 < Real.sqrt (8 / 3) := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hA : 3 / Real.sqrt (8 / 3) ≤ Real.sqrt 6 :=
    (div_le_iff₀ hw).mpr (by rw [sqrt_relation]; nlinarith)
  have hB : 2 / Real.sqrt (8 / 3) = Real.sqrt 6 / 2 :=
    (div_eq_iff hw.ne').mpr (by rw [sqrt_relation]; nlinarith)
  rw [leading, hB, show Real.sqrt 6 / 2 + 3 * Real.sqrt (8 / 3) / 4 = Real.sqrt 6 by
    rw [sqrt_relation]; ring, max_eq_right hA]

theorem leading_min {w : ℝ} (hw : 0 < w) : Real.sqrt 6 ≤ leading w := by
  refine le_max_of_le_right ?_
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have h : Real.sqrt 6 - 3 * w / 4 ≤ 2 / w :=
    (le_div_iff₀ hw).mpr (by nlinarith [sq_nonneg (3 * w - 2 * Real.sqrt 6)])
  linarith

theorem leading_eq_iff {w : ℝ} (hw : 0 < w) :
    leading w = Real.sqrt 6 ↔ w = Real.sqrt (8 / 3) := by
  constructor
  · intro he
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
    have h : 2 / w + 3 * w / 4 ≤ Real.sqrt 6 := (le_max_right _ _).trans_eq he
    have h' := (div_le_iff₀ hw).mp (show 2 / w ≤ Real.sqrt 6 - 3 * w / 4 by linarith)
    have hz : (3 * w - 2 * Real.sqrt 6) ^ 2 = 0 := by
      nlinarith [sq_nonneg (3 * w - 2 * Real.sqrt 6)]
    rw [sqrt_relation]
    linarith [sq_eq_zero_iff.mp hz]
  · rintro rfl
    exact leading_optimum

/-- Integer budget at any even digit count `d`, before accounting for
the full lift height and the number of modular search queries. -/
def budget (n d C c K k : ℕ) : ℕ :=
  2 ^ (C * outer n) * n ^ c *
    (radix n d ^ 3 + radix n d ^ 2 * SharpLimits.factor n 3 K k ^ (d / 2))

def weighted (n C c K k : ℕ) : ℕ := budget n (digits n) C c K k

theorem weighted_eq (n C c K k : ℕ) :
    let d := digits n
    let B := 2 ^ (n ⌈/⌉ d)
    weighted n C c K k =
      2 ^ (C * outer n) * n ^ c *
        (B ^ 3 + B ^ 2 * (K * scale n ^ 3 * Nat.clog 2 n ^ k) ^ (d / 2)) := rfl

theorem budget_pos (hn : 2 ≤ n) (d C c K k : ℕ) : 0 < budget n d C c K k := by
  unfold budget radix
  positivity

section General

variable {d : ℕ → ℕ} {w : ℝ}

/-- Each product factor contributes three half-powers of the bit length,
and the number of factors is exactly half the digit count. -/
theorem product_limit (he : ∀ n, Even (d n))
    (hd : Tendsto (fun n => (d n : ℝ) * Real.logb 2 n / X n) atTop (𝓝 w))
    (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun n => Real.logb 2 ((SharpLimits.factor n 3 K k : ℝ) ^ (d n / 2)) / X n)
      atTop (𝓝 (3 * w / 4)) := by
  have h := ((SharpLimits.factor_log_ratio 3 hK k).mul hd).div_const 2
  rw [Nat.cast_ofNat, show 3 / 2 * w / 2 = 3 * w / 4 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hl := log_pos hn
  have heq : (d n : ℝ) = 2 * ((d n / 2 : ℕ) : ℝ) := by
    obtain ⟨j,hj⟩ := he n
    exact_mod_cast (show d n = 2 * (d n / 2) by omega)
  rw [Real.logb_pow, heq]
  field_simp

private theorem factor_pos (hn : 2 ≤ n) (hK : 1 ≤ K) (k : ℕ) :
    0 < (SharpLimits.factor n 3 K k : ℝ) := by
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

theorem budget_log_limit (hw : 0 < w) (he : ∀ n, Even (d n))
    (hd : Tendsto (fun n => (d n : ℝ) * Real.logb 2 n / X n) atTop (𝓝 w))
    (C c : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun n : ℕ => Real.logb 2 (budget n (d n) C c K k) / X n)
      atTop (𝓝 (leading w)) := by
  let u (n : ℕ) := (radix n (d n) : ℝ) ^ 3
  let v (n : ℕ) := (radix n (d n) : ℝ) ^ 2 * (SharpLimits.factor n 3 K k : ℝ) ^ (d n / 2)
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
  have hB : Tendsto (fun n => Real.logb 2 (v n) / X n) atTop (𝓝 (2 / w + 3 * w / 4)) := by
    rw [div_eq_mul_inv 2 w]
    refine ((hrad.const_mul 2).add (product_limit he hd hK k)).congr' ?_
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
theorem budget_natural_limit (hw : 0 < w) (he : ∀ n, Even (d n))
    (hd : Tendsto (fun n => (d n : ℝ) * Real.logb 2 n / X n) atTop (𝓝 w))
    (C c : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun p : ℕ => Real.log (budget (Nat.clog 2 p) (d (Nat.clog 2 p)) C c K k) /
      naturalScale p) atTop (𝓝 (leading w)) := by
  have h := ((budget_log_limit hw he hd C c hK k).comp bit_length_tendsto).mul scale_conversion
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
theorem budget_eventually (hw : 0 < w) (he : ∀ n, Even (d n))
    (hd : Tendsto (fun n => (d n : ℝ) * Real.logb 2 n / X n) atTop (𝓝 w))
    (C c K k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, (budget (Nat.clog 2 p) (d (Nat.clog 2 p)) C c K k : ℝ) ≤
      Real.exp ((leading w + ε) * naturalScale p) := by
  have h := budget_natural_limit hw he hd C c (Nat.succ_pos K) k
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
      atTop (𝓝 (Real.sqrt 6)) := by
  rw [← leading_optimum]
  exact budget_log_limit (by positivity) digits_even digits_limit C c hK k

/-- The balanced expression has precisely the same leading constant in
the natural logarithm convention for subexponential complexity. -/
theorem weighted_natural_limit (C c : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun p : ℕ => Real.log (weighted (Nat.clog 2 p) C c K k) / naturalScale p)
      atTop (𝓝 (Real.sqrt 6)) := by
  rw [← leading_optimum]
  exact budget_natural_limit (by positivity) digits_even digits_limit C c hK k

theorem weighted_eventually (C c K k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, (weighted (Nat.clog 2 p) C c K k : ℝ) ≤
      Real.exp ((Real.sqrt 6 + ε) * naturalScale p) := by
  rw [← leading_optimum]
  exact budget_eventually (by positivity) digits_even digits_limit C c K k hε

/-- Uniform in every count satisfying the displayed integer bound.
No primality assumption is needed for this implication. -/
theorem of_le_weighted (C c K k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ t : ℕ, t ≤ weighted (Nat.clog 2 p) C c K k →
      (t : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * naturalScale p) := by
  filter_upwards [weighted_eventually C c K k hε] with p hp
  exact fun _ ht => (Nat.cast_le.mpr ht).trans hp

/-- Apply the bound when the number of Gaussian products is available as
a separate estimate for paired filter coordinates. -/
theorem of_le_products (C c K k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ P t : ℕ,
      let n := Nat.clog 2 p
      let d := digits n
      let B := 2 ^ (n ⌈/⌉ d)
      P ≤ (K * scale n ^ 3 * Nat.clog 2 n ^ k) ^ (d / 2) →
      t ≤ 2 ^ (C * outer n) * n ^ c * (B ^ 3 + B ^ 2 * P) →
      (t : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * naturalScale p) := by
  filter_upwards [of_le_weighted C c K k hε] with p hp
  intro P t n d B hP ht
  refine hp t (ht.trans ?_)
  rw [weighted_eq]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hP) _)

theorem count_eventually {T : ℕ → ℕ} (C c K k : ℕ)
    (hT : ∀ᶠ p : ℕ in atTop, T p ≤ weighted (Nat.clog 2 p) C c K k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, (T p : ℝ) ≤
      Real.exp ((Real.sqrt 6 + ε) * Real.sqrt (Real.log p * Real.log (Real.log p))) := by
  filter_upwards [of_le_weighted C c K k hε, hT] with p hp ht
  exact hp _ ht

/-! ## Height and query overhead for the actual ball parameters -/

variable {p q P : ℕ}

/-- The common exponent bound for the positive lift at all smaller ranks. -/
def height (p : ℕ) : ℕ :=
  let n := Nat.clog 2 p
  BallLift.uniformHeight p (BallSearch.axes n) (BallSearch.ballBase n) (digits n)

/-- An allowance for the number of ordinary products at one frequency. -/
def products (n K k : ℕ) : ℕ := SharpLimits.factor n 3 K k ^ (digits n / 2)

/-- A local choice at every coordinate and a quadrature choice at
every pair combine into a cubic scale factor for each pair. -/
theorem groups_le_products {A B G Q i j : ℕ}
    (hG : G ≤ (A * scale n * Nat.clog 2 n ^ i) ^ digits n)
    (hQ : Q ≤ (B * scale n * Nat.clog 2 n ^ j) ^ (digits n / 2)) :
    G * Q ≤ products n (A ^ 2 * B) (2 * i + j) := by
  refine (Nat.mul_le_mul hG hQ).trans_eq ?_
  conv_lhs => lhs; rw [← digits_twice n, pow_mul]
  rw [← mul_pow, products, SharpLimits.factor, pow_add, mul_comm 2 i, pow_mul]
  ring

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
  have hd := ((dimension_bounds hn 3).1).trans_le (digits_round _).1
  rw [height_eq]
  exact le_trans
    (Nat.le_mul_of_pos_left _ hd)
    ((Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ (by omega :
      0 < Nat.clog 2 p)).trans (Nat.le_add_left _ _)))

theorem height_le (hn : 9 ≤ Nat.clog 2 p) :
    let n := Nat.clog 2 p
    height p ≤ 2 ^ (2 * outer n) * n ^ 6 * radix n (digits n) := by
  intro n
  have hn9 : 9 ≤ n := hn
  have hn' : 2 ≤ n := by omega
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
  have hd : d ≤ n := (digits_bounds hn9).2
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
theorem charge_le (hn : 9 ≤ Nat.clog 2 p)
    (hq : q ≤ 2 ^ (11 * BallSearch.axes (Nat.clog 2 p) + 5))
    {K k : ℕ} (hP : P ≤ products (Nat.clog 2 p) K k) (C c : ℕ) :
    charge p C c P q ≤ weighted (Nat.clog 2 p) (C + 24) (c + 18) K k := by
  let n := Nat.clog 2 p
  let a := outer n
  let B := radix n (digits n)
  let A := 2 ^ (2 * a) * n ^ 6
  let R := products n K k
  have hn' : 9 ≤ n := hn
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

theorem envelope_le (hn : 9 ≤ Nat.clog 2 p) (C c K k : ℕ) :
    envelope p C c K k ≤ weighted (Nat.clog 2 p) (C + 24) (c + 18) K k :=
  charge_le hn (calls_le p) le_rfl C c

/-- The leading coefficient of the full expression with the actual lift
height and any admissible query count, including the worst-case budget. -/
theorem charge_natural_limit {Q : ℕ → ℕ}
    (hQ : ∀ᶠ p : ℕ in atTop, Q p ≤ 2 ^ (11 * BallSearch.axes (Nat.clog 2 p) + 5))
    (C c : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun p : ℕ =>
      Real.log (charge p C c (products (Nat.clog 2 p) K k) (Q p)) / naturalScale p)
        atTop (𝓝 (Real.sqrt 6)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (weighted_natural_limit C c hK k) (weighted_natural_limit (C + 24) (c + 18) hK k) ?_ ?_
  · filter_upwards [bit_length_tendsto.eventually_ge_atTop 2] with p hn
    refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) (Real.sqrt_nonneg _)
    · exact Nat.cast_pos.mpr (budget_pos hn _ _ _ _ _)
    · exact Nat.cast_le.mpr (charge_lower hn _ _ _ _ _)
  · filter_upwards [bit_length_tendsto.eventually_ge_atTop 9, hQ] with p hn hq
    refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) (Real.sqrt_nonneg _)
    · have hn2 : 2 ≤ Nat.clog 2 p := by omega
      exact Nat.cast_pos.mpr ((budget_pos hn2 (digits _) C c K k).trans_le
        (charge_lower hn2 _ _ _ _ _))
    · exact Nat.cast_le.mpr (charge_le hn hq le_rfl C c)

theorem envelope_natural_limit (C c : ℕ) (hK : 1 ≤ K) (k : ℕ) :
    Tendsto (fun p : ℕ => Real.log (envelope p C c K k) / naturalScale p)
      atTop (𝓝 (Real.sqrt 6)) :=
  charge_natural_limit (Q := calls) (Eventually.of_forall calls_le) C c hK k

/-- Conditional on the per-query cost expression, with the full search
budget and the actual lift height substituted. -/
theorem of_le_envelope (C c K k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ t : ℕ, t ≤ envelope p C c K k →
      (t : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * naturalScale p) := by
  filter_upwards [bit_length_tendsto.eventually_ge_atTop 9,
    of_le_weighted (C + 24) (c + 18) K k hε] with p hn hp
  exact fun t ht => hp t (ht.trans (envelope_le hn C c K k))

/-- Uniform over the input group elements and all modular counters.
The number of counted queries is read from the search itself. -/
theorem of_le_run (C c K k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p) (P t : ℕ),
      P ≤ products (Nat.clog 2 p) K k →
      t ≤ charge p C c P (BallSearch.run g h f).1 →
      (t : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * naturalScale p) := by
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
      atTop (𝓝 (Real.sqrt (8 / 3))⁻¹) := by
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
  · filter_upwards [bit_length_tendsto.eventually_ge_atTop 9] with p hn9
    have hn : 2 ≤ Nat.clog 2 p := by omega
    let n := Nat.clog 2 p
    have hn' : 2 ≤ n := hn
    have hb : 0 < radix n (digits n) := by unfold radix; positivity
    have hh := hb.trans_le (height_lower hn)
    have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hh)
      (by positivity : 0 < (2 : ℝ) ^ (2 * outer n) * n ^ 6 * (radix n (digits n) : ℝ))).mpr
        (by exact_mod_cast (height_le hn9))
    rw [Real.logb_mul (by positivity) (by positivity), log_radix] at h
    simpa only [Function.comp_apply, add_div] using
      div_le_div_of_nonneg_right h (X_pos hn).le

theorem height_natural_limit :
    Tendsto (fun p : ℕ => Real.log (height p) / naturalScale p)
      atTop (𝓝 (Real.sqrt (8 / 3))⁻¹) := by
  have h := height_log_limit.mul scale_conversion
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [bit_length_tendsto.eventually_ge_atTop 2] with p hn
  have hx := X_pos hn
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simp only [Real.logb]
  field_simp

end DLog.PairLimit
