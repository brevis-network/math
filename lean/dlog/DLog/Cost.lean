import DLog.FiniteField

/-!
# Balancing the digit parameters in the conditional cost estimate

Here `c` is the integer coefficient in the denominator of `8n / (c ℓ)`.
Both 5 and 3 are allowed. The estimates concern the arithmetic of a supplied
bound `t ≤ H^A n^(K d)`. They do not establish this premise for a program.
-/

namespace DLog.Cost

open DLog.FiniteField

variable {n c d A K t : ℕ}

/-- Integer formula for the ceiling of the square root, before capping at `n`. -/
def ceilDigits (n c : ℕ) : ℕ :=
  1 + Nat.sqrt ((8 * n - 1) / (c * Nat.clog 2 n))

/-- Number of digits. The cap handles the smallest input sizes. -/
def dimension (n c : ℕ) : ℕ := min n (ceilDigits n c)

/-- Integer upper bound for the balancing scale. -/
def scale (n : ℕ) : ℕ := 1 + Nat.sqrt (n * Nat.clog 2 n)

/-- The exact height from (4), now parameterized by bit length. -/
def H (n d : ℕ) : ℕ := height n d (2 ^ (n ⌈/⌉ d))

theorem H_eq_height_radix (p d : ℕ) :
    H (Nat.clog 2 p) d = height (Nat.clog 2 p) d (radix p d) := rfl

theorem clog_bounds (hn : 2 ≤ n) : 0 < Nat.clog 2 n ∧ Nat.clog 2 n ≤ n :=
  ⟨Nat.clog_pos (by decide) hn, (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le⟩

/-- Exact comparison with a candidate number of digits, including perfect squares. -/
theorem ceilDigits_le_iff (hn : 2 ≤ n) (hc : 0 < c) (k : ℕ) :
    ceilDigits n c ≤ k ↔ 8 * n ≤ k ^ 2 * (c * Nat.clog 2 n) := by
  have hpos := Nat.mul_pos hc (clog_bounds hn).1
  rw [ceilDigits, Nat.add_comm 1, Nat.add_one_le_iff, Nat.sqrt_lt', Nat.div_lt_iff_lt_mul hpos]
  omega

theorem ceilDigits_eq (hn : 2 ≤ n) (hc : 0 < c) :
    ceilDigits n c = ⌈Real.sqrt (8 * (n : ℝ) / (c * (Nat.clog 2 n : ℝ)))⌉₊ := by
  have hpos : 0 < (c : ℝ) * (Nat.clog 2 n : ℝ) := by
    exact_mod_cast Nat.mul_pos hc (clog_bounds hn).1
  apply eq_of_forall_ge_iff
  intro k
  rw [ceilDigits_le_iff hn hc, Nat.ceil_le, Real.sqrt_le_left (Nat.cast_nonneg _),
    div_le_iff₀ hpos]
  norm_cast

theorem dimension_bounds (hn : 2 ≤ n) (c : ℕ) :
    0 < dimension n c ∧ dimension n c ≤ n := by
  unfold dimension ceilDigits
  omega

/-- In particular the cap never changes the coefficient-5 choice for `n ≥ 2`. -/
theorem dimension_eq_ceilDigits (hn : 2 ≤ n) (hcn : 8 ≤ c * n) :
    dimension n c = ceilDigits n c := by
  have hc : 0 < c := Nat.pos_of_ne_zero (by intro h; simp [h] at hcn)
  apply Nat.min_eq_right
  rw [ceilDigits_le_iff hn hc]
  calc
    8 * n ≤ c * n * n := Nat.mul_le_mul_right n hcn
    _ ≤ c * n * n * Nat.clog 2 n := Nat.le_mul_of_pos_right _ (clog_bounds hn).1
    _ = _ := by ring

theorem ceilDigits_square_lower (hn : 2 ≤ n) (hc : 0 < c) (hc' : c ≤ 8) :
    n ≤ ceilDigits n c ^ 2 * Nat.clog 2 n := by
  have hlo := (ceilDigits_le_iff hn hc (ceilDigits n c)).mp le_rfl
  refine Nat.le_of_mul_le_mul_left (c := 8) ?_ (by decide)
  calc
    8 * n ≤ ceilDigits n c ^ 2 * (c * Nat.clog 2 n) := hlo
    _ ≤ ceilDigits n c ^ 2 * (8 * Nat.clog 2 n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc')
    _ = _ := by ring

theorem ceilDigits_square_upper (hn : 2 ≤ n) (hc : 3 ≤ c) :
    ceilDigits n c ^ 2 * Nat.clog 2 n ≤ 8 * n := by
  let k := Nat.sqrt ((8 * n - 1) / (c * Nat.clog 2 n))
  change (1 + k) ^ 2 * Nat.clog 2 n ≤ 8 * n
  by_cases hk : k < 2
  · have hsq := Nat.pow_le_pow_left (show 1 + k ≤ 2 by omega) 2
    exact (Nat.mul_le_mul hsq (clog_bounds hn).2).trans (Nat.mul_le_mul_right n (by decide))
  · have hsq : (1 + k) ^ 2 ≤ 3 * k ^ 2 := by
      have hk' : 2 ≤ k := by omega
      nlinarith [Nat.mul_le_mul_left k hk']
    have hprev : k ^ 2 * (c * Nat.clog 2 n) < 8 * n := by
      rw [← not_le, ← ceilDigits_le_iff hn (by omega : 0 < c)]
      change ¬1 + k ≤ k
      omega
    calc
      (1 + k) ^ 2 * Nat.clog 2 n ≤ (3 * k ^ 2) * Nat.clog 2 n := Nat.mul_le_mul_right _ hsq
      _ ≤ (c * k ^ 2) * Nat.clog 2 n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      _ = k ^ 2 * (c * Nat.clog 2 n) := by ring
      _ ≤ 8 * n := hprev.le

theorem dimension_square_bounds (hn : 2 ≤ n) (hc : 3 ≤ c) (hc' : c ≤ 8) :
    n ≤ dimension n c ^ 2 * Nat.clog 2 n ∧ dimension n c ^ 2 * Nat.clog 2 n ≤ 8 * n := by
  constructor
  · unfold dimension
    rcases le_total (ceilDigits n c) n with h | h
    · rw [min_eq_right h]
      exact ceilDigits_square_lower hn (by omega) hc'
    · rw [min_eq_left h, sq]
      exact (Nat.le_mul_of_pos_left n (by omega : 0 < n)).trans
        (Nat.le_mul_of_pos_right _ (clog_bounds hn).1)
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (min_le_right n (ceilDigits n c)) 2)).trans
      (ceilDigits_square_upper hn hc)

/-- The two exponent contributions are both bounded at the balancing scale. -/
theorem balance {d : ℕ} (hd : 0 < d)
    (hlo : n ≤ d ^ 2 * Nat.clog 2 n) (hhi : d ^ 2 * Nat.clog 2 n ≤ 8 * n) :
    n ⌈/⌉ d ≤ d * Nat.clog 2 n ∧ d * Nat.clog 2 n ≤ 3 * scale n := by
  constructor
  · rw [ceilDiv_le_iff_le_mul hd, ← mul_assoc, ← sq]
    exact hlo
  · have hscale : n * Nat.clog 2 n ≤ scale n ^ 2 := by
      rw [scale, Nat.add_comm 1]
      exact (Nat.lt_succ_sqrt' _).le
    apply Nat.mul_self_le_mul_self_iff.mp
    calc
      _ = (d ^ 2 * Nat.clog 2 n) * Nat.clog 2 n := by ring
      _ ≤ (8 * n) * Nat.clog 2 n := Nat.mul_le_mul_right _ hhi
      _ = 8 * (n * Nat.clog 2 n) := by ring
      _ ≤ 9 * scale n ^ 2 := Nat.mul_le_mul (by decide) hscale
      _ = _ := by ring

/-- Separate the dependence on the radix from the polynomial overhead. -/
theorem height_le_poly_mul {B : ℕ} (hn : 0 < n) (hd : d ≤ n) (hB : 0 < B) :
    height n d B ≤ 8 * n ^ 3 * B ^ 2 := by
  have hn3 : n ≤ n ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hn (by decide : 1 ≤ 3)
  have hB2 : B ≤ B ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hB (by decide : 1 ≤ 2)
  have hmain : n ≤ n ^ 3 * B ^ 2 :=
    hn3.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hsmall : n ^ 2 * B ≤ n ^ 3 * B ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hn (by decide)) hB2
  calc
    height n d B ≤ height n n B := by unfold height; gcongr
    _ = 1 + 2 * n + n ^ 3 * B ^ 2 + n ^ 2 * B := by unfold height; ring
    _ ≤ 8 * (n ^ 3 * B ^ 2) := by omega
    _ = _ := by ring

/-- Exact exponent before balancing, with leading term `2 ⌈n/d⌉`. -/
theorem H_le_unbalanced (hn : 2 ≤ n) (hd : d ≤ n) :
    H n d ≤ 2 ^ (3 + 3 * Nat.clog 2 n + 2 * (n ⌈/⌉ d)) := by
  calc
    H n d ≤ 8 * n ^ 3 * (2 ^ (n ⌈/⌉ d)) ^ 2 :=
      height_le_poly_mul (by omega) hd (by positivity)
    _ ≤ 8 * (2 ^ Nat.clog 2 n) ^ 3 * (2 ^ (n ⌈/⌉ d)) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8
        (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _))
    _ = _ := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring

theorem clog_add_one_le_scale (hn : 2 ≤ n) : Nat.clog 2 n + 1 ≤ scale n := by
  unfold scale
  rw [Nat.add_comm 1]
  exact Nat.add_le_add_right
    (Nat.le_sqrt.mpr (Nat.mul_le_mul_right _ (clog_bounds hn).2)) _

/-- For the balanced dimension, the exponent is at most nine times the integer scale. -/
theorem H_le (hn : 2 ≤ n) (hc : 3 ≤ c) (hc' : c ≤ 8) :
    H n (dimension n c) ≤ 2 ^ (9 * scale n) := by
  obtain ⟨hd, hdn⟩ := dimension_bounds hn c
  obtain ⟨hlo, hhi⟩ := dimension_square_bounds hn hc hc'
  obtain ⟨hceil, hdim⟩ := balance hd hlo hhi
  have hlog := clog_add_one_le_scale hn
  exact (H_le_unbalanced hn hdn).trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- This statement takes the cost estimate as a hypothesis. All constants and the
input size are explicit, including the integer rounding of both parameters. -/
theorem cost_le (hn : 2 ≤ n) (hc : 3 ≤ c) (hc' : c ≤ 8)
    (ht : t ≤ H n (dimension n c) ^ A * n ^ (K * dimension n c)) :
    t ≤ 2 ^ ((9 * A + 3 * K) * scale n) := by
  obtain ⟨hlo, hhi⟩ := dimension_square_bounds hn hc hc'
  have hdim := (balance (dimension_bounds hn c).1 hlo hhi).2
  calc
    t ≤ H n (dimension n c) ^ A * n ^ (K * dimension n c) := ht
    _ ≤ (2 ^ (9 * scale n)) ^ A * (2 ^ Nat.clog 2 n) ^ (K * dimension n c) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (H_le hn hc hc') _)
        (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _)
    _ = 2 ^ (9 * scale n * A + K * (dimension n c * Nat.clog 2 n)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ 2 ^ (9 * scale n * A + K * (3 * scale n)) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_left K hdim) _)
    _ = _ := by congr 1; ring

/-- Original coefficient 5, stated with the exact uncapped integer formula. -/
theorem cost_le_five (hn : 2 ≤ n)
    (ht : t ≤ H n (ceilDigits n 5) ^ A * n ^ (K * ceilDigits n 5)) :
    t ≤ 2 ^ ((9 * A + 3 * K) * scale n) := by
  rw [← dimension_eq_ceilDigits hn (by omega : 8 ≤ 5 * n)] at ht
  exact cost_le hn (by decide : 3 ≤ 5) (by decide) ht

/-- Coefficient 3, retaining the cap `d ≤ n` for small sizes. -/
theorem cost_le_three (hn : 2 ≤ n)
    (ht : t ≤ H n (dimension n 3) ^ A * n ^ (K * dimension n 3)) :
    t ≤ 2 ^ ((9 * A + 3 * K) * scale n) :=
  cost_le hn (by decide : 3 ≤ 3) (by decide) ht

/-- The real-valued scale used in the complexity statement. -/
noncomputable def X (n : ℕ) : ℝ := Real.sqrt (n * Real.logb 2 n)

theorem scale_le_X (hn : 2 ≤ n) : (scale n : ℝ) ≤ 3 * X n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.logb 2 n := by
    have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) (by linarith : (0 : ℝ) < n)).mpr hn'
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  have hclog : (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 n := by
    have he : ⌈Real.logb 2 n⌉₊ = Nat.clog 2 n := by
      simpa using Real.natCeil_logb_natCast 2 n
    rw [← he]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.logb 2 n)]
  have harg : 1 ≤ (n : ℝ) * Real.logb 2 n :=
    one_le_mul_of_one_le_of_one_le (by linarith) hlog
  have hone : 1 ≤ X n := Real.le_sqrt_of_sq_le (by simpa using harg)
  have hsq : (Nat.sqrt (n * Nat.clog 2 n) : ℝ) ^ 2 ≤ n * (Nat.clog 2 n : ℝ) := by
    exact_mod_cast Nat.sqrt_le' (n * Nat.clog 2 n)
  have hs : (Nat.sqrt (n * Nat.clog 2 n) : ℝ) ≤ 2 * X n := by
    have hsq' : X n ^ 2 = n * Real.logb 2 n := Real.sq_sqrt (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hclog (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [scale, Nat.cast_add, Nat.cast_one]
  linarith

/-- A real exponential bound in the paper's scale, conditional on the supplied estimate. -/
theorem cost_le_real (hn : 2 ≤ n) (hc : 3 ≤ c) (hc' : c ≤ 8)
    (ht : t ≤ H n (dimension n c) ^ A * n ^ (K * dimension n c)) :
    (t : ℝ) ≤ (2 : ℝ) ^ (((9 * A + 3 * K : ℕ) : ℝ) * 3 * X n) := by
  calc
    (t : ℝ) ≤ (2 : ℝ) ^ ((9 * A + 3 * K) * scale n) := by
      exact_mod_cast cost_le hn hc hc' ht
    _ ≤ _ := by
      rw [← Real.rpow_natCast, Nat.cast_mul, mul_assoc]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (scale_le_X hn) (by positivity))

open Filter Asymptotics

/-- The same implication for a cost function satisfying the estimate eventually. -/
theorem cost_isBigO {τ : ℕ → ℕ} (hc : 3 ≤ c) (hc' : c ≤ 8)
    (ht : ∀ᶠ n in atTop, τ n ≤ H n (dimension n c) ^ A * n ^ (K * dimension n c)) :
    (fun n : ℕ => (τ n : ℝ)) =O[atTop]
      (fun n : ℕ => (2 : ℝ) ^ (((9 * A + 3 * K : ℕ) : ℝ) * 3 * X n)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 2, ht] with n hn hn'
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact cost_le_real hn hc hc' hn'

end DLog.Cost
