import DLog.Budget

/-!
# A dimension-sensitive bound on the enumeration tree

The two balancing inequalities give a uniform bound on the precision
per dimension. Squaring the balancing width then keeps just one power
of the scale per digit, including the charge for internal tree nodes.
-/

namespace DLog.SharpNodes

open Real

variable {n d r : ℕ}

theorem bitSize_le (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    (hr : r ≤ Budget.scanLimit n d) : Budget.bitSize n r ≤ 32 * n :=
  (Budget.bitSize_le hn hd hdn hr).trans (Nat.mul_le_mul_right _ (by decide))

/-- The scale also absorbs the logarithm of the maximum grid precision. -/
theorem log_base_le (hn : 2 ≤ n) (hbn : Budget.bitSize n r ≤ 32 * n) :
    Nat.clog 2 (Budget.base n r) ≤ 13 * Cost.scale n := by
  have hu : Budget.base n r ≤ 2 ^ (13 + Nat.clog 2 n) := by
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_left (2 ^ 13) (Nat.le_pow_clog (by decide) n))
    unfold Budget.base
    norm_num
    omega
  have hs := Cost.clog_add_one_le_scale hn
  exact (Nat.clog_le_of_le_pow hu).trans (by omega)

/-- Bound the full integer precision before dividing by the dimension. -/
theorem precision_le (hn : 2 ≤ n) (hd : 0 < d)
    (hlo : n ≤ d ^ 2 * Nat.clog 2 n) (hhi : d ^ 2 * Nat.clog 2 n ≤ 8 * n)
    (hbn : Budget.bitSize n r ≤ 32 * n) :
    Budget.precision n d r ≤ 64 * (2 * d) * Cost.scale n := by
  obtain ⟨hc, hs⟩ := Cost.balance hd hlo hhi
  have hnd : n ≤ d * (3 * Cost.scale n) := (ceilDiv_le_iff_le_mul hd).mp (hc.trans hs)
  change Budget.bitSize n r + 2 * d * Nat.clog 2 (Budget.base n r) ≤ _
  refine (Nat.add_le_add (hbn.trans (Nat.mul_le_mul_left 32 hnd))
    (Nat.mul_le_mul_left (2 * d) (log_base_le hn hbn))).trans ?_
  nlinarith

theorem dim_le (hn : 2 ≤ n) (hd : 0 < d)
    (hlo : n ≤ d ^ 2 * Nat.clog 2 n) (hhi : d ^ 2 * Nat.clog 2 n ≤ 8 * n) :
    2 * d ≤ 6 * Cost.scale n := by
  have h := (Nat.le_mul_of_pos_right d (Cost.clog_bounds hn).1).trans
    (Cost.balance hd hlo hhi).2
  omega

/-- The two terms defining the balancing width are controlled separately. -/
theorem width_sq_le {D L S : ℕ} {R : ℝ} (hD : 0 < D) (hdim : D ≤ 6 * S)
    (hL : L ≤ 64 * D * S) (hR : R ^ 2 = 64 * (L : ℝ)) :
    (2 * max (√D) (R / √D)) ^ 2 ≤ (2 : ℝ) ^ 14 * S := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hdim' : (D : ℝ) ≤ 6 * S := by exact_mod_cast hdim
  have hL' : (L : ℝ) ≤ 64 * D * S := by exact_mod_cast hL
  rw [mul_pow]
  rcases le_total (R / √D) (√D) with h | h
  · rw [max_eq_left h, sq_sqrt hd.le]
    linarith [Nat.cast_nonneg (α := ℝ) S]
  · rw [max_eq_right h, div_pow, sq_sqrt hd.le, hR, ← mul_div_assoc, div_le_iff₀ hd]
    linarith

/-- Rounding the real tree bound up costs nothing because the new upper
bound is itself integral. -/
theorem nodes_le_thirty (hn : 2 ≤ n) (hd : 0 < d)
    (hlo : n ≤ d ^ 2 * Nat.clog 2 n) (hhi : d ^ 2 * Nat.clog 2 n ≤ 8 * n)
    (hbn : Budget.bitSize n r ≤ 32 * n) :
    Budget.nodes n d r ≤ (2 ^ 30 * Cost.scale n) ^ d := by
  let D := 2 * d
  let θ := max (√D) (Budget.radius n d r / √D)
  have hθ : 0 ≤ θ := le_max_of_le_left (sqrt_nonneg _)
  have hwidth : (2 * θ) ^ 2 ≤ (2 : ℝ) ^ 14 * Cost.scale n :=
    width_sq_le (by unfold D; positivity) (dim_le hn hd hlo hhi)
      (precision_le hn hd hlo hhi hbn) (Budget.radius_sq n d r)
  have he : exp (π * D) ≤ ((2 : ℝ) ^ 7) ^ D := by
    rw [mul_comm, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (Precision.exp_pi_le.trans (by norm_num)) _
  have hdepth : (D : ℝ) + 1 ≤ 2 ^ D := by
    exact_mod_cast (show D + 1 ≤ 2 ^ D from Nat.lt_two_pow_self)
  change ⌈((D : ℝ) + 1) * exp (π * D) * (2 * θ) ^ D⌉₊ ≤ _
  rw [Nat.ceil_le]
  conv_rhs => rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hp : (2 * θ) ^ D ≤ ((2 : ℝ) ^ 14 * Cost.scale n) ^ d := by
    rw [show D = 2 * d from rfl, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hwidth d
  refine (mul_le_mul (mul_le_mul hdepth he (exp_pos _).le (by positivity))
    hp (by positivity) (by positivity)).trans_eq ?_
  unfold D
  rw [pow_mul (2 : ℝ) 2 d, pow_mul ((2 : ℝ) ^ 7) 2 d, ← mul_pow, ← mul_pow]
  congr 1
  ring

theorem nodes_le_of_bitSize (hn : 2 ≤ n) (hd : 0 < d)
    (hlo : n ≤ d ^ 2 * Nat.clog 2 n) (hhi : d ^ 2 * Nat.clog 2 n ≤ 8 * n)
    (hbn : Budget.bitSize n r ≤ 32 * n) :
    Budget.nodes n d r ≤ (2 ^ 80 * Cost.scale n) ^ d :=
  (nodes_le_thirty hn hd hlo hhi hbn).trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))) _)

theorem nodes_le (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    (hlo : n ≤ d ^ 2 * Nat.clog 2 n) (hhi : d ^ 2 * Nat.clog 2 n ≤ 8 * n)
    (hr : r ≤ Budget.scanLimit n d) :
    Budget.nodes n d r ≤ (2 ^ 80 * Cost.scale n) ^ d :=
  nodes_le_of_bitSize hn hd hlo hhi (bitSize_le hn hd hdn hr)

/-- Specialization to the integer dimension chosen by the cost model. -/
theorem balanced_nodes_le {c : ℕ} (hn : 2 ≤ n) (hc : 3 ≤ c) (hc' : c ≤ 8)
    (hr : r ≤ Budget.scanLimit n (Cost.dimension n c)) :
    Budget.nodes n (Cost.dimension n c) r ≤ (2 ^ 30 * Cost.scale n) ^ Cost.dimension n c := by
  obtain ⟨hd, hdn⟩ := Cost.dimension_bounds hn c
  obtain ⟨hlo, hhi⟩ := Cost.dimension_square_bounds hn hc hc'
  exact nodes_le_thirty hn hd hlo hhi (bitSize_le hn hd hdn hr)

/-- Transfer the numerical estimate to an actual reduction and enumeration
trace, including internal visits. -/
theorem run_visits_le {A : Type*} {G : Enumeration.Reduction A} {x : A}
    {k : ℕ} {u v : List ℝ} {choices : List ℤ → Finset ℤ}
    (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    (hlo : n ≤ d ^ 2 * Nat.clog 2 n) (hhi : d ^ 2 * Nat.clog 2 n ≤ 8 * n)
    (hr : r ≤ Budget.scanLimit n d) (run : Enumeration.Run G x k u v)
    (hrank : (G.input x).length = 2 * d)
    (hw : Enumeration.InBall choices (v ++ Enumeration.dual u).reverse []
      (-(Budget.radius n d r) ^ 2)) :
    Enumeration.visits choices (v ++ Enumeration.dual u).reverse [] ≤
      (2 ^ 30 * Cost.scale n) ^ d :=
  (Budget.run_bounds run hd hrank hw).2.trans
    (nodes_le_thirty hn hd hlo hhi (bitSize_le hn hd hdn hr))

end DLog.SharpNodes
