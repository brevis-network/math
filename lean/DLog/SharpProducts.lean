import DLog.Expansion
import DLog.Cost

/-!
# Counting Gaussian products at the balanced digit length

For a fixed retained vector, the number of choices on one axis is bounded
by a constant times the precision on that axis times the balancing scale.
AM–GM uses the joint precision budget before summing over retained vectors.
-/

namespace DLog.SharpProducts

open Finset

variable {n d b D J : ℕ}

/-- AM–GM in the integer form needed for counting Cartesian products. -/
theorem prod_le_of_sum_le {M : ℕ} (hD : 0 < D) (v : Fin D → ℕ)
    (h : ∑ i, v i ≤ D * M) : ∏ i, v i ≤ M ^ D := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have ham := Real.geom_mean_le_arith_mean (univ : Finset (Fin D)) (fun _ => 1)
    (fun i => (v i : ℝ)) (fun _ _ => zero_le_one) (by simpa using hd)
    (fun _ _ => Nat.cast_nonneg _)
  simp only [Real.rpow_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] at ham
  have hu : (∑ i, (v i : ℝ)) / D ≤ M := by
    rw [div_le_iff₀ hd, mul_comm]
    exact_mod_cast h
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) _)
    (ham.trans hu) D
  rw [Real.rpow_inv_natCast_pow (prod_nonneg fun _ _ => Nat.cast_nonneg _) hD.ne'] at hp
  exact_mod_cast hp

/-- The lower digit constraint alone bounds the digit bit length by the
integer balancing scale. -/
theorem n_le_mul_scale (hlo : n ≤ d ^ 2 * Nat.clog 2 n) : n ≤ d * Cost.scale n := by
  have hs : n * Nat.clog 2 n ≤ Cost.scale n ^ 2 := by
    rw [Cost.scale, Nat.add_comm 1]
    exact (Nat.lt_succ_sqrt' _).le
  apply Nat.mul_self_le_mul_self_iff.mp
  calc
    _ ≤ d ^ 2 * Nat.clog 2 n * n := Nat.mul_le_mul_right _ hlo
    _ = d ^ 2 * (n * Nat.clog 2 n) := by ring
    _ ≤ d ^ 2 * Cost.scale n ^ 2 := Nat.mul_le_mul_left _ hs
    _ = _ := by ring

theorem digit_bits_le_scale (hd : 0 < d) (hlo : n ≤ d ^ 2 * Nat.clog 2 n) :
    n ⌈/⌉ d ≤ Cost.scale n :=
  (ceilDiv_le_iff_le_mul hd).mpr (n_le_mul_scale hlo)

/-- There are at most `8 ⌈log₂ n⌉` ladder positions, including zero. -/
theorem ladder_log (hn : 2 ≤ n) (hbn : b ≤ 32 * n) :
    Nat.clog 2 (b + 1) ≤ Nat.clog 2 n + 6 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, show (2 : ℕ) ^ 6 = 64 by decide]
  have h := Nat.le_pow_clog (by decide : 1 < 2) n
  omega

theorem retained_card (hn : 2 ≤ n) (hbn : b ≤ 32 * n) (D : ℕ) :
    (Box.retained D b (Nat.clog 2 (b + 1))).card ≤ (8 * Nat.clog 2 n) ^ D := by
  refine (card_le_univ _).trans ?_
  unfold Sparse.Index
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  apply Nat.pow_le_pow_left
  have h := ladder_log hn hbn
  have he := (Cost.clog_bounds hn).1
  omega

/-- All precisions in a retained vector have logarithm at most `ℓ + 11`. -/
theorem precision_log {m : ℕ} (hm : m ≤ 64 * b) (hbn : b ≤ 32 * n) :
    Nat.clog 2 m ≤ 11 + Nat.clog 2 n := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, show (2 : ℕ) ^ 11 = 2048 by decide]
  have h := Nat.le_pow_clog (by decide : 1 < 2) n
  omega

/-- Uniform scale count. Doubling the inequality retains the half-unit in
the bound at the smallest input sizes. -/
theorem levels_le {m L : ℕ} (hn : 2 ≤ n) (hbn : b ≤ 32 * n) (hm : 64 ≤ m)
    (hmb : m ≤ 64 * b) (hL : L ≤ 2 ^ Cost.scale n) :
    2 * Boundary.levels m L ≤ 15 * Cost.scale n := by
  have hl : Boundary.levels m L ≤ Cost.scale n + 1 + Nat.clog 2 m :=
    Boundary.levels_le (Boundary.two_rho_le hm) hL
  have h₁ := precision_log hmb hbn
  have h₂ := Cost.clog_add_one_le_scale hn
  have h₃ := (Cost.clog_bounds hn).1
  omega

/-- Coarse points and all endpoint bands for one approximation. -/
theorem points_card {m L : ℕ} (hn : 2 ≤ n) (hbn : b ≤ 32 * n) (hm : 64 ≤ m)
    (hmb : m ≤ 64 * b) (hL : L ≤ 2 ^ Cost.scale n) :
    (Box.points m L).card ≤ 512 * Cost.scale n * m := by
  rw [Box.points, card_sigma]
  refine (Boundary.indices_card m L).trans ?_
  have hs : 0 < Cost.scale n := by unfold Cost.scale; omega
  have hr : Boundary.rho m ≤ Cost.scale n * m :=
    (show Boundary.rho m ≤ m by have := Boundary.two_rho_le hm; omega).trans
      (Nat.le_mul_of_pos_left _ hs)
  have hk := Nat.mul_le_mul_right (Boundary.levels m L)
    (Boundary.rho_sq_lt (show 0 < m by omega)).le
  have hj := Nat.mul_le_mul_left (32 * m) (levels_le hn hbn hm hmb hL)
  linarith only [hr, hk, hj, Nat.zero_le (Cost.scale n * m)]

/-- Both sides of a difference fit the budget of its current precision. -/
theorem axis_card {j L : ℕ} (hn : 2 ≤ n) (hb : 4 ≤ b) (hbn : b ≤ 32 * n)
    (hm : Box.precision b j ≤ 64 * b) (hL : L ≤ 2 ^ Cost.scale n) :
    (Box.axis b L j).card ≤ 1024 * Cost.scale n * Box.precision b j := by
  have h₁ := points_card hn hbn (Box.precision_lower hb j) hm hL
  have hprev := Box.precision_mono b (Nat.sub_le j 1)
  have h₂ := (points_card hn hbn (Box.precision_lower hb (j - 1))
    (hprev.trans hm) hL).trans (Nat.mul_le_mul_left _ hprev)
  rw [Box.axis, card_disjSum]
  split
  · rw [card_empty]
    linarith only [h₁, Nat.zero_le (Cost.scale n * Box.precision b j)]
  · linarith only [h₁, h₂]

/-- The zero-cost ladder positions still require the base precision. -/
theorem precision_sum (k : Sparse.Index D J) (hk : k ∈ Box.retained D b J) :
    ∑ i, Box.precision b (k i) ≤ 64 * b + D * Box.basePrecision b := by
  have h (i : Fin D) : Box.precision b (k i) ≤
      Sparse.cost (Box.basePrecision b) (k i) + Box.basePrecision b := by
    rw [Box.precision, Sparse.cost]
    split
    · next he => rw [he, pow_zero, one_mul, zero_add]
    · exact Nat.le_add_right _ _
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.add_le_add_right (mem_filter.mp hk).2 _

/-- Amortized precision at dimension `2d`. The term involving `b` is paid
once across all coordinates. -/
theorem average_budget (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    (hlo : n ≤ d ^ 2 * Nat.clog 2 n) (hhi : d ^ 2 * Nat.clog 2 n ≤ 8 * n)
    (hbn : b ≤ 32 * n) :
    64 * b + (d + d) * Box.basePrecision b ≤ (d + d) * (2048 * Cost.scale n) := by
  have hlog := Nat.mul_le_mul_left d (ladder_log hn hbn)
  have hdim := (Cost.balance hd hlo hhi).2
  have hscale := n_le_mul_scale hlo
  have hs : Cost.scale n ≤ d * Cost.scale n := Nat.le_mul_of_pos_left _ hd
  rw [Box.basePrecision]
  linarith only [hlog, hdim, hscale, hs, hdn, hbn, Nat.zero_le (d * Cost.scale n)]

/-- Cartesian choices at a single retained precision vector. -/
theorem fixed_card (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    (hlo : n ≤ d ^ 2 * Nat.clog 2 n) (hhi : d ^ 2 * Nat.clog 2 n ≤ 8 * n)
    (hb : 4 ≤ b) (hbn : b ≤ 32 * n) (L : Fin (d + d) → ℕ)
    (hL : ∀ i, L i ≤ 2 ^ (n ⌈/⌉ d)) (k : Sparse.Index (d + d) J)
    (hk : k ∈ Box.retained (d + d) b J) :
    (Fintype.piFinset fun i => Box.axis b (L i) (k i)).card ≤
      (2 ^ 21 * Cost.scale n ^ 2) ^ (d + d) := by
  have hprod := prod_le_of_sum_le (by omega : 0 < d + d)
    (fun i => Box.precision b (k i))
    ((precision_sum k hk).trans (average_budget hn hd hdn hlo hhi hbn))
  have hl (i : Fin (d + d)) : L i ≤ 2 ^ Cost.scale n :=
    (hL i).trans (Nat.pow_le_pow_right (by decide) (digit_bits_le_scale hd hlo))
  rw [Fintype.card_piFinset]
  refine (prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
    axis_card hn hb hbn (Box.precision_upper k hk i) (hl i)).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ hprod).trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

/-- The concrete finite window has at most
`(2^24 · S² · ⌈log₂ n⌉)^(2d)` Gaussian products at the specified cutoff. -/
theorem bound_sharp (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    (hlo : n ≤ d ^ 2 * Nat.clog 2 n) (hhi : d ^ 2 * Nat.clog 2 n ≤ 8 * n)
    (hb : 4 ≤ b) (hbn : b ≤ 32 * n) (L : Fin (d + d) → ℕ)
    (hL : ∀ i, L i ≤ 2 ^ (n ⌈/⌉ d)) :
    (Box.products b (Nat.clog 2 (b + 1)) L).card ≤
      (2 ^ 24 * Cost.scale n ^ 2 * Nat.clog 2 n) ^ (d + d) := by
  rw [Box.products, card_sigma]
  refine (sum_le_card_nsmul _ _ _ (fixed_card hn hd hdn hlo hhi hb hbn L hL)).trans ?_
  rw [smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (retained_card hn hbn (d + d))).trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

/-- The stated bound with the common exponent allowance used in the cost model. -/
theorem bound (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    (hlo : n ≤ d ^ 2 * Nat.clog 2 n) (hhi : d ^ 2 * Nat.clog 2 n ≤ 8 * n)
    (hb : 4 ≤ b) (hbn : b ≤ 32 * n) (L : Fin (d + d) → ℕ)
    (hL : ∀ i, L i ≤ 2 ^ (n ⌈/⌉ d)) :
    (Box.products b (Nat.clog 2 (b + 1)) L).card ≤
      (2 ^ 80 * Cost.scale n ^ 2 * Nat.clog 2 n) ^ (d + d) := by
  refine (bound_sharp hn hd hdn hlo hhi hb hbn L hL).trans ?_
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (by decide)))) _

end DLog.SharpProducts
