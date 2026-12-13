import DLog.DuplicationSchedule

/-!
# Sizes of the duplication table and its dyadic entries

Count the sites and weighted pairs, bound the selected precision, and
track denominators and numerator magnitudes for the stored table and
the quadratic sums.
-/

namespace DLog.DuplicationTable

open DLog.Precision (eps)
open DLog.RationalInput (value)

variable {d Q p q u J t : ℕ}

theorem site_count (d : ℕ) : Fintype.card (Site d) = 2 * 2 ^ d := by
  simp only [Site, Duplication.Tags, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

/-- Index set of all weighted pairs used by the `J` halvings. -/
abbrev Edge (d J : ℕ) := Fin J × Site d × Fin (2 ^ d)

theorem edge_count (d J : ℕ) : Fintype.card (Edge d J) = J * 2 ^ (2*d+1) := by
  unfold Edge
  rw [Fintype.card_prod, Fintype.card_prod, site_count, Fintype.card_fin,
    Fintype.card_fin, pow_succ', two_mul d, pow_add, mul_assoc 2]

/-- Conservative binary length of the mass bound given binary bounds
on the rank and the clearing denominator. -/
theorem massBits_le {a b : ℕ} (hd : d ≤ 2 ^ a) (hq : Q ≤ 2 ^ b) :
    massBits d Q ≤ 4*d + a*d + (1 + 2*b)*(d+1) + 1 := by
  have hf : d.factorial ≤ 2 ^ (a * d) :=
    (Nat.factorial_le_pow d).trans ((Nat.pow_le_pow_left hd d).trans_eq (pow_mul ..).symm)
  have ht : 10 ^ d ≤ 2 ^ (4 * d) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) d
  have hs : 1 + Q ^ 2 ≤ 2 ^ (1 + 2 * b) := by
    rw [pow_add, pow_one, Nat.mul_comm 2 b, pow_mul]
    have h := Nat.pow_le_pow_left hq 2
    have h₀ : 0 < (2 ^ b) ^ 2 := by positivity
    omega
  have he : magnitude d Q ≤ 2 ^ (4*d + a*d + (1 + 2*b)*(d+1)) := by
    rw [pow_add, pow_add, pow_mul 2 (1 + 2*b)]
    exact Nat.mul_le_mul (Nat.mul_le_mul ht hf) (Nat.pow_le_pow_left hs _)
  have hn : magnitude d Q ≠ 0 := by
    have := Nat.factorial_pos d
    unfold magnitude
    positivity
  apply Nat.succ_le_succ
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt hn, pow_succ]
  have hz : 0 < 2 ^ (4*d + a*d + (1 + 2*b)*(d+1)) := by positivity
  omega

theorem bits_le (d Q u t : ℕ) :
    bits d u (depth d Q u t) t ≤
      t + (2 * max 3 (Nat.clog 2 (startSize d Q u t)) + 4) * (d + 3*u + 12) := by
  unfold bits
  gcongr
  exact (depth_spec d Q u t).2.1

/-- Rationals with a representation over a common power-of-two denominator. -/
def OnGrid (p : ℕ) (a : ℚ) : Prop := ∃ z : ℤ, a = (z : ℚ) / 2 ^ p

namespace OnGrid

variable {a b : ℚ}

theorem int (p : ℕ) (z : ℤ) : OnGrid p (z : ℚ) := by
  refine ⟨z * 2 ^ p, ?_⟩
  push_cast
  rw [mul_div_cancel_right₀ _ (by positivity)]

theorem nat (p n : ℕ) : OnGrid p (n : ℚ) := by
  simpa only [Int.cast_natCast] using int p (n : ℤ)

theorem add (ha : OnGrid p a) (hb : OnGrid p b) : OnGrid p (a + b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x + y, by rw [Int.cast_add, add_div]⟩

theorem sub (ha : OnGrid p a) (hb : OnGrid p b) : OnGrid p (a - b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x - y, by rw [Int.cast_sub, sub_div]⟩

theorem mul (ha : OnGrid p a) (hb : OnGrid q b) : OnGrid (p + q) (a * b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x * y, by rw [Int.cast_mul, pow_add, div_mul_div_comm]⟩

theorem min (ha : OnGrid p a) (hb : OnGrid p b) : OnGrid p (min a b) := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem max (ha : OnGrid p a) (hb : OnGrid p b) : OnGrid p (max a b) := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i, OnGrid p (f i)) :
    OnGrid p (∑ i ∈ s, f i) := by
  choose z hz using h
  exact ⟨∑ i ∈ s, z i, by simp only [hz, Int.cast_sum, Finset.sum_div]⟩

theorem zero (p : ℕ) : OnGrid p 0 := ⟨0, by simp⟩

theorem one (p : ℕ) : OnGrid p 1 := by simpa only [Nat.cast_one] using nat p 1

theorem weight (I : Data d) (p j : ℕ) (x : Site d) (i : Fin (2 ^ d)) :
    OnGrid p (DuplicationTable.weight I p j x i) := by
  apply (zero p).max
  apply (one p).min
  rw [rawFactor, rawFactorWith]
  split
  · exact one p
  split
  · exact zero p
  · exact ⟨_, rfl⟩

theorem bound (h : OnGrid p a) (ha : |(a : ℝ)| ≤ 2 ^ u) :
    ∃ z : ℤ, a = (z : ℚ) / 2 ^ p ∧ z.natAbs ≤ 2 ^ (p+u) := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨z, rfl, ?_⟩
  push_cast at ha
  rw [abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ p),
    div_le_iff₀ (by positivity), mul_comm, ← pow_add] at ha
  have he : |z| ≤ (2 : ℤ) ^ (p+u) := by exact_mod_cast ha
  rw [← Int.natCast_natAbs] at he
  exact_mod_cast he

end OnGrid

abbrev PairGrid (p : ℕ) (z : Pair) := OnGrid p z.1 ∧ OnGrid p z.2

private theorem pair_round_grid (p : ℕ) (z : Pair) : PairGrid p (roundPair p z) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

private theorem pair_mul_grid {a b : Pair} (ha : PairGrid p a) (hb : PairGrid p b) :
    PairGrid (p + p) (Exponentials.mul a b) :=
  ⟨(ha.1.mul hb.1).sub (ha.2.mul hb.2), (ha.1.mul hb.2).add (ha.2.mul hb.1)⟩

private theorem pair_times_grid {a : ℚ} {z : Pair} (ha : OnGrid p a) (hz : PairGrid q z) :
    PairGrid (p + q) (times a z) := ⟨ha.mul hz.1, ha.mul hz.2⟩

private theorem pair_sum_grid {ι : Type*} (s : Finset ι) (f : ι → Pair)
    (h : ∀ i, PairGrid p (f i)) : PairGrid p (∑ i ∈ s, f i) := by
  simp only [PairGrid, Prod.fst_sum, Prod.snd_sum]
  exact ⟨OnGrid.sum s _ (fun i => (h i).1), OnGrid.sum s _ (fun i => (h i).2)⟩

/-- The grid invariant is unconditional, even on ill-formed input data. -/
theorem layer_grid (I : Data d) (p u J k : ℕ) (x : Site d) :
    let e := read (layer I p u J k) x
    OnGrid p e.raw ∧ OnGrid p e.mass ∧ PairGrid p e.z := by
  cases k with
  | zero =>
    rw [layer_zero, read_pack]
    exact ⟨OnGrid.nat _ _, OnGrid.nat _ _, pair_round_grid _ _⟩
  | succ k =>
    have hs (a : ℚ) : OnGrid p (root p a) := by
      refine ⟨(Constants.sqrtIndex (max a 0) p : ℤ), ?_⟩
      rw [root, Int.cast_natCast]
    have hu : OnGrid p ((2 : ℚ) ^ u) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using OnGrid.nat p (2^u)
    rw [layer_succ, read_pack]
    exact ⟨hs _, (OnGrid.one p).max (hu.min (hs _)), pair_round_grid _ _⟩

/-- Both sums are exact over a common denominator `2^(3*p)`. -/
theorem totals_grid (I : Data d) (p u J k j : ℕ) (x : Site d) :
    let r := totals I p j (layer I p u J k) x
    OnGrid (3*p) r.1 ∧ PairGrid (3*p) r.2 := by
  have h := layer_grid I p u J k
  simp only [totals, totalsWith, Prod.fst_sum, Prod.snd_sum]
  constructor
  · rw [show 3*p = p+p+p by omega]
    apply OnGrid.sum
    intro i
    exact ((OnGrid.weight I p j x i).mul (h (left x i)).2.1).mul (h (right i)).2.1
  · rw [show 3*p = p+(p+p) by omega]
    apply pair_sum_grid
    intro i
    exact pair_times_grid (OnGrid.weight I p j x i)
      (pair_mul_grid (h (left x i)).2.2 (h (right i)).2.2)

variable {I : Data d} {E : Exact d}

/-- Both child quantities have norm at most twice the true mass cap. -/
theorem layer_norms (h : Matches I E) (b : Bounds I E (bits d u J t) u J)
    {k : ℕ} (hk : k ≤ J) (x : Site d) :
    let e := read (layer I (bits d u J t) u J k) x
    |(e.mass : ℝ)| ≤ 2 ^ (u+1) ∧ ‖value e.z‖ ≤ 2 ^ (u+1) := by
  let T := evaluation I E (bits d u J t) u J
  let a : Node d J := (⟨k, Nat.lt_succ_of_le hk⟩, x)
  have hv : T.Valid (2 ^ d) (2 ^ u) (eps (bits d u J t)) := evaluation_valid h b
  have he : T.Within a (eps (t+4)) := layer_error h b hk x
  have hs : (2 : ℝ) ^ u + eps (t+4) ≤ 2 ^ (u+1) := by
    rw [pow_succ]
    linarith [Precision.eps_le_one (t+4), one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := u)]
  constructor
  · have hh := norm_le_norm_add_norm_sub (T.mass a) (T.massApprox a)
    simp only [Real.norm_eq_abs] at hh
    exact hh.trans ((add_le_add (hv.mass_abs a) he.1).trans hs)
  · exact (norm_le_norm_add_norm_sub (T.value a) (T.valueApprox a)).trans
      ((add_le_add (hv.value_le a) he.2).trans hs)

private theorem weighted_sum_norm {K : Type*} [NormedField K]
    (w x y : Fin (2 ^ d) → K)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hx : ∀ i, ‖x i‖ ≤ 2 ^ (u+1))
    (hy : ∀ i, ‖y i‖ ≤ 2 ^ (u+1)) :
    ‖∑ i, w i * x i * y i‖ ≤ 2 ^ (d + 2*(u+1)) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (2 ^ d), (1 : ℝ) * 2 ^ (u+1) * 2 ^ (u+1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hw i) (hx i) (norm_nonneg _) zero_le_one)
        (hy i) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, one_mul, pow_add 2 d, two_mul (u+1), pow_add 2 (u+1)]

theorem totals_norms (h : Matches I E) (b : Bounds I E (bits d u J t) u J)
    {k : ℕ} (hk : k ≤ J) (j : ℕ) (x : Site d) :
    let p := bits d u J t
    let r := totals I p j (layer I p u J k) x
    |(r.1 : ℝ)| ≤ 2 ^ (d + 2*(u+1)) ∧ ‖value r.2‖ ≤ 2 ^ (d + 2*(u+1)) := by
  let p := bits d u J t
  have hl := layer_norms h b hk
  have hw (i : Fin (2 ^ d)) : |(weight I p j x i : ℝ)| ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := factor_mem p (gap I j x i)
    rw [weight, abs_of_nonneg h₀]
    exact h₁
  dsimp only
  rw [totals_mass, totals_product, ← Real.norm_eq_abs]
  constructor
  · apply weighted_sum_norm
    · simpa only [Real.norm_eq_abs] using hw
    · intro i
      rw [Real.norm_eq_abs]
      exact (hl (left x i)).1
    · intro i
      rw [Real.norm_eq_abs]
      exact (hl (right i)).1
  · apply weighted_sum_norm
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using hw
    · exact fun i => (hl (left x i)).2
    · exact fun i => (hl (right i)).2

/-- A signed numerator of magnitude at most `2^(p+b)` suffices. -/
def Fits (p b : ℕ) (a : ℚ) : Prop := ∃ z : ℤ, a = (z : ℚ) / 2 ^ p ∧ z.natAbs ≤ 2 ^ (p+b)

abbrev PairFits (p b : ℕ) (z : Pair) := Fits p b z.1 ∧ Fits p b z.2

private theorem pair_fits {z : Pair} (h : PairGrid p z) (hb : ‖value z‖ ≤ 2 ^ u) :
    PairFits p u z :=
  ⟨h.1.bound ((Complex.abs_re_le_norm _).trans hb), h.2.bound ((Complex.abs_im_le_norm _).trans hb)⟩

theorem totals_numerators (h : Matches I E) (b : Bounds I E (bits d u J t) u J)
    {k : ℕ} (hk : k ≤ J) (j : ℕ) (x : Site d) :
    let p := bits d u J t
    let r := totals I p j (layer I p u J k) x
    Fits (3*p) (d + 2*(u+1)) r.1 ∧ PairFits (3*p) (d + 2*(u+1)) r.2 := by
  obtain ⟨ha, hz⟩ := totals_grid I (bits d u J t) u J k j x
  obtain ⟨hm, hv⟩ := totals_norms h b hk j x
  exact ⟨ha.bound hm, pair_fits hz hv⟩

private theorem root_bound (p : ℕ) {r : ℚ} {v : ℕ} (hr : |(r : ℝ)| ≤ 2 ^ v) :
    |(root p r : ℝ)| ≤ 2 ^ (v+1) := by
  have hv : (1 : ℝ) ≤ 2 ^ v := one_le_pow₀ (by norm_num)
  have hs : Real.sqrt (r : ℝ) ≤ 2 ^ v := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    exact ((le_abs_self _).trans hr).trans (le_self_pow₀ hv (by decide : 2 ≠ 0))
  have he := abs_sub_le (root p r : ℝ) (Real.sqrt (r : ℝ)) 0
  rw [sub_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at he
  rw [pow_succ]
  linarith [root_error p r, Precision.eps_le_one p]

/-- Bit bounds at every stored layer, including the auxiliary unclipped root. -/
theorem layer_numerators (h : Matches I E) (b : Bounds I E (bits d u J t) u J)
    {k : ℕ} (hk : k ≤ J) (x : Site d) :
    let p := bits d u J t
    let e := read (layer I p u J k) x
    Fits p (u+1) e.mass ∧ PairFits p (u+1) e.z ∧ Fits p (d + 2*(u+1) + 1) e.raw := by
  let p := bits d u J t
  obtain ⟨hy, hm, hz⟩ := layer_grid I p u J k x
  obtain ⟨ha, hv⟩ := layer_norms h b hk x
  refine ⟨hm.bound ha, pair_fits hz hv, hy.bound (u := d + 2*(u+1) + 1) ?_⟩
  cases k with
  | zero =>
    rw [layer_zero, read_pack] at ha ⊢
    exact ha.trans (pow_le_pow_right₀ (by norm_num) (show u+1 ≤ d + 2*(u+1) + 1 by omega))
  | succ k =>
    rw [layer_succ, read_pack]
    exact root_bound p (totals_norms h b (Nat.le_of_succ_le hk) (J - (k+1)) x).1

end DLog.DuplicationTable
