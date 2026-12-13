import DLog.Gaussian
import DLog.Boundary

/-!
# Finest-grid error for intervals with half-integer endpoints

The integer `z` is the first lattice point of the interval. Its real left endpoint
is `z - 1/2`. The same two-tail estimate is used once on the grid of centers and
once on the lattice of evaluation points.
-/

namespace DLog.Boundary

open Finset Real DLog.Gaussian

noncomputable section

/-- Integer points of the interval of length `L` starting at `z - 1/2`. -/
def interval (z : ℤ) (L : ℕ) : Finset ℤ := Ico z (z + L)

def leftEnd (z : ℤ) : ℝ := z - 1 / 2

def target (z : ℤ) (L : ℕ) (x : ℤ) : ℝ := if x ∈ interval z L then 1 else 0

theorem card_interval (z : ℤ) (L : ℕ) : (interval z L).card = L := by
  rw [interval, Int.card_Ico]
  omega

theorem interval_margin {z x : ℤ} {L : ℕ} (hx : x ∈ interval z L) :
    1 / 2 ≤ (x : ℝ) - leftEnd z ∧ 1 / 2 ≤ leftEnd z + L - x := by
  rw [interval, mem_Ico, Int.lt_iff_add_one_le] at hx
  have hl := Int.cast_le (R := ℝ) |>.mpr hx.1
  have hr := Int.cast_le (R := ℝ) |>.mpr hx.2
  push_cast at hr
  unfold leftEnd
  constructor <;> linarith

/-- A summable integer sequence splits into a finite block and its two tails. -/
theorem split_integer {f : ℤ → ℝ} (hf : Summable f) (z : ℤ) (N : ℕ) :
    (∑' u : ℤ, f u) = (∑ j ∈ range N, f (z + j)) +
      (∑' n : ℕ, f (z + N + n)) + ∑' n : ℕ, f (z - 1 - n) := by
  let g := fun i : ℤ => f (z + i)
  have hg : Summable g := (Equiv.addLeft z).summable_iff.mpr hf
  have hp := (summable_int_iff_summable_nat_and_neg.mp hg).1
  have hn : Summable (fun n : ℕ => g (-(n + 1))) :=
    hg.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) (by intro i j h; dsimp at h; omega)
  have he : (∑' u, f u) = ∑' i, g i := ((Equiv.addLeft z).tsum_eq f).symm
  rw [he, tsum_of_nat_of_neg_add_one hp hn, ← hp.sum_add_tsum_nat_add N]
  unfold g
  congr 1
  · congr 1
    apply tsum_congr
    intro n
    congr 1
    omega
  · apply tsum_congr
    intro n
    congr 1
    omega

/-- A geometric upper bound on each omitted tail gives a combined bound of
`3 * B`, with room to spare. -/
theorem two_tails {f : ℤ → ℝ} (hf : Summable f) (hpos : ∀ u, 0 ≤ f u)
    (z : ℤ) (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hl : ∀ n : ℕ, f (z - 1 - n) ≤ B * (1 / 4) ^ n)
    (hr : ∀ n : ℕ, f (z + N + n) ≤ B * (1 / 4) ^ n) :
    |(∑' u, f u) - ∑ j ∈ range N, f (z + j)| ≤ 3 * B := by
  have hq := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num)).mul_left B
  have hls := hq.of_nonneg_of_le (fun n : ℕ => hpos (z - 1 - n)) hl
  have hrs := hq.of_nonneg_of_le (fun n : ℕ => hpos (z + N + n)) hr
  rw [split_integer hf z N, add_assoc, add_sub_cancel_left,
    abs_of_nonneg (add_nonneg (tsum_nonneg fun _ => hpos _) (tsum_nonneg fun _ => hpos _))]
  refine (add_le_add (hrs.tsum_le_tsum hr hq) (hls.tsum_le_tsum hl hq)).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  linarith

/-- A Gaussian sample whose distance from the center exceeds `w * A` by
`n` has at least two additional bits of decay per step when `w ≤ A`. -/
theorem gaussian_tail_le {A w x y : ℝ} (hw : 0 < w) (hwA : w ≤ A) (n : ℕ)
    (hd : w * A + n ≤ |x - y|) :
    G w y x ≤ exp (-π * A ^ 2) * (1 / 4) ^ n := by
  have hA : 0 < A := hw.trans_le hwA
  have hsq := pow_le_pow_left₀ (by positivity) hd 2
  rw [sq_abs] at hsq
  have he : w ^ 2 * (A ^ 2 + n) ≤ (x - y) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hwA (show 0 ≤ w * n by positivity)
    nlinarith only [hsq, h, sq_nonneg (n : ℝ), show 0 ≤ w ^ 2 * n by positivity]
  have hq : exp (-π) ≤ 1 / 4 := by
    have h := exp_neg_le_two_pow_inv (k := 2) (a := π) (by norm_num; linarith [pi_gt_three])
    norm_num at h ⊢
    exact h
  calc
    _ ≤ exp (-π * A ^ 2) * exp (-π) ^ n := by
      rw [G, ← exp_nat_mul, ← exp_add, exp_le_exp, div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left he pi_pos.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hq n) (exp_pos _).le

/-- The error on an interior point after changing to grid coordinates. -/
theorem interior_grid {A t : ℝ} (hA : 1 ≤ A) {N : ℕ} (hl : A * A ≤ t)
    (hr : t ≤ N - A * A) :
    |(1 / A) * fine N (fun j => G A t j) - 1| ≤ 7 * exp (-π * A ^ 2) := by
  have ha : 0 < A := by linarith
  have ht := two_tails (G_summable ha t) (fun _ => (G_pos _ _ _).le) 0 N
    (exp_pos (-π * A ^ 2)).le (fun n => gaussian_tail_le ha le_rfl n (by
      refine le_trans ?_ (neg_le_abs _)
      push_cast
      linarith)) (fun n => gaussian_tail_le ha le_rfl n (by
      refine le_trans ?_ (le_abs_self _)
      push_cast
      linarith))
  simp only [zero_add] at ht
  refine (abs_sub_le _ (period A t) _).trans ?_
  refine (add_le_add ?_ (period_error hA t)).trans (show
    3 * exp (-π * A ^ 2) + 4 * exp (-π * A ^ 2) ≤ 7 * exp (-π * A ^ 2) by linarith)
  rw [period, fine, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / A),
    abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [div_le_iff₀ ha, one_mul]; exact hA)).trans ht

/-- Sample at integer evaluation point `x` and fine-grid index `k`. -/
def sample (z : ℤ) (A s : ℝ) (x k : ℤ) : ℝ :=
  G s (leftEnd z + k * (s / A)) x

theorem sample_scaled {A s : ℝ} (hA : 0 < A) (hs : 0 < s) (z x k : ℤ) :
    sample z A s x k = G A (((x : ℝ) - leftEnd z) / (s / A)) k := by
  rw [sample, G, G]
  congr 1
  field_simp
  ring

theorem interior_error {A s : ℝ} (hA : 1 ≤ A) (hs : 0 < s) (hsA : s * A ≤ 1 / 2)
    {N L : ℕ} (hgrid : (N : ℝ) * s = A * L) {z x : ℤ} (hx : x ∈ interval z L) :
    |(1 / A) * fine N (sample z A s x) - 1| ≤ 7 * exp (-π * A ^ 2) := by
  have ha : 0 < A := by linarith
  have hh : 0 < s / A := by positivity
  have h₁ : A * A * (s / A) = s * A := by field_simp
  have h₂ : (N : ℝ) * (s / A) = L := by
    rw [← mul_div_assoc, hgrid]
    field_simp
  have hx' := interval_margin hx
  rw [show sample z A s x = fun k : ℤ => G A (((x : ℝ) - leftEnd z) / (s / A)) k from
    funext (sample_scaled ha hs z x)]
  apply interior_grid hA
  · rw [le_div_iff₀ hh, h₁]
    exact hsA.trans hx'.1
  · rw [div_le_iff₀ hh, sub_mul, h₁, h₂]
    linarith [hx'.2]

/-- For a center in the real interval, the entire mass outside the integer
interval is controlled by two geometric tails. -/
theorem exterior_center {A s y : ℝ} (hA : 1 ≤ A) (hs : 0 < s) (hsA : s * A ≤ 1 / 2)
    {z : ℤ} {L : ℕ} (hl : leftEnd z ≤ y) (hr : y ≤ leftEnd z + L) :
    L1Bound (fun x => if x ∈ interval z L then 0 else G s y x) (3 * exp (-π * A ^ 2)) := by
  let f := fun x : ℤ => if x ∈ interval z L then 0 else G s y x
  have hw : s ≤ A := by nlinarith
  have hpos (x : ℤ) : 0 ≤ f x := by
    unfold f
    split
    · exact le_rfl
    · exact (G_pos _ _ _).le
  have hle (x : ℤ) : f x ≤ G s y x := by
    unfold f
    split
    · exact (G_pos _ _ _).le
    · exact le_rfl
  have hsum := (G_summable hs y).of_nonneg_of_le hpos hle
  have hl' (n : ℕ) : f (z - 1 - n) ≤ exp (-π * A ^ 2) * (1 / 4) ^ n := by
    refine (hle _).trans (gaussian_tail_le hs hw n (le_trans ?_ (neg_le_abs _)))
    unfold leftEnd at hl
    push_cast
    linarith
  have hr' (n : ℕ) : f (z + L + n) ≤ exp (-π * A ^ 2) * (1 / 4) ^ n := by
    refine (hle _).trans (gaussian_tail_le hs hw n (le_trans ?_ (le_abs_self _)))
    unfold leftEnd at hr
    push_cast
    linarith
  have hz : ∑ j ∈ range L, f (z + j) = 0 := by
    apply sum_eq_zero
    intro j hj
    unfold f
    rw [if_pos]
    rw [interval, mem_Ico]
    rw [mem_range] at hj
    omega
  have ht := two_tails hsum hpos z L (exp_pos _).le hl' hr'
  rw [hz, sub_zero, abs_of_nonneg (tsum_nonneg hpos)] at ht
  exact L1Bound.of_majorant hsum (fun x => (abs_of_nonneg (hpos x)).le) ht

/-- Interior contribution to (3). -/
theorem interior_l1 {A s : ℝ} (hA : 1 ≤ A) (hs : 0 < s) (hsA : s * A ≤ 1 / 2)
    {N L : ℕ} (hgrid : (N : ℝ) * s = A * L) (z : ℤ) :
    L1Bound (fun x => if x ∈ interval z L then (1 / A) * fine N (sample z A s x) - 1 else 0)
      (7 * L * exp (-π * A ^ 2)) := by
  let f (x : ℤ) := if x ∈ interval z L then (1 / A) * fine N (sample z A s x) - 1 else 0
  have hf : ∀ x ∉ interval z L, |f x| = 0 := fun x hx => by simp [f, hx]
  refine ⟨summable_of_ne_finset_zero hf, ?_⟩
  rw [tsum_eq_sum hf]
  have h (x : ℤ) (hx : x ∈ interval z L) : |f x| ≤ 7 * exp (-π * A ^ 2) := by
    simpa only [f, if_pos hx] using interior_error hA hs hsA hgrid hx
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [card_interval, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Exterior contribution to (3), obtained by summing over centers first. -/
theorem exterior_l1 {A s : ℝ} (hA : 1 ≤ A) (hs : 0 < s) (hsA : s * A ≤ 1 / 2)
    {N L : ℕ} (hgrid : (N : ℝ) * s = A * L) (z : ℤ) :
    L1Bound (fun x => if x ∈ interval z L then 0 else (1 / A) * fine N (sample z A s x))
      (1 / A * (N * (3 * exp (-π * A ^ 2)))) := by
  have ha : 0 < A := by linarith
  let f (j : ℕ) (x : ℤ) := if x ∈ interval z L then 0 else sample z A s x j
  have h (j : ℕ) (hj : j ∈ range N) : L1Bound (f j) (3 * exp (-π * A ^ 2)) := by
    apply exterior_center hA hs hsA
    · exact le_add_of_nonneg_right (by positivity)
    · apply add_le_add_right
      rw [Int.cast_natCast]
      have hle : (j : ℝ) ≤ N := by exact_mod_cast (mem_range.mp hj).le
      refine (mul_le_mul_of_nonneg_right hle (show 0 ≤ s / A by positivity)).trans_eq ?_
      rw [← mul_div_assoc, hgrid]
      field_simp
  have he := (L1Bound.sum_const h).mul (show 0 ≤ 1 / A by positivity)
  rw [card_range] at he
  convert he using 1
  funext x
  by_cases hx : x ∈ interval z L <;> simp [f, hx, fine]

/-- The two parts of the finest-layer error before substituting the target
precision. -/
theorem finest_error_raw {A s : ℝ} (hA : 1 ≤ A) (hs : 0 < s) (hsA : s * A ≤ 1 / 2)
    (hsmall : 1 / (4 * A) ≤ s) {N L : ℕ} (hgrid : (N : ℝ) * s = A * L) (z : ℤ) :
    L1Bound (fun x => (1 / A) * fine N (sample z A s x) - target z L x)
      ((7 * L + 12 * A * L) * exp (-π * A ^ 2)) := by
  have ha : 0 < A := by linarith
  have he := (interior_l1 hA hs hsA hgrid z).add (exterior_l1 hA hs hsA hgrid z)
  have hcount : (N : ℝ) / A ≤ 4 * A * L := by
    rw [div_le_iff₀ ha]
    have h₀ := (div_le_iff₀ (by positivity : 0 < 4 * A)).mp hsmall
    have h₁ := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) N)
    have h₂ := congrArg (fun t : ℝ => t * (4 * A)) hgrid
    linarith only [h₁, h₂]
  have hcost : 7 * (L : ℝ) * exp (-π * A ^ 2) + 1 / A * (N * (3 * exp (-π * A ^ 2))) ≤
      (7 * L + 12 * A * L) * exp (-π * A ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hcount (exp_pos (-π * A ^ 2)).le
    rw [div_eq_mul_inv] at h
    rw [div_eq_mul_inv]
    linarith only [h]
  convert he.mono hcost using 1
  funext x
  by_cases hx : x ∈ interval z L <;> simp [target, hx]

/-- Formula (3) as an absolute summability assertion and a full-lattice bound. -/
theorem finest_error {m : ℕ} {A s : ℝ} (hA : 1 ≤ A) (hAm : 4 * (m : ℝ) ≤ A ^ 2)
    (hs : 0 < s) (hsA : s * A ≤ 1 / 2) (hsmall : 1 / (4 * A) ≤ s)
    {N L : ℕ} (hgrid : (N : ℝ) * s = A * L) (z : ℤ) :
    L1Bound (fun x => (1 / A) * fine N (sample z A s x) - target z L x)
      (20 * A * L * eta m) := by
  have ha : 0 < A := by linarith
  refine (finest_error_raw hA hs hsA hsmall hgrid z).mono ?_
  have h₀ : exp (-π * A ^ 2) ≤ eta m := by
    rw [neg_mul]
    apply exp_neg_le_two_pow_inv
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg A)]
  refine mul_le_mul ?_ h₀ (exp_pos _).le (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) L)]

/-! ## Choice of grid parameters -/

/-- The smallest power of two whose square is at least `4 * m`. -/
def rho (m : ℕ) : ℕ := 2 ^ Nat.clog 4 (4 * m)

/-- The index of the last level. -/
def levels (m L : ℕ) : ℕ := Nat.clog 2 (2 * rho m * L)

/-- Width of the Gaussians at level `i`. -/
def scale (L i : ℕ) : ℝ := L / (2 : ℝ) ^ i

theorem rho_pos (m : ℕ) : 0 < rho m := by unfold rho; positivity

theorem two_pow_sq (i : ℕ) : ((2 : ℕ) ^ i) ^ 2 = 4 ^ i := by
  rw [← pow_mul, mul_comm i, pow_mul]
  rfl

theorem rho_sq_ge (m : ℕ) : 4 * m ≤ rho m ^ 2 := by
  rw [rho, two_pow_sq]
  exact Nat.le_pow_clog (by decide) _

theorem rho_minimal {m i : ℕ} (h : 4 * m ≤ ((2 : ℕ) ^ i) ^ 2) : rho m ≤ 2 ^ i := by
  rw [two_pow_sq] at h
  exact Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow h)

theorem pow_clog_lt {q k : ℕ} (hq : 1 < q) (hk : 1 < k) :
    q ^ Nat.clog q k < q * k := by
  have h := Nat.pow_pred_clog_lt_self hq hk
  have he := Nat.succ_pred_eq_of_pos (Nat.clog_pos hq hk)
  calc
    _ = q ^ (Nat.clog q k).pred.succ := by rw [he]
    _ = q * q ^ (Nat.clog q k).pred := by rw [pow_succ, mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left h (by omega)

theorem rho_sq_lt {m : ℕ} (hm : 0 < m) : rho m ^ 2 < 16 * m := by
  rw [rho, two_pow_sq, show 16 * m = 4 * (4 * m) by omega]
  exact pow_clog_lt (by decide) (by omega)

theorem two_rho_le {m : ℕ} (hm : 64 ≤ m) : 2 * rho m ≤ m := by
  apply Nat.mul_self_le_mul_self_iff.mp
  nlinarith [rho_sq_lt (show 0 < m by omega)]

theorem precision_ge {bits m : ℕ} (hbits : 4 ≤ bits)
    (hm : 64 * Nat.clog 2 (bits + 1) ≤ m) : 64 ≤ m := by
  have h := Nat.clog_pos (by decide : 1 < 2) (show 1 < bits + 1 by omega)
  omega

theorem levels_bound {bits m L : ℕ} (hm : 64 ≤ m) (hLmax : L ≤ 2 ^ bits) :
    levels m L ≤ (bits + 1) * (m + 1) :=
  levels_product_le (levels_le (two_rho_le hm) hLmax)

theorem scale_pos {L : ℕ} (hL : 0 < L) (i : ℕ) : 0 < scale L i := by
  unfold scale
  positivity

theorem scale_succ (L i : ℕ) : scale L i = 2 * scale L (i + 1) := by
  rw [scale, scale, pow_succ]
  field_simp

theorem scale_grid (A L i : ℕ) : (count A i : ℝ) * scale L i = A * L := by
  rw [scale, count]
  push_cast
  field_simp

theorem scale_last (m L : ℕ) : scale L (levels m L) * rho m ≤ 1 / 2 := by
  rw [scale, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  have h : 2 * (rho m : ℝ) * L ≤ (2 : ℝ) ^ levels m L := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2 * rho m * L)
  linarith

theorem scale_lower {m L i : ℕ} (hL : 0 < L) (hi : i ≤ levels m L) :
    1 / (4 * (rho m : ℝ)) < scale L i := by
  have hρ := rho_pos m
  have h : 1 < 2 * rho m * L := by nlinarith
  have hp : 2 ^ i < 4 * rho m * L := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans_lt ?_
    unfold levels
    exact (pow_clog_lt (by decide) h).trans_eq (by ring)
  rw [scale, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (L : ℝ)]
  exact_mod_cast hp

theorem scale_bounds {m L i : ℕ} (hm : 64 ≤ m) (hL : 0 < L) (hi : i ≤ levels m L) :
    1 / (2 * (m : ℝ)) ≤ scale L i ∧ scale L i ≤ L := by
  have hρ := rho_pos m
  constructor
  · refine le_trans ?_ (scale_lower hL hi).le
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show 4 * rho m ≤ 2 * m by have := two_rho_le hm; omega)
  · exact div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-! ## Connecting the rounded mask to the finite layers -/

/-- Relate the two conventions for summing one parity class. -/
theorem residue_eq_branch {r : ℤ} (hr : r = 0 ∨ r = 1) (f : ℤ → ℝ) :
    (∑' u, residue r f u) = ∑' j : ℤ, f (2 * j + r) := by
  have hs : Function.support (residue r f) ⊆ Set.range (fun j : ℤ => 2 * j + r) := by
    intro u hu
    have h : u % 2 = r := by
      by_contra hh
      exact hu (by simp [residue, hh])
    exact ⟨(u - r) / 2, by dsimp; omega⟩
  rw [← (branch_injective r).tsum_eq hs]
  apply tsum_congr
  intro j
  have h : (2 * j + r) % 2 = r := by omega
  simp [residue, h]

/-- The exact parity assumption of (10) holds for the rounded Gaussian mask. -/
theorem mask_balanced (m : ℕ) : Balanced (rho m ^ 2) (b m (rho m ^ 2) (rho m)) := by
  have hρ := rho_pos m
  have hb := b_supported (show 1 ≤ rho m ^ 2 from Nat.one_le_iff_ne_zero.mpr (by positivity)) m (rho m)
  intro r hr
  rw [← residue_tsum hb.off, residue_eq_branch hr]
  exact b_parity _ _ _ hr

theorem mask_mass {m : ℕ} (hm : 64 ≤ m) :
    ∑ u ∈ offsets (rho m ^ 2), |b m (rho m ^ 2) (rho m) u| ≤ 3 := by
  have hρ := rho_pos m
  have hb := b_supported (show 1 ≤ rho m ^ 2 from Nat.one_le_iff_ne_zero.mpr (by positivity)) m (rho m)
  refine (hb.summable.abs.sum_le_tsum _ (fun _ _ => abs_nonneg _)).trans ?_
  exact b_mass (by omega) (by positivity) (by exact_mod_cast rho_sq_ge m)
    (by push_cast; rfl) (rho_sq_lt (by omega)).le

/-- Gaussian samples indexed by level, evaluation point and center index. -/
def samples (m : ℕ) (z : ℤ) (L i : ℕ) : ℤ → ℤ → ℝ :=
  sample z (rho m) (scale L i)

/-- The explicit short expansion. All weights are obtained from the rounded,
parity-corrected finite mask, with no exact analytic coefficients left. -/
def expansion (m : ℕ) (z : ℤ) (L : ℕ) : ℤ → ℝ :=
  approximation (rho m) (rho m ^ 2) (levels m L) (b m (rho m ^ 2) (rho m)) (samples m z L)

theorem sample_coarse (m : ℕ) (z : ℤ) (L i : ℕ) (x j : ℤ) :
    samples m z L i x j =
      G (2 * scale L (i + 1)) (leftEnd z + j * (scale L i / rho m)) x := by
  unfold samples sample
  rw [← scale_succ]

theorem sample_shift (m : ℕ) (z : ℤ) (L i : ℕ) (x j u : ℤ) :
    samples m z L (i + 1) x (2 * j + u) =
      G (scale L (i + 1)) (leftEnd z + j * (scale L i / rho m) +
        u * (scale L (i + 1) / rho m)) x := by
  unfold samples sample
  rw [scale_succ L i]
  push_cast
  congr 1
  ring

/-- Equation (7) on the actual grids, including the shift of each center. -/
theorem center_error {m L : ℕ} (hm : 64 ≤ m) (hL : 0 < L) (z : ℤ) (i : ℕ) (j : ℤ) :
    L1Bound (fun x => samples m z L i x j -
      ∑ u ∈ offsets (rho m ^ 2), b m (rho m ^ 2) (rho m) u *
        samples m z L (i + 1) x (2 * j + u)) (7 * eta m * (1 + scale L (i + 1))) := by
  have hρ := rho_pos m
  simp only [sample_coarse m z L i, sample_shift m z L i]
  exact finite_refinement_l1 (m := m) (A := rho m) (K := rho m ^ 2) (by omega) (by positivity)
    (by exact_mod_cast rho_sq_ge m) (by push_cast; rfl) (rho_sq_lt (by omega)).le
    (scale_pos hL (i + 1)) (leftEnd z + j * (scale L i / rho m))

/-- Formula (9) for the explicit grid, for every step used in the expansion. -/
theorem step_error {m L : ℕ} (hm : 64 ≤ m) (hL : 0 < L) (z : ℤ) (i : ℕ)
    (hi : i ∈ range (levels m L)) :
    L1Bound (fun x => layer (rho m) (samples m z L) i x -
      refined (rho m) (rho m ^ 2) (b m (rho m ^ 2) (rho m)) (samples m z L) i x)
      (18 * rho m * L * eta m) := by
  rw [mem_range] at hi
  exact layer_l1 (rho_pos m) (Nat.cast_nonneg L) (eta_pos m).le
    (scale_lower hL (show i + 1 ≤ levels m L by omega)).le (scale_grid _ _ _)
    (fun j _ => center_error hm hL z i j)

/-- Formula (3) with the chosen parameters, including the last grid size. -/
theorem last_error {m L : ℕ} (hL : 0 < L) (z : ℤ) :
    L1Bound (fun x => layer (rho m) (samples m z L) (levels m L) x - target z L x)
      (20 * rho m * L * eta m) := by
  have hρ := rho_pos m
  exact finest_error (m := m) (A := rho m) (by exact_mod_cast hρ)
    (by exact_mod_cast rho_sq_ge m) (scale_pos hL _) (scale_last m L)
    (scale_lower hL le_rfl).le (scale_grid _ _ _) z

/-- End-to-end approximation on all of ℤ, with no assumptions on the samples,
the rounded weights, the final layer, or the refinement errors. -/
theorem expansion_error {m bits L : ℕ} (hbits : 4 ≤ bits)
    (hm : 64 * Nat.clog 2 (bits + 1) ≤ m) (hL : 0 < L) (hLmax : L ≤ 2 ^ bits) (z : ℤ) :
    L1Bound (fun x => expansion m z L x - target z L x) (L * ((2 : ℝ) ^ (2 * m))⁻¹) := by
  have hm' := precision_ge hbits hm
  have hρ := two_rho_le hm'
  exact approximation_relative (mask_balanced m) (Nat.cast_nonneg L) hbits hm (by omega)
    (levels_bound hm' hLmax) (last_error hL z) (step_error hm' hL z)

/-- Number of terms in the explicit expansion. -/
theorem expansion_card (m L : ℕ) :
    rho m + ∑ i ∈ range (levels m L), (bands (count (rho m) (i + 1)) (rho m ^ 2)).card ≤
      rho m + 4 * rho m ^ 2 * levels m L := by
  simpa only [show count (rho m) 0 = rho m by simp [count]] using
    total_card_le (rho m) (rho m ^ 2) (levels m L)

/-- Sum of absolute weights, with the coarse layer counted explicitly. -/
theorem expansion_weight {m : ℕ} (hm : 64 ≤ m) (L : ℕ) :
    (∑ _j ∈ range (rho m), |1 / (rho m : ℝ)|) +
      (∑ i ∈ range (levels m L), ∑ k ∈ bands (count (rho m) (i + 1)) (rho m ^ 2),
        |weight (count (rho m) (i + 1)) (rho m ^ 2) (rho m)
          (b m (rho m ^ 2) (rho m)) k|) ≤ 1 + 16 * rho m * levels m L := by
  simpa only [show count (rho m) 0 = rho m by simp [count]] using
    total_weight_le (rho_pos m) (mask_mass hm) (levels m L)

/-! ## Uniform indexing and exact dyadic data -/

/-- Finite list of center indices for a fixed level. -/
def indices (m : ℕ) : ℕ → Finset ℤ
  | 0 => Ico 0 (rho m : ℤ)
  | i + 1 => bands (count (rho m) (i + 1)) (rho m ^ 2)

/-- Signed coefficient at a level and center index. -/
def coefficient (m : ℕ) : ℕ → ℤ → ℝ
  | 0, _ => 1 / (rho m : ℝ)
  | i + 1, k => weight (count (rho m) (i + 1)) (rho m ^ 2) (rho m)
      (b m (rho m ^ 2) (rho m)) k

/-- The center corresponding to the integer index `k`. -/
def center (m : ℕ) (z : ℤ) (L i : ℕ) (k : ℤ) : ℝ :=
  leftEnd z + k * (scale L i / rho m)

theorem sum_indices_zero (m : ℕ) (f : ℤ → ℝ) :
    ∑ k ∈ indices m 0, f k = ∑ j ∈ range (rho m), f j := by
  symm
  refine sum_nbij' (fun j => (j : ℤ)) Int.toNat ?_ ?_ ?_ ?_ (by intros; rfl)
  all_goals
    intro j hj
    simp only [indices, mem_Ico, mem_range] at hj ⊢
    omega

/-- Evaluation as an ordinary finite Gaussian expansion with a single indexing
convention for the coarse layer and all subsequent boundary layers. -/
theorem expansion_sum (m : ℕ) (z : ℤ) (L : ℕ) (x : ℤ) :
    expansion m z L x = ∑ i ∈ range (levels m L + 1), ∑ k ∈ indices m i,
      coefficient m i k * G (scale L i) (center m z L i k) x := by
  rw [sum_range_succ', add_comm, sum_indices_zero]
  unfold expansion approximation layer fine
  rw [show count (rho m) 0 = rho m by simp [count], mul_sum]
  rfl

theorem indices_card (m L : ℕ) :
    ∑ i ∈ range (levels m L + 1), (indices m i).card ≤
      rho m + 4 * rho m ^ 2 * levels m L := by
  rw [sum_range_succ', add_comm, show indices m 0 = Ico (0 : ℤ) (rho m : ℤ) from rfl,
    Int.card_Ico, sub_zero, Int.toNat_natCast]
  exact expansion_card m L

theorem coefficient_mass {m : ℕ} (hm : 64 ≤ m) (L : ℕ) :
    ∑ i ∈ range (levels m L + 1), ∑ k ∈ indices m i, |coefficient m i k| ≤
      1 + 16 * rho m * levels m L := by
  rw [sum_range_succ', add_comm, sum_indices_zero]
  exact expansion_weight hm L

theorem coefficient_bound {m : ℕ} (hm : 64 ≤ m) (i : ℕ) (k : ℤ) :
    |coefficient m i k| ≤ 4 / (rho m : ℝ) := by
  have hρ := rho_pos m
  cases i with
  | zero =>
    rw [coefficient, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  | succ i => exact abs_weight_le (by positivity) (mask_mass hm) _ _

/-- Dyadic representation of a center, including the half-integer translation. -/
theorem center_dyadic (m : ℕ) (z : ℤ) (L i : ℕ) (k : ℤ) :
    ∃ a : ℤ, center m z L i k = (a : ℝ) / 2 ^ (1 + i + Nat.clog 4 (4 * m)) := by
  refine ⟨(2 * z - 1) * 2 ^ i * rho m + 2 * k * L, ?_⟩
  rw [center, leftEnd, scale, pow_add, pow_add]
  unfold rho
  push_cast
  field_simp

/-- Multiplying the level coefficient by the common scale factor recovers a
multiple of `2^(-4m)`, even after the boundary terms have been combined. -/
theorem coefficient_grid (m i : ℕ) (k : ℤ) :
    OnGrid m (coefficient m i k * rho m) := by
  have hρ : (rho m : ℝ) ≠ 0 := by exact_mod_cast (rho_pos m).ne'
  cases i with
  | zero =>
    rw [coefficient, div_mul_cancel₀ _ hρ]
    exact OnGrid.one m
  | succ i =>
    rw [coefficient, weight, div_mul_cancel₀ _ hρ]
    refine OnGrid.sub ?_ (OnGrid.finset (b_grid m _ _) _)
    unfold indicator
    split
    · exact OnGrid.one m
    · exact OnGrid.zero m

/-- The signed numerator bound is independent of the number of centers. -/
theorem coefficient_dyadic {m : ℕ} (hm : 64 ≤ m) (i : ℕ) (k : ℤ) :
    ∃ a : ℤ, coefficient m i k = (a : ℝ) / 2 ^ (4 * m + Nat.clog 4 (4 * m)) ∧
      |a| ≤ 4 * 2 ^ (4 * m) := by
  have hρ : 0 < (rho m : ℝ) := by exact_mod_cast rho_pos m
  obtain ⟨a, ha⟩ := coefficient_grid m i k
  refine ⟨a, ?_, ?_⟩
  · have h : (rho m : ℝ) = 2 ^ Nat.clog 4 (4 * m) := by simp [rho]
    rw [pow_add, ← h, div_mul_eq_div_div]
    exact (eq_div_iff hρ.ne').mpr ha
  · have hb := (le_div_iff₀ hρ).mp (coefficient_bound hm i k)
    rw [← abs_of_pos hρ, ← abs_mul, ha, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (4 * m)),
      div_le_iff₀ (by positivity)] at hb
    exact_mod_cast hb

/-! ## Bit bounds for the finite expansion -/

theorem index_abs_le {m i : ℕ} {k : ℤ} (hk : k ∈ indices m i) :
    |k| ≤ (count (rho m) i : ℤ) + (rho m : ℤ) ^ 2 := by
  rw [abs_le]
  cases i with
  | zero =>
    rw [indices, mem_Ico] at hk
    simp only [count, pow_zero, mul_one]
    have h := sq_nonneg (rho m : ℤ)
    omega
  | succ i =>
    rw [indices] at hk
    have h := bands_subset _ _ hk
    rw [cover, mem_Ico, Nat.cast_pow] at h
    omega

theorem center_bound {m L i : ℕ} {k : ℤ} (hk : k ∈ indices m i) (z : ℤ) :
    |center m z L i k| ≤ |(z : ℝ)| + 1 + ((rho m : ℝ) + 1) * L := by
  have hρ : 0 < (rho m : ℝ) := by exact_mod_cast rho_pos m
  have hscale : 0 ≤ scale L i := by unfold scale; positivity
  have hL : scale L i ≤ L := div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hc : (count (rho m) i : ℝ) * (scale L i / rho m) = L := by
    rw [← mul_div_assoc, scale_grid]
    field_simp
  have hk' : |(k : ℝ)| ≤ (count (rho m) i : ℝ) + (rho m : ℝ) ^ 2 := by
    exact_mod_cast index_abs_le hk
  unfold center
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold leftEnd
    refine (abs_sub _ _).trans ?_
    norm_num
  · rw [abs_mul, abs_of_nonneg (show 0 ≤ scale L i / rho m by positivity)]
    refine (mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ scale L i / rho m)).trans ?_
    rw [add_mul, hc, show (rho m : ℝ) ^ 2 * (scale L i / rho m) = rho m * scale L i by
      field_simp]
    linarith [mul_le_mul_of_nonneg_left hL hρ.le]

theorem rho_exponent_le {m : ℕ} (hm : 1 ≤ m) : Nat.clog 4 (4 * m) ≤ m := by
  apply Nat.clog_le_of_le_pow
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

theorem levels_linear {m bits L : ℕ} (hm : 64 ≤ m) (hL : L ≤ 2 ^ bits) :
    levels m L ≤ bits + 1 + m := by
  have h : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow (show m < 2 ^ m from Nat.lt_two_pow_self).le
  exact (levels_le (two_rho_le hm) hL).trans (by omega)

theorem center_bits {m bits L i : ℕ} {k z : ℤ} (hm : 64 ≤ m)
    (hL : L ≤ 2 ^ bits) (hz : |z| ≤ 2 ^ bits) (hi : i ≤ levels m L) (hk : k ∈ indices m i) :
    ∃ (a : ℤ) (e : ℕ), center m z L i k = (a : ℝ) / 2 ^ e ∧
      e ≤ bits + 2 * m + 2 ∧ |a| ≤ 2 ^ (2 * bits + 3 * m + 2) := by
  obtain ⟨a, ha⟩ := center_dyadic m z L i k
  let e := 1 + i + Nat.clog 4 (4 * m)
  have he : e ≤ bits + 2 * m + 2 := by
    have h₁ := levels_linear hm hL
    have h₂ := rho_exponent_le (show 1 ≤ m by omega)
    unfold e
    omega
  have hp : rho m + 3 ≤ 2 ^ m := by
    have hρ := two_rho_le hm
    have h : m < 2 ^ m := Nat.lt_two_pow_self
    omega
  have hc : |center m z L i k| ≤ 2 ^ (m + bits) := by
    refine (center_bound hk z).trans ?_
    have hz' : |(z : ℝ)| ≤ 2 ^ bits := by exact_mod_cast hz
    have hL' : (L : ℝ) ≤ 2 ^ bits := by exact_mod_cast hL
    have hp' : (rho m : ℝ) + 3 ≤ 2 ^ m := by exact_mod_cast hp
    have h₀ : (1 : ℝ) ≤ 2 ^ bits := one_le_pow₀ (by norm_num)
    rw [pow_add]
    linarith only [hz', h₀, mul_le_mul_of_nonneg_left hL' (show 0 ≤ (rho m : ℝ) + 1 by positivity),
      mul_le_mul_of_nonneg_right hp' (show 0 ≤ (2 : ℝ) ^ bits by positivity)]
  refine ⟨a, e, ha, he, ?_⟩
  rw [ha, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ e),
    div_le_iff₀ (by positivity), ← pow_add] at hc
  have h : |(a : ℝ)| ≤ 2 ^ (2 * bits + 3 * m + 2) :=
    hc.trans (pow_le_pow_right₀ (by norm_num) (by unfold e at he; omega))
  exact_mod_cast h

theorem coefficient_bits {m : ℕ} (hm : 64 ≤ m) (i : ℕ) (k : ℤ) :
    ∃ (a : ℤ) (e : ℕ), coefficient m i k = (a : ℝ) / 2 ^ e ∧
      e ≤ 5 * m ∧ |a| ≤ 2 ^ (4 * m + 2) := by
  obtain ⟨a, ha, hb⟩ := coefficient_dyadic hm i k
  refine ⟨a, _, ha, ?_, ?_⟩
  · have h := rho_exponent_le (show 1 ≤ m by omega)
    omega
  · rw [pow_add, mul_comm]
    exact hb


theorem scale_bits {m bits L i : ℕ} (hm : 64 ≤ m) (hL : L ≤ 2 ^ bits)
    (hi : i ≤ levels m L) :
    ∃ (a e : ℕ), scale L i = (a : ℝ) / 2 ^ e ∧
      e ≤ bits + 1 + m ∧ a ≤ 2 ^ bits :=
  ⟨L, i, rfl, hi.trans (levels_linear hm hL), hL⟩

/-- Equivalence between the finset representation and the original open
interval with half-integer endpoints. -/
theorem mem_interval_iff {z x : ℤ} {L : ℕ} :
    x ∈ interval z L ↔ leftEnd z < (x : ℝ) ∧ (x : ℝ) < leftEnd z + L := by
  constructor
  · intro h
    obtain ⟨hl, hr⟩ := interval_margin h
    constructor <;> linarith
  · rintro ⟨hl, hr⟩
    rw [interval, mem_Ico]
    unfold leftEnd at hl hr
    constructor
    · by_contra! h
      have hc : (x : ℝ) + 1 ≤ z := by exact_mod_cast Int.lt_iff_add_one_le.mp h
      linarith
    · by_contra! h
      have hc : (z : ℝ) + L ≤ x := by exact_mod_cast h
      linarith

end
end DLog.Boundary
