import DLog.PairProducts
import DLog.Sparse

/-!
# Sparse truncation for paired quadrature

The initial quadrature level is free. An increment at level `j + 1` uses the
error estimate at level `j`, whose exponent is exactly the cost of `j + 1`.
The last level of a finite telescoping expansion is replaced by the target
only in the proof. Its cost excludes it from every retained product.
-/

noncomputable section

namespace DLog.PairSparse

open Finset PairProducts

variable {b d n : ℕ}

/-- The only analytic estimates required for one pair of coordinates. -/
structure Valid (F : ℝ) (V : ℕ → ℝ) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  target : |F| ≤ w
  error (j : ℕ) : |F - V j| ≤ 2 ^ 12 * (1 / 4 : ℝ) ^ precision j * w

/-- Level zero is the full coarse rule. Higher levels use adjacent rules. -/
def increment (V : ℕ → ℝ) : ℕ → ℝ
  | 0 => V 0
  | j + 1 => V (j + 1) - V j

/-- One product selected by a multi-index of levels. -/
def term (V : Fin (d / 2) → ℕ → ℝ) (k : Index b d) : ℝ :=
  ∏ i, increment (V i) (k i)

/-- The sum computed using exactly the index set of `PairProducts`. -/
def truncated (b d : ℕ) (V : Fin (d / 2) → ℕ → ℝ) : ℝ :=
  ∑ k ∈ retained b d, term V k

/-- The coefficient bound for one product of increments. -/
def coefficient (k : Index b d) : ℝ :=
  ∏ i, (2 : ℝ) ^ 13 * (1 / 2 : ℝ) ^ cost (k i)

/-- `2^(14h - C/2)` with `h = d/2`. The cutoff is divisible by four. -/
def tailFactor (b d : ℕ) : ℝ :=
  (2 : ℝ) ^ (14 * (d / 2)) * (1 / 2 : ℝ) ^ (cutoff b d / 2)

theorem coefficient_pos (k : Index b d) : 0 < coefficient k :=
  prod_pos (fun _ _ => by positivity)

theorem tailFactor_pos (b d : ℕ) : 0 < tailFactor b d := by
  unfold tailFactor
  positivity

section Increments

variable {F w : ℝ} {V : ℕ → ℝ}

theorem precision_next (j : ℕ) : precision (j + 1) = 2 * precision j := by
  unfold precision
  rw [pow_succ]
  ring

theorem Valid.increment_le (h : Valid F V w) (j : ℕ) :
    |increment V j| ≤ (2 : ℝ) ^ 13 * (1 / 2 : ℝ) ^ cost j * w := by
  have hw := h.nonneg
  cases j with
  | zero =>
    have he : |F - V 0| ≤ 2 ^ 12 * w :=
      (h.error 0).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (by norm_num) (by norm_num))) hw)
    rw [increment, cost, if_pos rfl, pow_zero, mul_one]
    have ht := abs_sub_le (V 0) F 0
    rw [sub_zero, sub_zero, abs_sub_comm] at ht
    linarith [h.target]
  | succ j =>
    have hp : (1 / 4 : ℝ) ^ precision (j + 1) ≤ (1 / 4 : ℝ) ^ precision j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by rw [precision_next]; omega)
    have he := (h.error (j + 1)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by positivity)) hw)
    rw [increment, cost, if_neg (Nat.succ_ne_zero _), precision_next,
      pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    refine (abs_sub_le _ F _).trans ?_
    rw [abs_sub_comm (V (j + 1))]
    linarith [h.error j]

theorem sum_increment (V : ℕ → ℝ) (J : ℕ) :
    (∑ j : Fin (J + 1), increment V j.val) = V J := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, increment]
  rw [Fin.sum_univ_eq_sum_range (fun j => V (j + 1) - V j), sum_range_sub]
  ring

/-- The terminal correction is used only to justify finite telescoping. -/
private def finish (J : ℕ) (F : ℝ) (V : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < J then V j else F

private theorem Valid.finish_valid (h : Valid F V w) (J : ℕ) :
    Valid F (finish J F V) w := by
  refine ⟨h.nonneg, h.target, fun j => ?_⟩
  unfold finish
  split
  · exact h.error j
  · rw [sub_self, abs_zero]
    exact mul_nonneg (by positivity) h.nonneg

private theorem increment_finish {j J : ℕ} (hj : j < J) (F : ℝ) (V : ℕ → ℝ) :
    increment (finish J F V) j = increment V j := by
  cases j with
  | zero => simp only [increment, finish, if_pos hj]
  | succ j =>
    simp only [increment, finish, if_pos hj, if_pos (Nat.lt_of_succ_lt hj)]

end Increments

theorem term_le {F w : Fin (d / 2) → ℝ} {V : Fin (d / 2) → ℕ → ℝ}
    (h : ∀ i, Valid (F i) (V i) (w i)) (k : Index b d) :
    |term V k| ≤ coefficient k * ∏ i, w i := by
  rw [term, abs_prod, coefficient, ← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => (h i).increment_le _)

theorem cost_ge (j : ℕ) : 2 * j ≤ cost j := by
  simpa only [cost, precision, Sparse.cost, Nat.mul_comm 64] using
    Sparse.cost_ge (by decide : 2 ≤ 64) j

theorem retained_lt (k : Index b d) (hk : k ∈ retained b d) (i : Fin (d / 2)) :
    (k i).val < depth b d := by
  have hd : 0 < d := by have := i.isLt; omega
  have hm : 0 < Nat.clog 2 (m b) :=
    Nat.clog_pos (by decide) (by unfold m; omega)
  have hl : 0 < lam b d :=
    Nat.add_pos_right _ (Nat.mul_pos hd hm)
  have hc : 1 < cutoff b d := by unfold cutoff; omega
  have hj : 0 < depth b d := Nat.clog_pos (by decide) hc
  have ht : cutoff b d < cost (depth b d) := by
    rw [cost, if_neg hj.ne', precision]
    have : cutoff b d ≤ 2 ^ depth b d := Nat.le_pow_clog (by decide) _
    omega
  have hi : cost (k i) ≤ cutoff b d :=
    (single_le_sum (f := fun a => cost (k a)) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (mem_filter.mp hk).2
  refine lt_of_le_of_ne (Nat.le_of_lt_succ (k i).isLt) ?_
  intro he
  rw [he] at hi
  exact ht.not_ge hi

/-- The complementary coefficient sum pays half the cutoff for accuracy
and the other half for summing a product of geometric series. -/
theorem discarded_mass (b d : ℕ) :
    (∑ k : Index b d with cutoff b d < ∑ i, cost (k i), coefficient k) ≤
      tailFactor b d := by
  have hc : 2 * (cutoff b d / 2) = cutoff b d := by unfold cutoff; omega
  have ht := Sparse.tail_bound (depth b d) (cutoff b d / 2) cost_ge
    (fun _ : Fin (d / 2) => (2 : ℝ) ^ 12) (fun _ => by positivity)
  rw [hc, prod_const, card_univ, Fintype.card_fin] at ht
  have hf : (4 : ℝ) ^ (d / 2) * ((2 : ℝ) ^ 12) ^ (d / 2) = 2 ^ (14 * (d / 2)) := by
    rw [← mul_pow, pow_mul]
    norm_num
  rw [hf] at ht
  simp only [Sparse.totalCost, coefficient, tailFactor,
    show 2 * (2 : ℝ) ^ 12 = 2 ^ 13 by norm_num] at ht ⊢
  exact ht

/-- Pointwise error for the actual retained increments, including zero
weights and the empty product. No infinite tensor expansion is assumed. -/
theorem retained_error (b d : ℕ) {F w : Fin (d / 2) → ℝ}
    {V : Fin (d / 2) → ℕ → ℝ} (h : ∀ i, Valid (F i) (V i) (w i)) :
    |(∏ i, F i) - truncated b d V| ≤ tailFactor b d * ∏ i, w i := by
  let U := fun i => finish (depth b d) (F i) (V i)
  have hu (i) : Valid (F i) (U i) (w i) := (h i).finish_valid _
  have hall : (∏ i, F i) = ∑ k : Index b d, term U k := by
    have hsum (i) : F i = ∑ j : Fin (depth b d + 1), increment (U i) j.val := by
      rw [sum_increment]
      simp only [U, finish, lt_self_iff_false, if_false]
    simp_rw [hsum]
    exact Fintype.prod_sum (fun i (j : Fin (depth b d + 1)) => increment (U i) j.val)
  have hkeep : truncated b d V = ∑ k ∈ retained b d, term U k := by
    apply sum_congr rfl
    intro k hk
    exact prod_congr rfl fun i _ => (increment_finish (retained_lt k hk i) _ _).symm
  have he : (∏ i, F i) - truncated b d V =
      ∑ k : Index b d with cutoff b d < ∑ i, cost (k i), term U k := by
    rw [hall, hkeep, sub_eq_iff_eq_add', retained]
    simpa only [not_le] using
      (sum_filter_add_sum_filter_not (univ : Finset (Index b d))
        (fun k => ∑ i, cost (k i) ≤ cutoff b d) (term U)).symm
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => term_le hu k).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (discarded_mass b d)
    (prod_nonneg fun i _ => (h i).nonneg)

section OuterSum

variable {X : Type*} {χ : X → ℂ}

/-- Absolute majorant for the outer sum. The phase may depend jointly on
every coordinate and may also include an arbitrary complex weight. -/
def mass {h : ℕ} (χ : X → ℂ) (w : X → Fin h → ℝ) (x : X) : ℝ :=
  ‖χ x‖ * ∏ i, w x i

/-- A weighted summand, before summation over the outer variables. -/
def weighted (χ : X → ℂ) (f : X → ℝ) (x : X) : ℂ := χ x * (f x : ℂ)

theorem norm_weighted (χ : X → ℂ) (f : X → ℝ) (x : X) :
    ‖weighted χ f x‖ = ‖χ x‖ * |f x| := by
  rw [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs]

variable {F w : X → Fin (d / 2) → ℝ} {V : X → Fin (d / 2) → ℕ → ℝ}

/-- For each multi-index the whole weighted product is absolutely summable. -/
theorem term_summable (h : ∀ x i, Valid (F x i) (V x i) (w x i))
    (hs : Summable (mass χ w)) (k : Index b d) :
    Summable (fun x => ‖weighted χ (fun y => term (V y) k) x‖) := by
  refine (hs.mul_left (coefficient k)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro x
  rw [norm_weighted, mass, mul_left_comm (coefficient k)]
  exact mul_le_mul_of_nonneg_left (term_le (h x) k) (norm_nonneg _)

/-- The retained sum can be evaluated with one outer sum for each index. -/
theorem exchange (b d : ℕ) {F w : X → Fin (d / 2) → ℝ}
    {V : X → Fin (d / 2) → ℕ → ℝ} (h : ∀ x i, Valid (F x i) (V x i) (w x i))
    (hs : Summable (mass χ w)) :
    (∑' x, weighted χ (fun y => truncated b d (V y)) x) =
    ∑ k ∈ retained b d, ∑' x, weighted χ (fun y => term (V y) k) x := by
  let f (k : Index b d) := weighted χ (fun y => term (V y) k)
  have hf (k : Index b d) (_ : k ∈ retained b d) : Summable (f k) :=
    (term_summable h hs k).of_norm
  rw [← Summable.tsum_finsetSum hf]
  apply tsum_congr
  intro x
  simp only [f, weighted, truncated, Complex.ofReal_sum, mul_sum]

/-- Absolute convergence of the target and its approximation, with an
explicit bound on the sum of the absolute differences. -/
theorem weighted_l1 (b d : ℕ) {F w : X → Fin (d / 2) → ℝ}
    {V : X → Fin (d / 2) → ℕ → ℝ} (h : ∀ x i, Valid (F x i) (V x i) (w x i))
    (hs : Summable (mass χ w)) :
    let f := weighted χ (fun y => ∏ i, F y i)
    let g := weighted χ (fun y => truncated b d (V y))
    Summable (fun x => ‖f x‖) ∧ Summable (fun x => ‖g x‖) ∧
    Sparse.L1Bound (fun x => f x - g x) (tailFactor b d * ∑' x, mass χ w x) := by
  let f := weighted χ (fun y => ∏ i, F y i)
  let g := weighted χ (fun y => truncated b d (V y))
  have hf : Summable (fun x => ‖f x‖) := by
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    unfold f
    rw [norm_weighted, mass, abs_prod]
    exact mul_le_mul_of_nonneg_left
      (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => (h x i).target)) (norm_nonneg _)
  have he (x : X) : ‖f x - g x‖ ≤ tailFactor b d * mass χ w x := by
    simp only [f, g, weighted, ← mul_sub, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mass]
    rw [mul_left_comm (tailFactor b d)]
    exact mul_le_mul_of_nonneg_left (retained_error b d (h x)) (norm_nonneg _)
  have hm := hs.mul_left (tailFactor b d)
  have herr : Summable (fun x => ‖f x - g x‖) := hm.of_nonneg_of_le (fun _ => norm_nonneg _) he
  have hg : Summable g := by
    simpa only [sub_sub_cancel] using hf.of_norm.sub herr.of_norm
  refine ⟨hf, hg.norm, Sparse.l1Bound_iff_tsum.mpr ⟨herr, ?_⟩⟩
  rw [← tsum_mul_left]
  exact herr.tsum_le_tsum he hm

/-- The accumulated error after multiplication by arbitrary complex weights. -/
theorem weighted_error (b d : ℕ) {F w : X → Fin (d / 2) → ℝ}
    {V : X → Fin (d / 2) → ℕ → ℝ} (h : ∀ x i, Valid (F x i) (V x i) (w x i))
    (hs : Summable (mass χ w)) :
    ‖(∑' x, weighted χ (fun y => ∏ i, F y i) x) -
      ∑' x, weighted χ (fun y => truncated b d (V y)) x‖ ≤
      tailFactor b d * ∑' x, mass χ w x := by
  obtain ⟨hf, hg, he⟩ := weighted_l1 b d h hs
  rw [← hf.of_norm.tsum_sub hg.of_norm]
  exact (norm_tsum_le_tsum_norm he.summable_norm).trans he.tsum_norm_le

/-- The factor `2^(4n)` accommodates the ball and the Gaussian lattice mass. -/
theorem quarter_budget (hn : 0 < n) (hd : d ≤ n) (hb : n ≤ b) :
    tailFactor b d * 2 ^ (4 * n) < (1 / 2 : ℝ) ^ (cutoff b d / 4) := by
  have hlam : n ≤ lam b d := hb.trans (Nat.le_add_right _ _)
  have he : 14 * (d / 2) + 4 * n < cutoff b d / 4 := by
    unfold cutoff
    omega
  have hh : cutoff b d / 2 = cutoff b d / 4 + cutoff b d / 4 := by
    unfold cutoff
    omega
  rw [tailFactor, mul_right_comm, ← pow_add]
  refine (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) he)
    (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (cutoff b d / 2))).trans_eq ?_
  rw [hh, pow_add, ← mul_assoc, ← mul_pow]
  norm_num

/-- The sparse approximation with the numerical budget of the paired algorithm. -/
theorem outer_error (hn : 0 < n) (hd : d ≤ n) (hb : n ≤ b)
    (h : ∀ x i, Valid (F x i) (V x i) (w x i)) (hs : Summable (mass χ w))
    (hm : (∑' x, mass χ w x) ≤ 2 ^ (4 * n)) :
    ‖(∑' x, weighted χ (fun y => ∏ i, F y i) x) -
      ∑ k ∈ retained b d, ∑' x, weighted χ (fun y => term (V y) k) x‖ <
      (1 / 2 : ℝ) ^ (cutoff b d / 4) := by
  rw [← exchange b d h hs]
  exact (weighted_error b d h hs).trans_lt
    ((mul_le_mul_of_nonneg_left hm (tailFactor_pos b d).le).trans_lt (quarter_budget hn hd hb))

end OuterSum

end DLog.PairSparse
