import DLog.ShellMoment

/-!
# Linear-precision interpolation from closely spaced Gaussian nodes

The rates are the rational numbers `L + i / (L * (N + 1))` of the linear
sampling plan. The error analysis uses the combined moments at the actual
interpolation nodes. It allows perturbations of both nodes and data, followed
by separate dyadic rounding of the weights and the final two components.
-/

namespace DLog.LinearShell

open Finset Real BallInterpolation

variable {N b : ℕ}

/-- Integer implementation of the least integer at least `√(7b)` for positive `b`. -/
def start (b : ℕ) : ℕ := 1 + Nat.sqrt (7 * b - 1)

def rate (N b : ℕ) (i : Index N) : ℚ :=
  (start b : ℚ) + (i.val : ℚ) / (start b * ((N : ℚ) + 1))

def precision (N b : ℕ) : ℕ := 58 * b * (N + 1)

def weightBits (b : ℕ) : ℕ := 32 * b

def outputBits (b : ℕ) : ℕ := 24 * b + 2

theorem start_pos (b : ℕ) : 0 < start b := by unfold start; omega

theorem start_le_iff (hb : 0 < b) (k : ℕ) : start b ≤ k ↔ 7 * b ≤ k ^ 2 := by
  rw [start, Nat.add_comm 1, Nat.add_one_le_iff, Nat.sqrt_lt']
  omega

theorem start_eq (hb : 0 < b) : start b = ⌈√(7 * (b : ℝ))⌉₊ := by
  apply eq_of_forall_ge_iff
  intro k
  rw [start_le_iff hb, Nat.ceil_le, Real.sqrt_le_left (Nat.cast_nonneg _)]
  norm_cast

theorem start_bounds (hb : 4 ≤ b) :
    7 * b ≤ start b ^ 2 ∧ start b ^ 2 + 3 ≤ 11 * b := by
  have hpos : 0 < b := by omega
  refine ⟨(start_le_iff hpos _).mp le_rfl, ?_⟩
  have hcap : start b ≤ 2 * b - 1 := by
    rw [start_le_iff hpos]
    have he : 2 * b - 1 + 1 = 2 * b := by omega
    nlinarith [show 1 ≤ 2 * b - 1 by omega]
  have hsq : (start b - 1) ^ 2 ≤ 7 * b - 1 := by
    rw [start, Nat.add_sub_cancel_left]
    exact Nat.sqrt_le' _
  have he : start b - 1 + 1 = start b := by have := start_pos b; omega
  have hsq' : start b ^ 2 = (start b - 1) ^ 2 + 2 * (start b - 1) + 1 := by
    conv_lhs => rw [← he]
    ring
  omega

noncomputable section

/-- One unit at binary precision `t`. -/
def eps (t : ℕ) : ℝ := (1 / 2 : ℝ) ^ t

def rho (b : ℕ) : ℝ := eps (27 * b)

theorem eps_pos (t : ℕ) : 0 < eps t := by unfold eps; positivity

theorem eps_mono {s t : ℕ} (h : s ≤ t) : eps t ≤ eps s :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem eps_strict {s t : ℕ} (h : s < t) : eps t < eps s :=
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h

theorem eps_le_one (t : ℕ) : eps t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem scale_eps {k t u : ℕ} (h : k + u ≤ t) : (2 : ℝ) ^ k * eps t ≤ eps u :=
  scale_binary h

theorem eps_succ (t : ℕ) : eps (t + 1) = eps t / 2 := by
  rw [eps, eps, pow_succ]
  ring

theorem eps_exp (t : ℕ) : eps t = exp (-((t : ℝ) * log 2)) := by
  rw [eps, exp_neg, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2), one_div, inv_pow]

theorem count_bound (hm : N + 1 ≤ 2 ^ (2 * b)) : (N : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * b) := by
  exact_mod_cast hm

/-! ## Exact nodes -/

def sigma (N b : ℕ) (i : Index N) : ℝ := rate N b i

def exactNode (N b : ℕ) (i : Index N) : ℝ := exp (-π * sigma N b i ^ 2)

theorem sigma_eq (b : ℕ) (i : Index N) :
    sigma N b i = (start b : ℝ) + (i.val : ℝ) / (start b * ((N : ℝ) + 1)) := by
  unfold sigma rate
  push_cast
  rfl

theorem start_one (b : ℕ) : (1 : ℝ) ≤ start b := by exact_mod_cast start_pos b

theorem start_le_sigma (b : ℕ) (i : Index N) : (start b : ℝ) ≤ sigma N b i := by
  rw [sigma_eq]
  exact le_add_of_nonneg_right (by positivity)

theorem sigma_sq_le (b : ℕ) (i : Index N) :
    sigma N b i ^ 2 ≤ (start b : ℝ) ^ 2 + 3 := by
  let L : ℝ := start b
  let u := (i.val : ℝ) / (L * ((N : ℝ) + 1))
  have hL : 1 ≤ L := start_one b
  have hL₀ : 0 < L := by linarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hLu : L * u ≤ 1 := by
    unfold u
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le) hL₀.le
  have hu' : u ≤ 1 := (le_mul_of_one_le_left hu hL).trans hLu
  rw [sigma_eq]
  change (L + u) ^ 2 ≤ L ^ 2 + 3
  nlinarith only [hLu, mul_le_mul_of_nonneg_left hu' hu, hu']

theorem sigma_bounds (hb : 4 ≤ b) (i : Index N) :
    7 * (b : ℝ) ≤ sigma N b i ^ 2 ∧ sigma N b i ^ 2 ≤ 11 * (b : ℝ) := by
  obtain ⟨hl, hu⟩ := start_bounds hb
  exact ⟨le_trans (by exact_mod_cast hl)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (start_le_sigma b i) 2),
    (sigma_sq_le b i).trans (by exact_mod_cast hu)⟩

theorem node_bounds (hb : 4 ≤ b) (i : Index N) :
    eps (55 * b) < exactNode N b i ∧ exactNode N b i < eps (28 * b) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  obtain ⟨hl, hu⟩ := sigma_bounds hb i
  have hpos : 0 < sigma N b i ^ 2 := lt_of_lt_of_le (by positivity) hl
  have hπ₀ : 4 * log 2 < π := by linarith only [pi_gt_three, log_two_lt_d9]
  have hπ₁ : π < 5 * log 2 := by linarith only [pi_lt_d2, log_two_gt_d9]
  have hlog : 0 < log 2 := log_pos (by norm_num)
  rw [exactNode, eps_exp, eps_exp, exp_lt_exp, exp_lt_exp]
  push_cast
  constructor
  · linarith only [mul_lt_mul_of_pos_right hπ₁ hpos, mul_le_mul_of_nonneg_right hu hlog.le]
  · linarith only [mul_lt_mul_of_pos_right hπ₀ hpos, mul_le_mul_of_nonneg_right hl hlog.le]

/-- The exponent increment is uniform over every ordered pair of distinct
indices. -/
theorem exponent_gap (b : ℕ) {i j : Index N} (hij : i < j) :
    1 / ((N : ℝ) + 1) < π * (sigma N b j ^ 2 - sigma N b i ^ 2) := by
  have hi : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have hL : 0 < (start b : ℝ) := by exact_mod_cast start_pos b
  have hh : 1 / ((start b : ℝ) * (N + 1)) ≤ sigma N b j - sigma N b i := by
    rw [sigma_eq, sigma_eq, add_sub_add_left_eq_sub, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [hi]) (by positivity)
  have hsum : (start b : ℝ) ≤ sigma N b j + sigma N b i :=
    (start_le_sigma b j).trans (le_add_of_nonneg_right (hL.le.trans (start_le_sigma b i)))
  have hs : 1 / ((N : ℝ) + 1) ≤ sigma N b j ^ 2 - sigma N b i ^ 2 := by
    rw [sq_sub_sq]
    refine le_trans ?_ (mul_le_mul hsum hh (by positivity) (by linarith only [hL, hsum]))
    exact le_of_eq (by field_simp)
  exact hs.trans_lt (lt_mul_of_one_lt_left ((by positivity : 0 < 1 / ((N : ℝ) + 1)).trans_le hs)
    (by linarith only [pi_gt_three]))

/-- Separation for every pair, stronger than the adjacent-node estimate. -/
theorem node_gap (hb : 4 ≤ b) {i j : Index N} (hij : i < j) :
    eps (55 * b) / ((N : ℝ) + 1) < exactNode N b i - exactNode N b j := by
  let d := π * (sigma N b j ^ 2 - sigma N b i ^ 2)
  have he : exp d * exactNode N b j = exactNode N b i := by
    unfold d exactNode
    rw [← exp_add]
    congr 1
    ring
  have hstep : 1 / ((N : ℝ) + 1) < d := exponent_gap b hij
  have hp : 0 < exactNode N b j := exp_pos _
  have ht := mul_le_mul_of_nonneg_right (add_one_le_exp d) hp.le
  rw [he] at ht
  calc
    _ < exactNode N b j / ((N : ℝ) + 1) :=
      div_lt_div_of_pos_right (node_bounds hb j).1 (by positivity)
    _ = (1 / ((N : ℝ) + 1)) * exactNode N b j := by ring
    _ < d * exactNode N b j := mul_lt_mul_of_pos_right hstep hp
    _ ≤ _ := by linarith only [ht]

theorem node_strictAnti (hb : 4 ≤ b) : StrictAnti (exactNode N b) := by
  intro i j hij
  have hgap := node_gap hb hij
  exact sub_pos.mp ((div_pos (eps_pos _) (by positivity)).trans hgap)


/-! ## Perturbed nodes and absolute weights -/

variable {x : Index N → ℝ}

/-- Tolerance for the supplied nodes. -/
def Nodes (b : ℕ) (x : Index N → ℝ) : Prop :=
  ∀ i, |exactNode N b i - x i| ≤ eps (precision N b)

/-- The spacing guaranteed after both endpoints of a gap are perturbed. -/
def spacing (N b : ℕ) : ℝ := eps (55 * b + 1) / ((N : ℝ) + 1)

theorem spacing_pos (N b : ℕ) : 0 < spacing N b :=
  div_pos (eps_pos _) (by positivity)

theorem precision_min (hb : 4 ≤ b) : 57 * b + 2 ≤ precision N b := by
  have h : 58 * b ≤ precision N b := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

theorem tolerance_le (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b)) :
    2 * eps (precision N b) ≤ spacing N b := by
  rw [spacing, eps_succ, le_div_iff₀ (by positivity)]
  have h : ((N : ℝ) + 1) * eps (precision N b) ≤ eps (55 * b + 2) :=
    (mul_le_mul_of_nonneg_right (count_bound hm) (eps_pos _).le).trans
      (scale_eps (by have := precision_min (N := N) hb; omega))
  rw [show 55 * b + 2 = (55 * b + 1) + 1 by omega, eps_succ, eps_succ] at h
  linarith only [h]

theorem exactNode_mem (hb : 4 ≤ b) (i : Index N) :
    exactNode N b i ∈ Set.Icc (0 : ℝ) (rho b) :=
  ⟨(exp_pos _).le, (node_bounds hb i).2.le.trans (eps_mono (by omega : 27 * b ≤ 28 * b))⟩

theorem Nodes.mem (hx : Nodes b x) (hb : 4 ≤ b) (i : Index N) :
    x i ∈ Set.Ioo (0 : ℝ) (rho b) := by
  have h₀ := precision_min (N := N) hb
  have h₁ : eps (precision N b) ≤ eps (55 * b) := eps_mono (by omega)
  have h₂ : eps (precision N b) ≤ eps (28 * b) := eps_mono (by omega)
  have h₃ : 2 * eps (28 * b) ≤ rho b := by
    simpa only [pow_one, rho] using scale_eps (by omega : 1 + 27 * b ≤ 28 * b)
  obtain ⟨hl, hu⟩ := node_bounds hb i
  obtain ⟨hneg, hpos⟩ := abs_le.mp (hx i)
  constructor <;> linarith only [hl, hu, hneg, hpos, h₁, h₂, h₃]

theorem Nodes.gap (hx : Nodes b x) (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b))
    {i j : Index N} (hij : i < j) : spacing N b ≤ x i - x j := by
  have he : 2 * spacing N b = eps (55 * b) / ((N : ℝ) + 1) := by
    rw [spacing, eps_succ]
    ring
  have ht := tolerance_le hb hm
  have hg := node_gap hb hij
  linarith only [he, ht, hg, (abs_le.mp (hx i)).2, (abs_le.mp (hx j)).1]

theorem Nodes.separated (hx : Nodes b x) (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b)) :
    Separated x (4 * spacing N b) where
  pos := mul_pos (by norm_num) (spacing_pos _ _)
  mem i := ⟨(hx.mem hb i).1, (hx.mem hb i).2.trans_le (eps_le_one _)⟩
  gap {i j} hij := by
    rw [show 4 * spacing N b / 4 = spacing N b by ring]
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hx.gap hb hm h).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (hx.gap hb hm h).trans (le_abs_self _)

theorem amplification_eq (N b : ℕ) :
    amplification N (4 * spacing N b) =
      ((N : ℝ) + 1) * (2 ^ (55 * b + 1) * ((N : ℝ) + 1)) ^ N := by
  have he : 4 / (4 * spacing N b) = 2 ^ (55 * b + 1) * ((N : ℝ) + 1) := by
    rw [spacing, eps, one_div, inv_pow]
    field_simp
  rw [amplification, he]

theorem amplification_le (hm : N + 1 ≤ 2 ^ (2 * b)) :
    amplification N (4 * spacing N b) ≤ (2 : ℝ) ^ (2 * b + (57 * b + 1) * N) := by
  rw [amplification_eq]
  have h := count_bound hm
  refine (mul_le_mul h (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ) ^ (55 * b + 1))) N)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add, show 55 * b + 1 + 2 * b = 57 * b + 1 by omega, ← pow_mul, ← pow_add]

theorem Nodes.weight_sum (hx : Nodes b x) (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b)) :
    ∑ i, |weight x i| ≤ (2 : ℝ) ^ (2 * b + (57 * b + 1) * N) :=
  (hx.separated hb hm).sum_weight_le.trans (amplification_le hm)


/-! ## Interpolation tail -/

/-- The two counting bounds needed for the complex shell coefficients. -/
structure ShellBound (N b : ℕ) (a : ℕ → ℂ) : Prop where
  head : ∑ s ∈ range (N + 1), ‖a s‖ ≤ (2 : ℝ) ^ (2 * b)
  tail : ∀ r : ℕ, 0 < r → ‖a (N + r)‖ ≤ (2 : ℝ) ^ (2 * b + b * r)

variable {a : ℕ → ℂ} {v : Index N → ℂ}

/-- Tolerance for the sampled values at the true nodes. -/
def Samples (b : ℕ) (a : ℕ → ℂ) (v : Index N → ℂ) : Prop :=
  ∀ i, ‖v i - series a (exactNode N b i)‖ ≤ eps (precision N b)

theorem ShellBound.factored (ha : ShellBound N b a) (r : ℕ) (hr : 0 < r) :
    ‖a (N + r)‖ ≤ (2 : ℝ) ^ (2 * b) * (2 ^ b) ^ r := by
  rw [← pow_mul, ← pow_add]
  exact ha.tail r hr

/-- Combine the nodes before taking absolute values in each degree. -/
def ratio (N b : ℕ) : ℝ := ((N : ℝ) + 1) * rho b * 2 ^ b

theorem ratio_le (hm : N + 1 ≤ 2 ^ (2 * b)) : ratio N b ≤ eps (24 * b) := by
  unfold ratio rho
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (count_bound hm) (eps_pos _).le)
    (by positivity : 0 ≤ (2 : ℝ) ^ b)).trans ?_
  rw [mul_right_comm, ← pow_add]
  exact scale_eps (by omega)

theorem ratio_half (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b)) :
    ratio N b ≤ 1 / 2 :=
  (ratio_le hm).trans ((eps_mono (by omega : 1 ≤ 24 * b)).trans_eq (by rw [eps, pow_one]))

theorem tail_cost (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b)) :
    (2 : ℝ) ^ (2 * b) * ratio N b / (1 - ratio N b) < eps (21 * b) := by
  have hh := ratio_half hb hm
  have he := mul_le_mul_of_nonneg_left (ratio_le hm) (by positivity : 0 ≤ (2 : ℝ) ^ (2 * b))
  have h₀ : 0 < ratio N b := by unfold ratio rho eps; positivity
  refine lt_of_le_of_lt ?_ (eps_strict (by omega : 21 * b < 21 * b + 1))
  refine le_trans ?_ (scale_eps (by omega : 2 * b + 1 + (21 * b + 1) ≤ 24 * b))
  rw [pow_succ]
  have hden : 1 / 2 ≤ 1 - ratio N b := by linarith only [hh]
  refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden).trans ?_
  linarith only [he]

theorem ShellBound.absolute_tail (ha : ShellBound N b a) (hb : 4 ≤ b)
    (hm : N + 1 ≤ 2 ^ (2 * b)) (hx : Function.Injective x)
    (hu : ∀ i, x i ∈ Set.Icc (0 : ℝ) (rho b)) :
    Summable (fun r => ‖ShellMoment.tailTerm x a r‖) ∧
      (∑' r, ‖ShellMoment.tailTerm x a r‖) < eps (21 * b) := by
  have hs : ratio N b < 1 := (ratio_half hb hm).trans_lt (by norm_num)
  have ht := ShellMoment.tail_bound hx
    (fun i => ⟨(hu i).1, (hu i).2.trans (eps_le_one _)⟩)
    (ShellMoment.sum_nodes_le hu) (by positivity : 0 ≤ (2 : ℝ) ^ b) hs ha.factored
  exact ⟨ht.1, ht.2.trans_lt (tail_cost hb hm)⟩

theorem ShellBound.tail_error (ha : ShellBound N b a) (hb : 4 ≤ b)
    (hm : N + 1 ≤ 2 ^ (2 * b)) (hx : Function.Injective x)
    (hu : ∀ i, x i ∈ Set.Icc (0 : ℝ) (rho b)) :
    ‖estimate x (fun i => series a (x i)) - ∑ s ∈ range (N + 1), a s‖ <
      eps (21 * b) := by
  have hs : ratio N b < 1 := (ratio_half hb hm).trans_lt (by norm_num)
  exact (ShellMoment.series_error_le hx (eps_le_one _) hu (by positivity : 0 ≤ (2 : ℝ) ^ b)
    hs ha.factored).trans_lt (tail_cost hb hm)

/-! ## Moving the nodes and the sample values -/

theorem slope_cost (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b)) :
    N * (2 : ℝ) ^ (2 * b) + 2 * (N + 2) * ((2 : ℝ) ^ (2 * b) * 2 ^ b) ≤ 2 ^ (6 * b) := by
  have hm' := count_bound hm
  have h₁ : (N : ℝ) ≤ 2 ^ (2 * b) := by linarith
  have h₂ : (N : ℝ) + 2 ≤ 2 * 2 ^ (2 * b) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have h₃ : (2 : ℝ) ^ (4 * b) ≤ 2 ^ (5 * b) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (2 : ℝ) ^ (2 * b) * 2 ^ (2 * b) +
        2 * (2 * 2 ^ (2 * b)) * (2 ^ (2 * b) * 2 ^ b) := by
      gcongr
    _ = (2 : ℝ) ^ (4 * b) + 4 * 2 ^ (5 * b) := by
      rw [show 4 * b = 2 * b + 2 * b by omega, show 5 * b = 2 * b + (2 * b + b) by omega]
      simp only [pow_add]
      ring
    _ ≤ (2 : ℝ) ^ (5 * b + 3) := by
      rw [pow_add]
      linarith only [h₃, show 0 < (2 : ℝ) ^ (5 * b) by positivity]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

/-- A finite-difference estimate on the whole small interval suffices for
the node perturbation. -/
theorem ShellBound.lipschitz (ha : ShellBound N b a) (hb : 4 ≤ b)
    (hm : N + 1 ≤ 2 ^ (2 * b)) {u w : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) (rho b)) (hw : w ∈ Set.Icc (0 : ℝ) (rho b)) :
    ‖series a u - series a w‖ ≤ (2 : ℝ) ^ (6 * b) * |u - w| := by
  have hs : rho b * (2 : ℝ) ^ b ≤ 1 / 2 := by
    rw [mul_comm]
    exact (scale_eps (by omega : b + 1 ≤ 27 * b)).trans_eq (by rw [eps, pow_one])
  exact (ShellMoment.series_lipschitz
    ⟨hu.1, hu.2.trans (eps_le_one _)⟩ ⟨hw.1, hw.2.trans (eps_le_one _)⟩
    hu.2 hw.2 (by positivity) hs ha.head ha.factored).trans
    (mul_le_mul_of_nonneg_right (slope_cost hb hm) (abs_nonneg _))

theorem data_cost (hb : 4 ≤ b) (N : ℕ) :
    (2 : ℝ) ^ (2 * b + (57 * b + 1) * N) *
      ((1 + 2 ^ (6 * b)) * eps (precision N b)) < eps (48 * b) := by
  have he : 1 + (2 : ℝ) ^ (6 * b) ≤ 2 ^ (6 * b + 1) := by
    rw [pow_succ]
    linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 6 * b)]
  rw [← mul_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity)) (eps_pos _).le) ?_
  rw [← pow_add]
  refine (scale_eps (u := 48 * b + 1) ?_).trans_lt (eps_strict (by omega))
  unfold precision
  nlinarith only [hb, Nat.mul_le_mul_right N hb, Nat.zero_le N]

theorem data_error (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b))
    (ha : ShellBound N b a) (hx : Nodes b x) (hv : Samples b a v) :
    ‖estimate x v - estimate x (fun i => series a (x i))‖ < eps (48 * b) := by
  let E := (1 + (2 : ℝ) ^ (6 * b)) * eps (precision N b)
  have hE : 0 ≤ E := by unfold E; exact mul_nonneg (by positivity) (eps_pos _).le
  have h (i : Index N) : ‖v i - series a (x i)‖ ≤ E := by
    have hu := hx.mem hb i
    have hl := ha.lipschitz hb hm (exactNode_mem hb i) ⟨hu.1.le, hu.2.le⟩
    unfold E
    rw [one_add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (series a (exactNode N b i)) _).trans
      (add_le_add (hv i) (hl.trans (mul_le_mul_of_nonneg_left (hx i) (by positivity))))
  rw [estimate, estimate, ← sum_sub_distrib]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (hx.weight_sum hb hm) hE))) (data_cost hb N)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)


/-! ## Rounding the weights -/

theorem series_at_zero (a : ℕ → ℂ) : series a 0 = a 0 := by
  rw [series, tsum_eq_single 0]
  · simp
  · intro i hi
    simp [zero_pow hi]

theorem ShellBound.series_bound (ha : ShellBound N b a) (hb : 4 ≤ b)
    (hm : N + 1 ≤ 2 ^ (2 * b)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (rho b)) :
    ‖series a u‖ ≤ (2 : ℝ) ^ (2 * b + 1) := by
  have hl := ha.lipschitz hb hm hu ⟨le_rfl, (eps_pos _).le⟩
  rw [sub_zero, abs_of_nonneg hu.1, series_at_zero] at hl
  have h₀ : ‖a 0‖ ≤ (2 : ℝ) ^ (2 * b) :=
    (single_le_sum (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.succ_pos N))).trans ha.head
  have h₁ : ‖series a u - a 0‖ ≤ 1 := by
    refine hl.trans ((mul_le_mul_of_nonneg_left hu.2 (by positivity)).trans ?_)
    exact (scale_eps (by omega : 6 * b + 0 ≤ 27 * b)).trans (eps_le_one _)
  have h := norm_sub_le_norm_sub_add_norm_sub (series a u) (a 0) 0
  rw [sub_zero, sub_zero] at h
  rw [pow_succ]
  linarith only [h, h₀, h₁, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 2 * b)]

theorem Samples.norm_le (hv : Samples b a v) (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b))
    (ha : ShellBound N b a) (i : Index N) : ‖v i‖ ≤ (2 : ℝ) ^ (3 * b) := by
  have h := norm_sub_le_norm_sub_add_norm_sub (v i) (series a (exactNode N b i)) 0
  rw [sub_zero, sub_zero] at h
  refine h.trans ((add_le_add ((hv i).trans (eps_le_one _))
    (ha.series_bound hb hm (exactNode_mem hb i))).trans ?_)
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (by omega : 2 * b + 1 + 1 ≤ 3 * b))
  rw [pow_succ _ (2 * b + 1)]
  linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 2 * b + 1)]

/-- Linear combination with externally specified real weights. -/
def weighted (w : Index N → ℝ) (v : Index N → ℂ) : ℂ := ∑ i, v i * (w i : ℂ)

theorem weight_error (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b)) (ha : ShellBound N b a)
    (hv : Samples b a v) {w : Index N → ℝ}
    (hw : ∀ i, |w i - weight x i| ≤ eps (weightBits b)) :
    ‖weighted w v - estimate x v‖ ≤ eps (27 * b) := by
  rw [weighted, estimate, ← sum_sub_distrib]
  have he (i : Index N) : ‖v i * (w i : ℂ) - v i * ((weight x i : ℝ) : ℂ)‖ ≤
      2 ^ (3 * b) * eps (weightBits b) := by
    rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hv.norm_le hb hm ha i) (hw i) (abs_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun i _ => he i)).trans ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (count_bound hm)
    (by positivity : 0 ≤ (2 : ℝ) ^ (3 * b))) (eps_pos _).le).trans ?_
  rw [← pow_add, weightBits]
  exact scale_eps (by omega)

/-- The five errors have different origins. Only the data and node error
was multiplied by the sum of the absolute interpolation weights. -/
theorem combine_errors (hb : 4 ≤ b) {out sample approx exactData window target : ℂ}
    (hround : ‖out - sample‖ ≤ eps (24 * b))
    (hweight : ‖sample - approx‖ ≤ eps (27 * b))
    (hdata : ‖approx - exactData‖ < eps (48 * b))
    (htail : ‖exactData - window‖ < eps (21 * b))
    (hwindow : ‖window - target‖ ≤ eps (28 * b)) :
    ‖out - target‖ < eps (20 * b) := by
  have hcap := scale_eps (by omega : 4 + 20 * b ≤ 21 * b)
  have h₁ := norm_sub_le_norm_sub_add_norm_sub out sample target
  have h₂ := norm_sub_le_norm_sub_add_norm_sub sample approx target
  have h₃ := norm_sub_le_norm_sub_add_norm_sub approx exactData target
  have h₄ := norm_sub_le_norm_sub_add_norm_sub exactData window target
  linarith only [h₁, h₂, h₃, h₄, hround, hweight, hdata, htail, hwindow, hcap, eps_pos (21 * b),
    eps_mono (by omega : 21 * b ≤ 24 * b), eps_mono (by omega : 21 * b ≤ 27 * b),
    eps_mono (by omega : 21 * b ≤ 48 * b), eps_mono (by omega : 21 * b ≤ 28 * b)]

/-- The complete analytic estimate, allowing any weight and output
rounding schemes with the indicated absolute errors. -/
theorem final_error_lt (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b))
    (ha : ShellBound N b a) (hx : Nodes b x) (hv : Samples b a v) {w : Index N → ℝ}
    (hw : ∀ i, |w i - weight x i| ≤ eps (weightBits b)) {out target : ℂ}
    (hround : ‖out - weighted w v‖ ≤ eps (24 * b))
    (hwindow : ‖(∑ s ∈ range (N + 1), a s) - target‖ ≤ eps (28 * b)) :
    ‖out - target‖ < eps (20 * b) := by
  exact combine_errors hb hround (weight_error hb hm ha hv hw) (data_error hb hm ha hx hv)
    (ha.tail_error hb hm (hx.separated hb hm).injective
      (fun i => ⟨(hx.mem hb i).1.le, (hx.mem hb i).2.le⟩)) hwindow

end

/-! ## Integer numerators and rounded division -/

/-- Both the node and the complex sample use four guard bits. -/
def sampleBits (N b : ℕ) : ℕ := precision N b + 4

def scale (N b : ℕ) : ℤ := 2 ^ sampleBits N b

/-- Closest integer to a quotient with positive denominator. Halfway cases
are rounded towards positive infinity, including for negative numerators. -/
def roundedDiv (a d : ℤ) : ℤ := (2 * a + d) / (2 * d)

def roundRatio (a d : ℤ) : ℤ :=
  if d < 0 then roundedDiv (-a) (-d) else roundedDiv a d

def roundedShift (a : ℤ) : ℕ → ℤ
  | 0 => a
  | k + 1 => (a + 2 ^ k) / 2 ^ (k + 1)

/-- Product before omitting the factor belonging to an individual node. -/
def common (b : ℕ) (u : Index N → ℤ) : ℤ := ∏ i, (scale N b - u i)

def denominator (u : Index N → ℤ) (i : Index N) : ℤ :=
  ∏ j ∈ univ.erase i, (u i - u j)

def weightNumerators (b : ℕ) (u : Index N → ℤ) : Vector ℤ (N + 1) :=
  let P := common b u
  Vector.ofFn fun i =>
    roundRatio ((P / (scale N b - u i)) * 2 ^ weightBits b) (denominator u i)

/-- Two integer accumulators on a single denominator. -/
def accumulate (b : ℕ) (u : Index N → ℤ) (v : Index N → ℤ × ℤ) : ℤ × ℤ :=
  let w := weightNumerators b u
  ∑ i, let z := v i
       let c := w.get i
       (c * z.1, c * z.2)

def shift (N b : ℕ) : ℕ := sampleBits N b + weightBits b - outputBits b

def integerOutput (b : ℕ) (u : Index N → ℤ) (v : Index N → ℤ × ℤ) : ℤ × ℤ :=
  let p := accumulate b u v
  (roundedShift p.1 (shift N b), roundedShift p.2 (shift N b))

noncomputable section

def decode (t : ℕ) (a : ℤ) : ℝ := (a : ℝ) / 2 ^ t

def decodePair (t : ℕ) (a : ℤ × ℤ) : ℂ := ⟨decode t a.1, decode t a.2⟩

def nodeValues (b : ℕ) (u : Index N → ℤ) (i : Index N) : ℝ :=
  decode (sampleBits N b) (u i)

def sampleValues (b : ℕ) (v : Index N → ℤ × ℤ) (i : Index N) : ℂ :=
  decodePair (sampleBits N b) (v i)

def weightValues (b : ℕ) (u : Index N → ℤ) (i : Index N) : ℝ :=
  decode (weightBits b) ((weightNumerators b u).get i)

private theorem floor_ratio (a : ℤ) {d : ℤ} (hd : 0 < d) :
    ⌊(a : ℝ) / d⌋ = a / d := by
  have h := Rat.floor_cast (α := ℝ) ((a : ℚ) / (d.toNat : ℚ))
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.floor_intCast_div_natCast,
    ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hd.le] at h
  exact h

theorem roundedDiv_eq (a : ℤ) {d : ℤ} (hd : 0 < d) :
    roundedDiv a d = round ((a : ℝ) / d) := by
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  rw [roundedDiv, ← floor_ratio _ (show 0 < 2 * d by omega), round_eq]
  congr 1
  push_cast
  field_simp

theorem roundRatio_eq (a : ℤ) {d : ℤ} (hd : d ≠ 0) :
    roundRatio a d = round ((a : ℝ) / d) := by
  rw [roundRatio]
  split
  · rw [roundedDiv_eq _ (by omega : 0 < -d), Int.cast_neg, Int.cast_neg, neg_div_neg_eq]
  · exact roundedDiv_eq _ (by omega)

theorem roundedShift_eq (a : ℤ) (k : ℕ) :
    roundedShift a k = round ((a : ℝ) / 2 ^ k) := by
  cases k with
  | zero => simp [roundedShift]
  | succ k =>
    rw [roundedShift, ← floor_ratio _ (by positivity : (0 : ℤ) < 2 ^ (k + 1)), round_eq]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp

theorem decode_round (x : ℝ) (t : ℕ) :
    |decode t (round (x * 2 ^ t)) - x| ≤ eps t := by
  have hp : 0 < (2 : ℝ) ^ t := by positivity
  rw [decode, show (round (x * 2 ^ t) : ℝ) / 2 ^ t - x =
      ((round (x * 2 ^ t) : ℝ) - x * 2 ^ t) / 2 ^ t by
        rw [sub_div, mul_div_cancel_right₀ _ hp.ne'],
    abs_div, abs_of_pos hp, abs_sub_comm, eps, one_div, inv_pow, ← one_div]
  exact div_le_div_of_nonneg_right ((abs_sub_round _).trans (by norm_num)) hp.le

theorem decode_shift_error (a : ℤ) (k t : ℕ) :
    |decode t (roundedShift a k) - decode (k + t) a| ≤ eps t := by
  rw [roundedShift_eq]
  have h : (a : ℝ) / 2 ^ k = decode (k + t) a * 2 ^ t := by
    rw [decode, pow_add, div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity)]
  rw [h]
  exact decode_round _ _

variable {u : Index N → ℤ}

theorem scale_sub_ne_zero (hx : Nodes b (nodeValues b u)) (hb : 4 ≤ b) (i : Index N) :
    scale N b - u i ≠ 0 := by
  have h : nodeValues b u i < 1 := (hx.mem hb i).2.trans_le (eps_le_one _)
  intro he
  rw [nodeValues, decode, ← sub_eq_zero.mp he, scale, Int.cast_pow, Int.cast_ofNat,
    div_self (by positivity)] at h
  exact lt_irrefl _ h

theorem denominator_ne_zero (hx : Nodes b (nodeValues b u)) (hb : 4 ≤ b)
    (hm : N + 1 ≤ 2 ^ (2 * b)) (i : Index N) : denominator u i ≠ 0 := by
  unfold denominator
  refine prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun he => ?_
  have hij := (hx.separated hb hm).injective
    (show nodeValues b u i = nodeValues b u j by rw [nodeValues, nodeValues, he])
  exact (mem_erase.mp hj).1 hij.symm

theorem common_div (hx : Nodes b (nodeValues b u)) (hb : 4 ≤ b) (i : Index N) :
    common b u / (scale N b - u i) = ∏ j ∈ univ.erase i, (scale N b - u j) := by
  rw [common, ← mul_prod_erase _ _ (mem_univ i), Int.mul_ediv_cancel_left _ (scale_sub_ne_zero hx hb i)]

theorem weight_formula (hx : Nodes b (nodeValues b u)) (hb : 4 ≤ b) (i : Index N) :
    weight (nodeValues b u) i =
      ((common b u / (scale N b - u i) : ℤ) : ℝ) / denominator u i := by
  rw [common_div hx hb i, denominator, Int.cast_prod, Int.cast_prod,
    ← prod_div_distrib, weight]
  apply prod_congr rfl
  intro j _
  have hq : (2 : ℝ) ^ sampleBits N b ≠ 0 := by positivity
  simp only [nodeValues, decode, one_sub_div hq, div_sub_div_same,
    div_div_div_cancel_right₀ hq, Int.cast_sub, scale, Int.cast_pow, Int.cast_ofNat]

theorem weightNumerators_eq (hx : Nodes b (nodeValues b u)) (hb : 4 ≤ b)
    (hm : N + 1 ≤ 2 ^ (2 * b)) (i : Index N) :
    (weightNumerators b u).get i = round (weight (nodeValues b u) i * 2 ^ weightBits b) := by
  simp only [weightNumerators, Vector.get_ofFn, roundRatio_eq _ (denominator_ne_zero hx hb hm i),
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat, weight_formula hx hb i, div_mul_eq_mul_div]

theorem weightValues_error (hx : Nodes b (nodeValues b u)) (hb : 4 ≤ b)
    (hm : N + 1 ≤ 2 ^ (2 * b)) (i : Index N) :
    |weightValues b u i - weight (nodeValues b u) i| ≤ eps (weightBits b) := by
  rw [weightValues, weightNumerators_eq hx hb hm]
  exact decode_round _ _


private theorem eps_mul_pow {t s : ℕ} (h : t ≤ s) :
    eps t * (2 : ℝ) ^ s = 2 ^ (s - t) := by
  rw [eps, one_div, inv_pow]
  conv_lhs => rhs; rw [← Nat.add_sub_of_le h, pow_add]
  rw [inv_mul_cancel_left₀ (by positivity)]

/-- The integer range and gap tests used before computing the weights hold
for every node and every ordered pair. -/
theorem integer_guards (hx : Nodes b (nodeValues b u)) (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b)) :
    (∀ i, 0 < u i ∧ u i < 2 ^ (sampleBits N b - 27 * b)) ∧
    ∀ i j, i < j → 2 ^ (sampleBits N b - 55 * b - 1) ≤ (u i - u j) * ((N : ℤ) + 1) := by
  have ht := precision_min (N := N) hb
  have ht' : 57 * b + 2 ≤ sampleBits N b := ht.trans (Nat.le_add_right _ _)
  constructor
  · intro i
    obtain ⟨hl, hu⟩ := hx.mem hb i
    rw [nodeValues, decode, lt_div_iff₀ (by positivity), zero_mul] at hl
    rw [nodeValues, decode, div_lt_iff₀ (by positivity), rho,
      eps_mul_pow (by omega : 27 * b ≤ sampleBits N b)] at hu
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  · intro i j hij
    have h := hx.gap hb hm hij
    rw [spacing, nodeValues, nodeValues, decode, decode, div_sub_div_same,
      div_le_div_iff₀ (by positivity) (by positivity),
      eps_mul_pow (by omega : 55 * b + 1 ≤ sampleBits N b)] at h
    rw [Nat.sub_sub]
    exact_mod_cast h

private theorem decode_sum_mul (s t : ℕ) (w v : Index N → ℤ) :
    decode (s + t) (∑ i, w i * v i) = ∑ i, decode s (v i) * decode t (w i) := by
  rw [decode, Int.cast_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, mul_comm, pow_add, decode, decode, div_mul_div_comm]

theorem accumulate_eq (b : ℕ) (u : Index N → ℤ) (v : Index N → ℤ × ℤ) :
    decodePair (sampleBits N b + weightBits b) (accumulate b u v) =
      weighted (weightValues b u) (sampleValues b v) := by
  apply Complex.ext
  · simp only [decodePair, accumulate, Prod.fst_sum, weighted, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, sampleValues, weightValues]
    exact decode_sum_mul _ _ _ (fun i => (v i).1)
  · simp only [decodePair, accumulate, Prod.snd_sum, weighted, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, sampleValues, weightValues]
    exact decode_sum_mul _ _ _ (fun i => (v i).2)

theorem shift_eq (N b : ℕ) : shift N b + outputBits b = sampleBits N b + weightBits b := by
  apply Nat.sub_add_cancel
  unfold sampleBits outputBits weightBits
  omega

theorem integer_rounding_error (b : ℕ) (u : Index N → ℤ) (v : Index N → ℤ × ℤ) :
    ‖decodePair (outputBits b) (integerOutput b u v) -
      weighted (weightValues b u) (sampleValues b v)‖ ≤ eps (24 * b) := by
  rw [← accumulate_eq, ← shift_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  refine (add_le_add (decode_shift_error (accumulate b u v).1 (shift N b) (outputBits b))
    (decode_shift_error (accumulate b u v).2 (shift N b) (outputBits b))).trans ?_
  rw [outputBits, show 24 * b + 2 = 24 * b + 1 + 1 by omega, eps_succ, eps_succ]
  linarith only [eps_pos (24 * b)]

/-- The executable integer interpolation has the target accuracy given the
two coefficient bounds, the node and sample tolerances and the window error. -/
theorem integerOutput_error_lt {a : ℕ → ℂ} {v : Index N → ℤ × ℤ} {target : ℂ}
    (hb : 4 ≤ b) (hm : N + 1 ≤ 2 ^ (2 * b)) (ha : ShellBound N b a)
    (hx : Nodes b (nodeValues b u)) (hv : Samples b a (sampleValues b v))
    (hwindow : ‖(∑ s ∈ range (N + 1), a s) - target‖ ≤ eps (28 * b)) :
    ‖decodePair (outputBits b) (integerOutput b u v) - target‖ < eps (20 * b) :=
  final_error_lt hb hm ha hx hv (weightValues_error hx hb hm)
    (integer_rounding_error b u v) hwindow

end
end DLog.LinearShell
