import DLog.AnalyticSums
import DLog.Precision
import DLog.Constants
import DLog.PairProducts
import DLog.BallFourier

/-!
# Combining paired quadrature and the two extrapolations

For each window group, the quadrature representation and its error at
the positive damping nodes are explicit inputs. The inner samples have
real quadratic exponents. We extrapolate each term to the imaginary unit,
multiply by the exact coefficient and a rational approximation of the shared
power of `π⁻¹`, round each contribution and sum. The next extrapolation
recovers each undamped group before the final two rounds of accumulation.
-/

namespace DLog.PairCombine

open Finset Real DLog.Precision DLog.AnalyticSums DLog.CauchyInterpolation

variable {ι γ X : Type*} {m d b n L C : ℕ}

/-- A computable common factor. Extra precision compensates for taking
the `m`th power. This also works when there are no pairs. -/
def inversePiApprox (m t : ℕ) : ℚ :=
  (Constants.piApprox (Nat.clog 2 m + t))⁻¹ ^ m

noncomputable section

def inversePi (m : ℕ) : ℂ := ((π⁻¹ ^ m : ℝ) : ℂ)

theorem inversePi_norm (m : ℕ) : ‖inversePi m‖ ≤ 1 := by
  rw [inversePi, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [pi_gt_three]))

theorem inversePiApprox_error (m t : ℕ) :
    ‖inversePi m - (inversePiApprox m t : ℂ)‖ ≤ eps t := by
  let k := Nat.clog 2 m
  let a : ℝ := Constants.piApprox (k + t)
  have ha : |a - π| ≤ eps (k + t) := Constants.piApprox_error _
  have ha₁ : 1 ≤ a := by
    have hl := (abs_le.mp (ha.trans (eps_le_one _))).1
    linarith [pi_gt_three]
  have ha₀ : 0 < a := zero_lt_one.trans_le ha₁
  have hπ : 1 ≤ π := by linarith [pi_gt_three]
  have hinv : |π⁻¹ - a⁻¹| ≤ eps (k + t) := by
    rw [inv_sub_inv pi_pos.ne' ha₀.ne', abs_div, abs_of_pos (mul_pos pi_pos ha₀)]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hπ ha₁)).trans ha
  have hmax : max |π⁻¹| |a⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr pi_pos), abs_of_pos (inv_pos.mpr ha₀)]
    exact max_le (inv_le_one_of_one_le₀ hπ) (inv_le_one_of_one_le₀ ha₁)
  have hm : (m : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
  rw [inversePi, inversePiApprox, ← Complex.ofReal_ratCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, Rat.cast_pow, Rat.cast_inv]
  apply (abs_pow_sub_pow_le π⁻¹ a⁻¹ m).trans
  apply (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) hmax)).trans
  rw [mul_comm]
  exact (mul_le_mul hm hinv (abs_nonneg _) (by positivity)).trans_eq (scale_eps rfl)

/-! ## Inner error budget -/

private theorem twice_le {i j : ℕ} (h : j + 1 ≤ i) : 2 * eps i ≤ eps j := by
  simpa only [pow_one] using (scale_eps_le (i := 1) (j := i) (k := j) (by omega))

private theorem twice_lt {i j : ℕ} (h : j + 1 < i) : 2 * eps i < eps j :=
  (twice_le (i := i) (j := j + 1) (by omega)).trans_lt (eps_strict (by omega))

/-- The exact weighted sum has a single common multiplier. -/
def linearSum (s : Finset ι) (w f : ι → ℂ) (u : ℂ) : ℂ :=
  u * ∑ i ∈ s, w i * f i

/-- The rounded contributions share one dyadic denominator. -/
def accumulate (s : Finset ι) (w f : ι → ℂ) (u : ℂ) (C : ℕ) : ℂ :=
  ∑ i ∈ s, rounded (30 * C) (w i * (u * f i))

theorem common_factor_error {p q u v : ℂ} (hC : 20 * b + 2 ≤ C)
    (hu : ‖u‖ ≤ 1) (hv : ‖u - v‖ ≤ eps (30 * C))
    (hp : ‖p‖ ≤ 2 ^ (20 * b)) (hq : ‖p - q‖ ≤ eps (19 * C)) :
    ‖u * p - v * q‖ ≤ eps (18 * C) := by
  have hv' := approx_unit_le_two hu hv (eps_le_one _)
  rw [mul_comm u p, mul_comm v q]
  apply (mul_error hp hv' hq hv).trans
  have he : (2 : ℝ) ^ (20 * b) * eps (30 * C) ≤ eps (19 * C) :=
    scale_eps_le (by omega)
  have hs : (2 : ℝ) ^ 2 * eps (19 * C) ≤ eps (18 * C) :=
    scale_eps_le (by omega)
  linarith only [he, hs, eps_pos (19 * C)]

/-- The sum of absolute weights controls the propagated sample and
common-factor errors. The number of terms controls only rounding. -/
theorem accumulate_error (s : Finset ι) (w f g : ι → ℂ) {u v : ℂ}
    (hC : 20 * b + 2 ≤ C) (hu : ‖u‖ ≤ 1) (hv : ‖u - v‖ ≤ eps (30 * C))
    (hc : s.card ≤ 2 ^ (7 * C)) (hw : ∑ i ∈ s, ‖w i‖ ≤ 2 ^ (7 * C))
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 2 ^ (20 * b))
    (hg : ∀ i ∈ s, ‖f i - g i‖ ≤ eps (19 * C)) :
    ‖linearSum s w f u - accumulate s w g v C‖ < eps (10 * C) := by
  let a (i : ι) := w i * (v * g i)
  have h₁ : ‖linearSum s w f u - ∑ i ∈ s, a i‖ ≤ eps (11 * C) := by
    rw [linearSum, mul_sum, ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i ∈ s, ‖w i‖ * eps (18 * C) := by
        refine sum_le_sum fun i hi => ?_
        unfold a
        rw [mul_left_comm u, ← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left
          (common_factor_error hC hu hv (hf i hi) (hg i hi)) (norm_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right hw (eps_pos _).le).trans_eq (scale_eps (by omega))
  have h₂ : ‖(∑ i ∈ s, a i) - accumulate s w g v C‖ ≤ eps (22 * C) := by
    apply sum_error_le (n := 29 * C) s a (fun i => rounded (30 * C) (a i)) hc _ (by omega)
    exact fun i _ => (rounded_error (30 * C) (a i)).le.trans (twice_le (by omega))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ i ∈ s, a i) _).trans_lt
  apply (add_le_add h₁ (h₂.trans (eps_anti (show 11 * C ≤ 22 * C by omega)))).trans_lt
  rw [← two_mul]
  exact twice_lt (by omega)

/-- The sparse quadrature error and the evaluation error fit together
inside the accuracy required at each damping node. -/
theorem node_budget {z q y : ℂ} (hC : 8 ≤ C) (hs : ‖z - q‖ ≤ eps (C / 4))
    (he : ‖q - y‖ ≤ eps (10 * C)) : ‖z - y‖ ≤ eps (C / 8) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ q _).trans
  apply (add_le_add hs (he.trans (eps_anti (show C / 4 ≤ 10 * C by omega)))).trans
  rw [← two_mul]
  exact twice_le (by omega)

/-! ## Concrete sums and supplied quadrature data -/

abbrev DampingIndex (L : ℕ) := Fin (8192 * L + 1)
abbrev PhaseIndex (C : ℕ) := Fin (64 * C + 1)
abbrev Samples (ι : Type*) (L C : ℕ) := DampingIndex L → ι → PhaseIndex C → ℂ

/-- One group of window differences, including its external sign. -/
structure Window (d : ℕ) where
  width : Fin d → ℝ
  center : Fin d → ℝ
  fine : Fin d → Bool
  sign : ℂ

/-- The expansion at one damping node. The weights exclude the common
factor `π^(-m)`. The indexing allows repeated quadrature nodes. -/
structure Rule (ι : Type*) (d m : ℕ) where
  terms : Finset ι
  weight : ι → ℂ
  pair : ι → Pairs d m

def dampingPoint (j : DampingIndex L) : ℝ := realGrid (8192 * L) 2 (1 / 64) j
def phasePoint (k : PhaseIndex C) : ℝ := realGrid (64 * C) 0 (1 / 4) k

section Values

variable (S : Finset X) (χ : X → Lattice d → ℂ) (W : Window d)

/-- The undamped value of the group, before applying the external sign. -/
def undamped : ℂ :=
  ∑ x ∈ S, ∑' y, windowCoeff W.width W.center W.fine χ x y

def atDamping (j : DampingIndex L) : ℂ :=
  H S W.width W.center (windowCoeff W.width W.center W.fine χ)
    (grid (8192 * L) 2 (1 / 64) j)

/-- Each product needs the oscillatory value of `Ψ` at `I`. -/
def atImaginary (P : Pairs d m) (j : DampingIndex L) : ℂ :=
  Ψ S χ (P.diagonal W.width W.center (dampingPoint j)) (P.cross W.width W.center) Complex.I

/-- The available numerical samples have a real quadratic exponent. -/
def atReal (P : Pairs d m) (j : DampingIndex L) (k : PhaseIndex C) : ℂ :=
  ∑ x ∈ S, ∑' y, χ x y * (exp (-π *
    (P.diagonal W.width W.center (dampingPoint j) y -
      phasePoint k * P.cross W.width W.center y)) : ℂ)

/-- The exact sparse approximation at one damping node. -/
def sparseValue (Q : Rule ι d m) (j : DampingIndex L) : ℂ :=
  linearSum Q.terms Q.weight (fun i => atImaginary S χ W (Q.pair i) j) (inversePi m)

/-- The remaining structural inputs: group sizes, sign, the number and
mass of quadrature terms, and an error bound on the *exact* sparse rule.
They do not contain any interpolation, floating-point or rounding estimate. -/
structure Valid (Q : DampingIndex L → Rule ι d m) (n b C : ℕ) : Prop where
  sizes : Sizes S W.width n b
  sign_le : ‖W.sign‖ ≤ 1
  count : ∀ j, (Q j).terms.card ≤ 2 ^ (7 * C)
  mass : ∀ j, ∑ i ∈ (Q j).terms, ‖(Q j).weight i‖ ≤ 2 ^ (7 * C)
  sparse : ∀ j, ‖atDamping S χ W j - sparseValue S χ W (Q j) j‖ ≤ eps (C / 4)

/-- Only values at real nodes are needed from the lattice computation. -/
def Accurate (Q : DampingIndex L → Rule ι d m) (samples : Samples ι L C) : Prop :=
  ∀ j, ∀ i ∈ (Q j).terms, ∀ k,
    ‖atReal S χ W ((Q j).pair i) j k - samples j i k‖ ≤ eps (384 * C)

end Values

/-- First extrapolation, from a real grid to the imaginary unit. -/
def extrapolate (y : PhaseIndex C → ℂ) : ℂ :=
  interp (grid (64 * C) 0 (1 / 4)) y Complex.I

def estimateNode (Q : Rule ι d m) (u : ℂ) (y : ι → PhaseIndex C → ℂ) : ℂ :=
  accumulate Q.terms Q.weight (fun i => extrapolate (y i)) u C

/-- Second extrapolation, from positive damping to zero. -/
def estimateWindow (Q : DampingIndex L → Rule ι d m) (u : ℂ) (samples : Samples ι L C) : ℂ :=
  interp (grid (8192 * L) 2 (1 / 64))
    (fun j => estimateNode (Q j) u (samples j)) 0

/-- The sign is included before the contribution is rounded. -/
def roundedWindow (W : Window d) (Q : DampingIndex L → Rule ι d m) (u : ℂ)
    (samples : Samples ι L C) : ℂ :=
  rounded (100 * L) (W.sign * estimateWindow Q u samples)

section OneWindow

variable {S : Finset X} {χ : X → Lattice d → ℂ} {W : Window d}
  {Q : DampingIndex L → Rule ι d m} {samples : Samples ι L C} {u : ℂ}

theorem atImaginary_norm (h : Valid S χ W Q n b C)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) (j : DampingIndex L) (i : ι) :
    ‖atImaginary S χ W ((Q j).pair i) j‖ ≤ 2 ^ (20 * b) := by
  have hd := Ψ_pairs_disk h.sizes W.center ((Q j).pair i) hχ (damping_node_ge L j)
  exact hd.2 Complex.I (by simp [Metric.mem_closedBall])

/-- Every extrapolated term has the inner absolute error prescribed by
the complex interpolation theorem, starting with the real sums. -/
theorem extrapolate_error (h : Valid S χ W Q n b C)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) (hL : 0 < L) (hb : b ≤ L)
    (hC : C = 2 ^ 20 * L) (hs : Accurate S χ W Q samples)
    (j : DampingIndex L) {i : ι} (hi : i ∈ (Q j).terms) :
    ‖atImaginary S χ W ((Q j).pair i) j - extrapolate (samples j i)‖ < eps (19 * C) :=
  Ψ_real_samples_error h.sizes W.center ((Q j).pair i) hχ hL hb j hC (hs j i hi)

/-- Error relative to the *exact* weighted quadrature, including the
approximate inverse power of π and the per-term dyadic rounding. -/
theorem sparse_evaluation_error (h : Valid S χ W Q n b C)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) (hL : 0 < L) (hb : b ≤ L)
    (hC : C = 2 ^ 20 * L) (hu : ‖inversePi m - u‖ ≤ eps (30 * C))
    (hs : Accurate S χ W Q samples) (j : DampingIndex L) :
    ‖sparseValue S χ W (Q j) j - estimateNode (Q j) u (samples j)‖ < eps (10 * C) := by
  have hsize : 20 * b + 2 ≤ C := by rw [hC]; norm_num; omega
  exact accumulate_error _ _ _ _ hsize (inversePi_norm m) hu (h.count j) (h.mass j)
    (fun i _ => atImaginary_norm h hχ j i)
    (fun i hi => (extrapolate_error h hχ hL hb hC hs j hi).le)

theorem damping_sample_error (h : Valid S χ W Q n b C)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) (hL : 0 < L) (hb : b ≤ L)
    (hC : C = 2 ^ 20 * L) (hu : ‖inversePi m - u‖ ≤ eps (30 * C))
    (hs : Accurate S χ W Q samples) (j : DampingIndex L) :
    ‖atDamping S χ W j - estimateNode (Q j) u (samples j)‖ ≤ eps (C / 8) :=
  node_budget (by rw [hC]; norm_num; omega) (h.sparse j)
    (sparse_evaluation_error h hχ hL hb hC hu hs j).le

/-- Both extrapolations and the evaluation of every sparse rule, before
rounding this group's contribution. -/
theorem window_error (h : Valid S χ W Q n b C)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) (hL : 0 < L) (hb : b ≤ L)
    (hC : C = 2 ^ 20 * L) (hu : ‖inversePi m - u‖ ≤ eps (30 * C))
    (hs : Accurate S χ W Q samples) :
    ‖undamped S χ W - estimateWindow Q u samples‖ < eps (109 * L) := by
  apply H_error h.sizes W.center W.fine hχ hL hb
  intro j
  have he := damping_sample_error h hχ hL hb hC hu hs j
  rw [← hC]
  exact he

/-- A rounded signed group contribution has at least `98 L` good bits. -/
theorem rounded_window_error (h : Valid S χ W Q n b C)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) (hL : 0 < L) (hb : b ≤ L)
    (hC : C = 2 ^ 20 * L) (hu : ‖inversePi m - u‖ ≤ eps (30 * C))
    (hs : Accurate S χ W Q samples) :
    ‖W.sign * undamped S χ W - roundedWindow W Q u samples‖ ≤ eps (98 * L) := by
  have h₁ : ‖W.sign * undamped S χ W - W.sign * estimateWindow Q u samples‖ ≤
      eps (100 * L) := by
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.sign_le).trans
      ((window_error h hχ hL hb hC hu hs).le.trans (eps_anti (by omega)))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (W.sign * estimateWindow Q u samples) _).trans
  apply (add_le_add h₁ (rounded_error (100 * L) (W.sign * estimateWindow Q u samples)).le).trans
  have h₂ : (2 : ℝ) ^ 2 * eps (100 * L) ≤ eps (98 * L) := scale_eps_le (by omega)
  linarith only [h₂, eps_pos (100 * L)]

end OneWindow

/-! ## Groups and the final frequency -/

def exactWindows (S : Finset X) (χ : X → Lattice d → ℂ)
    (groups : Finset γ) (W : γ → Window d) : ℂ :=
  ∑ g ∈ groups, (W g).sign * undamped S χ (W g)

/-- Sum of signed window contributions after rounding each to `100 L` bits. -/
def combine (groups : Finset γ) (W : γ → Window d)
    (Q : γ → DampingIndex L → Rule ι d m) (u : ℂ)
    (samples : γ → Samples ι L C) : ℂ :=
  ∑ g ∈ groups, roundedWindow (W g) (Q g) u (samples g)

/-- The last rounding uses the same `24 b + 2` bits as the ball interpolation. -/
def frequency (b : ℕ) (groups : Finset γ) (W : γ → Window d)
    (Q : γ → DampingIndex L → Rule ι d m) (samples : γ → Samples ι L C) : ℂ :=
  rounded (24 * b + 2) (combine groups W Q (inversePiApprox m (30 * C) : ℂ) samples)

theorem frequency_budget {z a y : ℂ} (hb : 0 < b) (hL : b ≤ L)
    (hbox : ‖z - a‖ ≤ eps (26 * b)) (hgroup : ‖a - y‖ ≤ eps (95 * L)) :
    ‖rounded (24 * b + 2) y - z‖ < eps (20 * b) := by
  have hs : ‖z - y‖ ≤ eps (24 * b) + eps (24 * b) :=
    (norm_sub_le_norm_sub_add_norm_sub _ a _).trans
      (add_le_add (hbox.trans (eps_anti (by omega))) (hgroup.trans (eps_anti (by omega))))
  have hr := (rounded_error (24 * b + 2) y).le.trans
    (twice_le (show 24 * b + 1 ≤ 24 * b + 2 by omega))
  have h₄ : (2 : ℝ) ^ 2 * eps (24 * b) ≤ eps (20 * b) := scale_eps_le (by omega)
  rw [norm_sub_rev]
  apply (norm_sub_le_norm_sub_add_norm_sub z y _).trans_lt
  apply (add_le_add hs hr).trans_lt
  linarith only [h₄, eps_pos (24 * b)]

section Aggregate

variable {S : Finset X} {χ : X → Lattice d → ℂ} {W : γ → Window d}
  {groups : Finset γ} {Q : γ → DampingIndex L → Rule ι d m}
  {samples : γ → Samples ι L C}

/-- The common factor may be any approximation meeting the stated
tolerance. In particular one such rational approximation is given above. -/
theorem combine_error (h : ∀ g ∈ groups, Valid S χ (W g) (Q g) n b C)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) (hL : 0 < L) (hb : b ≤ L)
    (hC : C = 2 ^ 20 * L) {u : ℂ} (hu : ‖inversePi m - u‖ ≤ eps (30 * C))
    (hcount : groups.card ≤ 2 ^ (2 * L))
    (hs : ∀ g ∈ groups, Accurate S χ (W g) (Q g) (samples g)) :
    ‖exactWindows S χ groups W - combine groups W Q u samples‖ < eps (95 * L) := by
  have he : ‖exactWindows S χ groups W - combine groups W Q u samples‖ ≤ eps (96 * L) :=
    sum_error_le (n := 98 * L) groups _ _ hcount
      (fun g hg => rounded_window_error (h g hg) hχ hL hb hC hu (hs g hg)) (by omega)
  exact he.trans_lt (eps_strict (by omega))

/-- Positive-frequency correctness from the real quadratic samples,
the exact sparse-rule hypotheses, and the window replacement estimate. -/
theorem frequency_error (h : ∀ g ∈ groups, Valid S χ (W g) (Q g) n b C)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) (hb : 0 < b) (hL : b ≤ L)
    (hC : C = 2 ^ 20 * L) (hcount : groups.card ≤ 2 ^ (2 * L))
    (hs : ∀ g ∈ groups, Accurate S χ (W g) (Q g) (samples g))
    {z : ℂ} (hbox : ‖z - exactWindows S χ groups W‖ ≤ eps (26 * b)) :
    ‖frequency b groups W Q samples - z‖ < eps (20 * b) :=
  frequency_budget hb hL hbox
    (combine_error h hχ (hb.trans_le hL) hL hC (inversePiApprox_error _ _) hcount hs).le

end Aggregate

/-! ## Counts for the actual finite product indices -/

section Counts

open DLog.PairProducts (GroupIndex QuadIndex Index Node lam cutoff levels depth
  quadCount fixedCount retained precision nodeCount)

private theorem axis_count {l : ℕ} (hl : l ≤ 2 ^ b) :
    1 + 2 * levels b l ≤ PairProducts.m b ^ 2 := by
  let e := (Nat.clog 2 (PairProducts.m b) + 1) / 2
  have he : levels b l ≤ 1 + e + b := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul_left _ hl
  have hk : Nat.clog 2 (PairProducts.m b) ≤ PairProducts.m b :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hlev : levels b l ≤ PairProducts.m b := by
    unfold e at he
    unfold PairProducts.m at *
    omega
  have hm : 3 ≤ PairProducts.m b := by unfold PairProducts.m; omega
  nlinarith

/-- Actual coarse and detail choices, for any dimension and side lengths
individually bounded by `2^b`. -/
theorem group_count {length : Fin d → ℕ} (hl : ∀ i, length i ≤ 2 ^ b) :
    Fintype.card (GroupIndex b length) ≤ 2 ^ (2 * lam b d) := by
  rw [PairProducts.card_group, PairProducts.groupCount]
  calc
    _ ≤ (PairProducts.m b ^ 2) ^ d := by
      simpa only [card_univ, Fintype.card_fin] using
        prod_le_pow_card univ (fun i => 1 + 2 * levels b (length i)) (PairProducts.m b ^ 2)
          (fun i _ => axis_count (hl i))
    _ ≤ ((2 ^ Nat.clog 2 (PairProducts.m b)) ^ 2) ^ d :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _) _
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, lam]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith

private theorem levels_card (hd : d ≤ b) : (retained b d).card ≤ 2 ^ cutoff b d := by
  let k := Nat.clog 2 (PairProducts.m b)
  have hk : k ≤ PairProducts.m b := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hl : lam b d ≤ PairProducts.m b ^ 2 := by
    change b + d * k ≤ _
    apply (Nat.add_le_add_left (Nat.mul_le_mul hd hk) b).trans
    unfold PairProducts.m
    nlinarith
  have he : depth b d ≤ 20 + k * 2 := by
    apply Nat.clog_le_of_le_pow
    rw [cutoff, pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (hl.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _))
  apply (card_le_univ _).trans
  unfold Index
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  apply (Nat.pow_le_pow_left (show depth b d + 1 ≤ 2 ^ depth b d from Nat.lt_two_pow_self)
    (d / 2)).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul he (Nat.div_le_self d 2)).trans
  change (20 + k * 2) * d ≤ 2 ^ 20 * (b + d * k)
  nlinarith

private theorem block_bits (hd : d ≤ b) (k : Index b d) (hk : k ∈ retained b d) :
    5 * (∑ i, precision (k i)) ≤ 6 * cutoff b d := by
  have hs := PairProducts.precision_sum k hk
  have hL : d ≤ lam b d := hd.trans (Nat.le_add_right _ _)
  unfold cutoff at *
  norm_num at hs ⊢
  omega

private theorem node_count (j : ℕ) : nodeCount j ≤ 2 ^ (5 * precision j) := by
  have h : 64 ≤ precision j := Nat.le_mul_of_pos_right _ (by positivity)
  apply (PairProducts.node_le j).trans
  apply (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := precision j)).le).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Count all terms before cancellation, including all eight sign choices. -/
theorem quad_count (hd : d ≤ b) : Fintype.card (QuadIndex b d) ≤ 2 ^ (7 * cutoff b d) := by
  rw [PairProducts.card_quad, quadCount]
  have hf (k : Index b d) (hk : k ∈ retained b d) :
      fixedCount k ≤ 2 ^ (6 * cutoff b d) := by
    unfold fixedCount
    apply (prod_le_prod' (s := univ) (fun i _ => node_count (k i))).trans
    rw [prod_pow_eq_pow_sum, ← mul_sum]
    exact Nat.pow_le_pow_right (by decide) (block_bits hd k hk)
  apply (sum_le_card_nsmul _ _ _ hf).trans
  rw [smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (levels_card hd)).trans_eq
  rw [← pow_add, show cutoff b d + 6 * cutoff b d = 7 * cutoff b d by omega]

/-- It suffices to provide the absolute mass for each retained level
vector. No estimate on the sum over level vectors is assumed. -/
theorem quad_mass (hd : d ≤ b) (w : QuadIndex b d → ℂ)
    (h : ∀ k : ↥(retained b d), (∑ u, ‖w ⟨k, u⟩‖) ≤
      2 ^ (5 * ∑ i, precision (k.val i))) :
    (∑ t, ‖w t‖) ≤ 2 ^ (7 * cutoff b d) := by
  rw [Fintype.sum_sigma]
  have hk (k : ↥(retained b d)) (_ : k ∈ univ) :
      (∑ u, ‖w ⟨k, u⟩‖) ≤ 2 ^ (6 * cutoff b d) :=
    (h k).trans (pow_le_pow_right₀ (by norm_num) (block_bits hd k.val k.property))
  apply (sum_le_card_nsmul _ _ _ hk).trans
  rw [nsmul_eq_mul, card_univ, Fintype.card_coe]
  have hc : ((retained b d).card : ℝ) ≤ 2 ^ cutoff b d := by exact_mod_cast levels_card hd
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2 : ℝ) ^ (6 * cutoff b d))).trans_eq
  rw [← pow_add, show cutoff b d + 6 * cutoff b d = 7 * cutoff b d by omega]

/-- Local axis bounds `2^(5 m_j)` imply the full mass bound for products. -/
theorem product_mass (hd : d ≤ b) (w : QuadIndex b d → ℂ)
    (a : ∀ (k : ↥(retained b d)) (i : Fin (d / 2)), Node (k.val i) → ℂ)
    (hw : ∀ k u, w ⟨k, u⟩ = ∏ i, a k i (u i))
    (ha : ∀ k i, (∑ v, ‖a k i v‖) ≤ 2 ^ (5 * precision (k.val i))) :
    (∑ t, ‖w t‖) ≤ 2 ^ (7 * cutoff b d) := by
  apply quad_mass hd
  intro k
  simp_rw [hw, norm_prod]
  rw [← Fintype.prod_sum (fun i v => ‖a k i v‖)]
  apply (prod_le_prod (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
    (fun i _ => ha k i)).trans_eq
  rw [prod_pow_eq_pow_sum, ← mul_sum]

end Counts

/-! ## A positive-frequency task on the integer ball -/

open DLog.BallPhase (Task)
open DLog.PairProducts (GroupIndex QuadIndex lam cutoff)

def character (T : Task) (x : Lattice T.k) (y : Lattice T.d) : ℂ :=
  Complex.exp (2 * π * Complex.I * (BallPhase.turn T.A T.c x y : ℂ))

theorem character_norm (T : Task) (x : Lattice T.k) (y : Lattice T.d) :
    ‖character T x y‖ = 1 :=
  Exponentials.phase_norm _

theorem task_target (T : Task) :
    T.target = ∑ x ∈ IntegerBall.ball T.k T.N, ∑ y ∈ T.filterBox, character T x y := by
  rw [BallPhase.Task.target, BallPhase.Task.domain, sum_product]
  rfl

theorem task_group_count {T : Task} (ht : T.Valid) :
    Fintype.card (GroupIndex T.b T.L) ≤ 2 ^ (2 * lam T.b T.d) := by
  apply group_count
  intro i
  apply (single_le_prod' (f := T.L) (fun j _ => ht.lengths j) (mem_univ i)).trans
  rw [← T.volume]
  exact ht.box

/-- The actual group and product types of the paired algorithm. -/
structure TaskData (T : Task) where
  windows : GroupIndex T.b T.L → Window T.d
  rules : GroupIndex T.b T.L → DampingIndex (lam T.b T.d) →
    Rule (QuadIndex T.b T.d) T.d (T.d / 2)
  samples : GroupIndex T.b T.L → Samples (QuadIndex T.b T.d) (lam T.b T.d) (cutoff T.b T.d)

namespace TaskData

variable {T : Task} (D : TaskData T)

/-- Conditions for the exact quadrature representation and the numerical
real-node inputs. The cardinality bounds are consequences of the index types. -/
structure Conditions : Prop where
  dimensions : T.d ≤ T.b
  widths : ∀ g i, 0 < (D.windows g).width i ∧ (D.windows g).width i ≤ side T.b T.d
  signs : ∀ g, ‖(D.windows g).sign‖ ≤ 1
  mass : ∀ g j, ∑ i ∈ (D.rules g j).terms, ‖(D.rules g j).weight i‖ ≤
    2 ^ (7 * cutoff T.b T.d)
  sparse : ∀ g j, ‖atDamping (IntegerBall.ball T.k T.N) (character T) (D.windows g) j -
    sparseValue (IntegerBall.ball T.k T.N) (character T) (D.windows g) (D.rules g j) j‖ ≤
      eps (cutoff T.b T.d / 4)
  real_samples : ∀ g, Accurate (IntegerBall.ball T.k T.N) (character T)
    (D.windows g) (D.rules g) (D.samples g)
  windows_error : ‖T.target -
    exactWindows (IntegerBall.ball T.k T.N) (character T) univ D.windows‖ ≤ eps (26 * T.b)

theorem valid (ht : T.Valid) (h : D.Conditions) (g : GroupIndex T.b T.L) :
    Valid (IntegerBall.ball T.k T.N) (character T) (D.windows g) (D.rules g)
      T.b T.b (cutoff T.b T.d) where
  sizes := ⟨ht.lattice, h.dimensions, le_rfl, fun i => (h.widths g i).1,
    fun i => (h.widths g i).2⟩
  sign_le := h.signs g
  count _ := (card_le_univ _).trans (quad_count h.dimensions)
  mass := h.mass g
  sparse := h.sparse g

def estimate : ℂ := frequency T.b univ D.windows D.rules D.samples

/-- The positive sum for the task is accurate enough for Fourier recovery. -/
theorem error (ht : T.Valid) (h : D.Conditions) :
    ‖D.estimate - T.target‖ ≤ (1 / 2 : ℝ) ^ (20 * T.b) := by
  have hcard : (univ : Finset (GroupIndex T.b T.L)).card ≤ 2 ^ (2 * lam T.b T.d) := by
    rw [card_univ]
    exact task_group_count ht
  exact (frequency_error (fun g _ => D.valid ht h g) (fun x _ y => (character_norm T x y).le)
    ht.bits (Nat.le_add_right _ _) rfl hcard (fun g _ => h.real_samples g) h.windows_error).le

end TaskData

end

end DLog.PairCombine
