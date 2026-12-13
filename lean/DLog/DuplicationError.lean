import Mathlib

/-!
# Error propagation through a duplication identity

A node carries a real normalizing mass and a complex sum. The two quadratic
right-hand sides are evaluated by exact multiply-adds on approximate data.
Only a square root and a final complex quotient require additional rounding.
-/

namespace DLog.DuplicationError

open Finset Real

noncomputable section

variable {N : ℕ} {U E M M' A' y : ℝ} {Z Z' B' : ℂ}

section Weighted

variable {K : Type*} [NormedField K]

/-- Expand the error in the weight first. This only needs the approximate
weight to have norm at most one. -/
theorem term_error {w w' x x' y y' : K} (hU : 1 ≤ U) (hE : E ≤ 1)
    (hw : ‖w'‖ ≤ 1) (hx : ‖x‖ ≤ U) (hy : ‖y‖ ≤ U)
    (ew : ‖w - w'‖ ≤ E) (ex : ‖x - x'‖ ≤ E) (ey : ‖y - y'‖ ≤ E) :
    ‖w * x * y - w' * x' * y'‖ ≤ 4 * U ^ 2 * E := by
  have hu : 0 ≤ U := zero_le_one.trans hU
  have he : 0 ≤ E := (norm_nonneg _).trans ew
  have hx' : ‖x'‖ ≤ 2 * U := by
    have h := norm_sub_le_norm_sub_add_norm_sub x' x 0
    rw [sub_zero, sub_zero, norm_sub_rev x' x] at h
    linarith only [h, ex, hx, hE, hU]
  rw [show w * x * y - w' * x' * y' =
    (w - w') * x * y + w' * (x - x') * y + w' * x' * (y - y') by ring]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_mul]
  calc
    _ ≤ E * U * U + 1 * E * U + 1 * (2 * U) * E := by gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hU (mul_nonneg hu he)]

/-- Exact finite accumulation introduces just the sum of the local errors. -/
theorem sum_error {w w' x x' y y' : Fin N → K} (hU : 1 ≤ U) (hE : E ≤ 1)
    (hw : ∀ i, ‖w' i‖ ≤ 1) (hx : ∀ i, ‖x i‖ ≤ U) (hy : ∀ i, ‖y i‖ ≤ U)
    (ew : ∀ i, ‖w i - w' i‖ ≤ E) (ex : ∀ i, ‖x i - x' i‖ ≤ E)
    (ey : ∀ i, ‖y i - y' i‖ ≤ E) :
    ‖(∑ i, w i * x i * y i) - ∑ i, w' i * x' i * y' i‖ ≤ 4 * N * U ^ 2 * E := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin N, 4 * U ^ 2 * E :=
      sum_le_sum fun i _ => term_error hU hE (hw i) (hx i) (hy i) (ew i) (ex i) (ey i)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Weighted

/-- Project a real approximation into the known range of the true mass. -/
def clip (U y : ℝ) : ℝ := max 1 (min U y)

theorem clip_mem (hU : 1 ≤ U) (y : ℝ) : clip U y ∈ Set.Icc 1 U :=
  ⟨le_max_left _ _, max_le hU (min_le_left _ _)⟩

theorem clip_error (hM : M ∈ Set.Icc 1 U) (y : ℝ) :
    |M - clip U y| ≤ |M - y| := by
  rcases le_total y 1 with h | h
  · rw [clip, max_eq_left ((min_le_right _ _).trans h),
      abs_of_nonneg (sub_nonneg.mpr hM.1), abs_of_nonneg (sub_nonneg.mpr (h.trans hM.1))]
    exact sub_le_sub_left h M
  · rw [clip, max_eq_right (le_min (hM.1.trans hM.2) h)]
    rcases le_total y U with hy | hy
    · rw [min_eq_right hy]
    · rw [min_eq_left hy, abs_of_nonpos (sub_nonpos.mpr hM.2),
        abs_of_nonpos (sub_nonpos.mpr (hM.2.trans hy))]
      exact neg_le_neg (sub_le_sub_left hy M)

/-- The square-root error only needs the true root to be at least one.
The estimate extends to negative approximate inputs by the convention
`Real.sqrt x = 0` for `x ≤ 0`. -/
theorem root_error (hM : 1 ≤ M) (A' : ℝ) : |M - √A'| ≤ |M ^ 2 - A'| := by
  rcases le_total 0 A' with h | h
  · have hs : 1 ≤ M + √A' := le_add_of_le_of_nonneg hM (sqrt_nonneg _)
    have he : M ^ 2 - A' = (M - √A') * (M + √A') := by
      rw [mul_comm (M - √A'), ← sq_sub_sq, sq_sqrt h]
    rw [he, abs_mul, abs_of_nonneg (zero_le_one.trans hs)]
    exact le_mul_of_one_le_right (abs_nonneg _) hs
  · have hm : 0 ≤ M := zero_le_one.trans hM
    rw [sqrt_eq_zero_of_nonpos h, sub_zero, abs_of_nonneg hm,
      abs_of_nonneg (sub_nonneg.mpr (h.trans (sq_nonneg _)))]
    exact (le_self_pow₀ hM (by decide : (2 : ℕ) ≠ 0)).trans (by linarith only [h])

theorem clipped_root_error (hM : M ∈ Set.Icc 1 U) (hy : |y - √A'| ≤ E) :
    |M - clip U y| ≤ |M ^ 2 - A'| + E := by
  rw [abs_sub_comm] at hy
  exact (clip_error hM y).trans ((abs_sub_le M (√A') y).trans
    (add_le_add (root_error hM.1 A') hy))

/-- Compare numerators before dividing. In particular the contribution
of a perturbed denominator is proportional to the norm of the true sum. -/
theorem quotient_error (hM' : 1 ≤ M') (hz : ‖Z' - B' / (M' : ℂ)‖ ≤ E) :
    ‖Z - Z'‖ ≤ ‖(M : ℂ) * Z - B'‖ + |M - M'| * ‖Z‖ + E := by
  have hm := zero_lt_one.trans_le hM'
  have hn : (M' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hdiv : ‖Z - B' / (M' : ℂ)‖ ≤ ‖(M' : ℂ) * Z - B'‖ := by
    rw [norm_sub_rev, div_sub' hn, norm_div, norm_sub_rev B' _, Complex.norm_of_nonneg hm.le]
    exact div_le_self (norm_nonneg _) hM'
  have h := norm_sub_le_norm_sub_add_norm_sub ((M' : ℂ) * Z) ((M : ℂ) * Z) B'
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm, add_comm] at h
  rw [norm_sub_rev] at hz
  exact (norm_sub_le_norm_sub_add_norm_sub Z _ Z').trans (add_le_add (hdiv.trans h) hz)

/-- The mass identity with `M ≥ 1` already implies a nonempty index set. -/
theorem count_pos {a : Fin N → ℝ} (hM : 1 ≤ M) (ha : M ^ 2 = ∑ i, a i) : 0 < N := by
  by_contra! hn
  obtain rfl := Nat.eq_zero_of_le_zero hn
  have h : M ^ 2 = 0 := by simpa using ha
  exact (pow_pos (zero_lt_one.trans_le hM) 2).ne' h

/-- Error of both right-hand sides. Exact weights need no separate bound
when the approximate weights lie in the unit interval. -/
theorem quadratic_errors
    {w w' m₁ m₁' m₂ m₂' : Fin N → ℝ} {z₁ z₁' z₂ z₂' : Fin N → ℂ}
    (hU : 1 ≤ U) (hE : E ≤ 1)
    (hw : ∀ i, w' i ∈ Set.Icc (0 : ℝ) 1) (ew : ∀ i, |w i - w' i| ≤ E)
    (hm₁ : ∀ i, |m₁ i| ≤ U) (hm₂ : ∀ i, |m₂ i| ≤ U)
    (hz₁ : ∀ i, ‖z₁ i‖ ≤ U) (hz₂ : ∀ i, ‖z₂ i‖ ≤ U)
    (em₁ : ∀ i, |m₁ i - m₁' i| ≤ E) (em₂ : ∀ i, |m₂ i - m₂' i| ≤ E)
    (ez₁ : ∀ i, ‖z₁ i - z₁' i‖ ≤ E) (ez₂ : ∀ i, ‖z₂ i - z₂' i‖ ≤ E)
    (ha : M ^ 2 = ∑ i, w i * m₁ i * m₂ i)
    (hb : (M : ℂ) * Z = ∑ i, (w i : ℂ) * z₁ i * z₂ i)
    (ha' : A' = ∑ i, w' i * m₁' i * m₂' i)
    (hb' : B' = ∑ i, (w' i : ℂ) * z₁' i * z₂' i) :
    |M ^ 2 - A'| ≤ 4 * N * U ^ 2 * E ∧
      ‖(M : ℂ) * Z - B'‖ ≤ 4 * N * U ^ 2 * E := by
  rw [ha, hb, ha', hb']
  have hw' (i) : |w' i| ≤ 1 := (abs_of_nonneg (hw i).1).trans_le (hw i).2
  constructor
  · rw [← Real.norm_eq_abs]
    apply sum_error hU hE <;> simpa only [Real.norm_eq_abs]
  · refine sum_error hU hE ?_ hz₁ hz₂ ?_ ez₁ ez₂
    · intro i
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hw' i
    · intro i
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact ew i

/-- The separate error bounds are slightly sharper than the common budget.
The normalizer only needs to be at least one after rounding. -/
theorem normalize_errors (hN : 0 < N) (hU : 1 ≤ U) (he : 0 ≤ E) (hZ : ‖Z‖ ≤ U)
    (ha : |M ^ 2 - A'| ≤ 4 * N * U ^ 2 * E)
    (hb : ‖(M : ℂ) * Z - B'‖ ≤ 4 * N * U ^ 2 * E)
    (hM' : 1 ≤ M') (hm : |M - M'| ≤ |M ^ 2 - A'| + E)
    (hz : ‖Z' - B' / (M' : ℂ)‖ ≤ E) :
    |M - M'| ≤ 5 * N * U ^ 2 * E ∧ ‖Z - Z'‖ ≤ 10 * N * U ^ 3 * E := by
  have hn : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hu : 0 ≤ U := zero_le_one.trans hU
  have h₁ : E ≤ N * U ^ 2 * E :=
    le_mul_of_one_le_left he (one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ hU))
  have h₂ : N * U ^ 2 * E ≤ N * U ^ 3 * E := by gcongr; norm_num
  have h₃ : |M - M'| ≤ 5 * N * U ^ 2 * E := by linarith only [hm, ha, h₁]
  refine ⟨h₃, (quotient_error (M := M) hM' hz).trans ?_⟩
  have h₄ := mul_le_mul h₃ hZ (norm_nonneg _) (by positivity)
  linarith only [hb, h₁, h₂, h₄]

/-- The common error amplification factor for one step. -/
def gain (N : ℕ) (U : ℝ) : ℝ := 16 * N * U ^ 3

theorem gain_ge_one (hN : 0 < N) (hU : 1 ≤ U) : 1 ≤ gain N U :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr hN))
    (one_le_pow₀ hU)

/-- Pass from the two separate right-hand-side estimates to a common output
bound. If the rounded root already satisfies the lower bound, take `y = M'`
and use reflexivity for `hc`. Clipping is covered by `clip_error`. -/
theorem combined_error (hN : 0 < N) (hM : M ∈ Set.Icc 1 U) (hZ : ‖Z‖ ≤ U)
    (ha : |M ^ 2 - A'| ≤ 4 * N * U ^ 2 * E)
    (hb : ‖(M : ℂ) * Z - B'‖ ≤ 4 * N * U ^ 2 * E)
    (hy : |y - √A'| ≤ E) (hm : 1 ≤ M') (hc : |M - M'| ≤ |M - y|)
    (hz : ‖Z' - B' / (M' : ℂ)‖ ≤ E) :
    |M - M'| ≤ 16 * N * U ^ 3 * E ∧ ‖Z - Z'‖ ≤ 16 * N * U ^ 3 * E := by
  have hU := hM.1.trans hM.2
  have hu : 0 ≤ U := zero_le_one.trans hU
  have he := (abs_nonneg _).trans hy
  have hroot : |M - M'| ≤ |M ^ 2 - A'| + E := by
    rw [abs_sub_comm] at hy
    exact hc.trans ((abs_sub_le M (√A') y).trans (add_le_add (root_error hM.1 A') hy))
  obtain ⟨hu₁, hu₂⟩ := normalize_errors hN hU he hZ ha hb hm hroot hz
  constructor
  · exact hu₁.trans (by gcongr <;> norm_num)
  · exact hu₂.trans (by gcongr; norm_num)

/-- One duplication step. The computed totals are exact sums on the primed
inputs. The raw square root is rounded first and then clipped. Neither a
lower bound on the computed mass sum nor a nonempty-index hypothesis is
required. The error budget includes both output roundings. -/
theorem local_error
    {w w' m₁ m₁' m₂ m₂' : Fin N → ℝ} {z₁ z₁' z₂ z₂' : Fin N → ℂ}
    (hM : M ∈ Set.Icc 1 U) (hZ : ‖Z‖ ≤ U) (hE : E ≤ 1)
    (hw : ∀ i, w' i ∈ Set.Icc (0 : ℝ) 1) (ew : ∀ i, |w i - w' i| ≤ E)
    (hm₁ : ∀ i, |m₁ i| ≤ U) (hm₂ : ∀ i, |m₂ i| ≤ U)
    (hz₁ : ∀ i, ‖z₁ i‖ ≤ U) (hz₂ : ∀ i, ‖z₂ i‖ ≤ U)
    (em₁ : ∀ i, |m₁ i - m₁' i| ≤ E) (em₂ : ∀ i, |m₂ i - m₂' i| ≤ E)
    (ez₁ : ∀ i, ‖z₁ i - z₁' i‖ ≤ E) (ez₂ : ∀ i, ‖z₂ i - z₂' i‖ ≤ E)
    (ha : M ^ 2 = ∑ i, w i * m₁ i * m₂ i)
    (hb : (M : ℂ) * Z = ∑ i, (w i : ℂ) * z₁ i * z₂ i)
    (ha' : A' = ∑ i, w' i * m₁' i * m₂' i)
    (hb' : B' = ∑ i, (w' i : ℂ) * z₁' i * z₂' i)
    (hy : |y - √A'| ≤ E) (hc : M' = clip U y)
    (hz : ‖Z' - B' / (M' : ℂ)‖ ≤ E) :
    |M - M'| ≤ 16 * N * U ^ 3 * E ∧ ‖Z - Z'‖ ≤ 16 * N * U ^ 3 * E := by
  have hU := hM.1.trans hM.2
  have hn := count_pos hM.1 ha
  obtain ⟨hta, htb⟩ :=
    quadratic_errors hU hE hw ew hm₁ hm₂ hz₁ hz₂ em₁ em₂ ez₁ ez₂ ha hb ha' hb'
  subst M'
  exact combined_error hn hM hZ hta htb hy (clip_mem hU y).1 (clip_error hM y) hz

/-! ## Iterated duplication -/

/-- A family of nodes with exact and approximate data. The children of
different products can coincide. Depth zero labels the initial data, and
the number of terms can vary from one internal node to another. -/
structure Evaluation (ι : Type*) where
  depth : ι → ℕ
  count : ι → ℕ
  left : ∀ a, Fin (count a) → ι
  right : ∀ a, Fin (count a) → ι
  weight : ∀ a, Fin (count a) → ℝ
  weightApprox : ∀ a, Fin (count a) → ℝ
  mass : ι → ℝ
  value : ι → ℂ
  rootApprox : ι → ℝ
  massApprox : ι → ℝ
  valueApprox : ι → ℂ

namespace Evaluation

variable {ι : Type*} (T : Evaluation ι)

/-- The two computed sums use the same weights and pairs of children. -/
def computedMassSq (a : ι) : ℝ :=
  ∑ i, T.weightApprox a i * T.massApprox (T.left a i) * T.massApprox (T.right a i)

def computedProduct (a : ι) : ℂ :=
  ∑ i, (T.weightApprox a i : ℂ) * T.valueApprox (T.left a i) * T.valueApprox (T.right a i)

/-- Joint accuracy of a node at a specified absolute tolerance. -/
def Within (a : ι) (E : ℝ) : Prop :=
  |T.mass a - T.massApprox a| ≤ E ∧ ‖T.value a - T.valueApprox a‖ ≤ E

/-- Local assumptions for an internal node. Only elementary evaluation
and rounding errors are bounded here, with no assumption on child errors. -/
structure Step (N : ℕ) (U δ : ℝ) (a : ι) : Prop where
  count_le : T.count a ≤ N
  left_lt : ∀ i, T.depth (T.left a i) < T.depth a
  right_lt : ∀ i, T.depth (T.right a i) < T.depth a
  mass_eq : T.mass a ^ 2 = ∑ i, T.weight a i * T.mass (T.left a i) * T.mass (T.right a i)
  product_eq : (T.mass a : ℂ) * T.value a =
    ∑ i, (T.weight a i : ℂ) * T.value (T.left a i) * T.value (T.right a i)
  weight_mem : ∀ i, T.weightApprox a i ∈ Set.Icc (0 : ℝ) 1
  weight_error : ∀ i, |T.weight a i - T.weightApprox a i| ≤ δ
  root_round : |T.rootApprox a - √(T.computedMassSq a)| ≤ δ
  mass_clip : T.massApprox a = clip U (T.rootApprox a)
  value_round : ‖T.valueApprox a - T.computedProduct a / (T.massApprox a : ℂ)‖ ≤ δ

/-- The same elementary tolerance `δ` is used at the leaves and at all
internal nodes, irrespective of depth. -/
structure Valid (N : ℕ) (U δ : ℝ) : Prop where
  mass_mem : ∀ a, T.mass a ∈ Set.Icc 1 U
  value_le : ∀ a, ‖T.value a‖ ≤ U
  base : ∀ a, T.depth a = 0 → T.Within a δ
  step : ∀ a, 0 < T.depth a → T.Step N U δ a

variable {T} {a : ι} {δ : ℝ}

theorem Within.mono (h : T.Within a δ) (he : δ ≤ E) : T.Within a E :=
  ⟨h.1.trans he, h.2.trans he⟩

theorem Valid.mass_abs (h : T.Valid N U δ) (a : ι) : |T.mass a| ≤ U :=
  (abs_of_nonneg (zero_le_one.trans (h.mass_mem a).1)).trans_le (h.mass_mem a).2

theorem Valid.massApprox_nonneg (h : T.Valid N U δ) (hδ : δ ≤ 1) (a : ι) :
    0 ≤ T.massApprox a := by
  rcases Nat.eq_zero_or_pos (T.depth a) with hz | hz
  · have hd := (abs_sub_le_iff.mp (h.base a hz).1).1
    linarith only [hd, hδ, (h.mass_mem a).1]
  · rw [(h.step a hz).mass_clip]
    exact zero_le_one.trans (le_max_left _ _)

/-- In an iterated computation the mass bound at the leaves and the clipping
at internal nodes ensure that every square root has a nonnegative input. -/
theorem Valid.computedMassSq_nonneg (h : T.Valid N U δ) (hδ : δ ≤ 1)
    (ha : 0 < T.depth a) : 0 ≤ T.computedMassSq a :=
  sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg ((h.step a ha).weight_mem i).1 (h.massApprox_nonneg hδ _))
    (h.massApprox_nonneg hδ _)

theorem Valid.propagate (h : T.Valid N U δ) (ha : 0 < T.depth a)
    (he : δ ≤ E) (hE : E ≤ 1)
    (left : ∀ i, T.Within (T.left a i) E)
    (right : ∀ i, T.Within (T.right a i) E) :
    T.Within a (gain N U * E) := by
  have s := h.step a ha
  have hE₀ := ((abs_nonneg _).trans s.root_round).trans he
  have hU₀ := zero_le_one.trans (h.mass_mem a).1
  have hu := hU₀.trans (h.mass_mem a).2
  have hnode : T.Within a (16 * T.count a * U ^ 3 * E) := by
    exact local_error (w := T.weight a) (w' := T.weightApprox a)
      (m₁ := T.mass ∘ T.left a) (m₂ := T.mass ∘ T.right a)
      (z₁ := T.value ∘ T.left a) (z₂ := T.value ∘ T.right a)
      (m₁' := T.massApprox ∘ T.left a) (m₂' := T.massApprox ∘ T.right a)
      (z₁' := T.valueApprox ∘ T.left a) (z₂' := T.valueApprox ∘ T.right a)
      (h.mass_mem a) (h.value_le a) hE s.weight_mem (fun i => (s.weight_error i).trans he)
      (fun _ => h.mass_abs _) (fun _ => h.mass_abs _)
      (fun _ => h.value_le _) (fun _ => h.value_le _)
      (fun i => (left i).1) (fun i => (right i).1)
      (fun i => (left i).2) (fun i => (right i).2)
      s.mass_eq s.product_eq rfl rfl (s.root_round.trans he) s.mass_clip (s.value_round.trans he)
  refine hnode.mono ?_
  unfold gain
  gcongr
  exact s.count_le

/-- After at most `k` steps, both errors are at most `(16 N U³)^k δ`.
Only the bound at the last *input* level must be at most one. -/
theorem Valid.accumulated (h : T.Valid N U δ) (hn : 0 < N) (hu : 1 ≤ U) (hδ : 0 ≤ δ)
    (k : ℕ) (hsmall : gain N U ^ (k - 1) * δ ≤ 1) (a : ι) (ha : T.depth a ≤ k) :
    T.Within a (gain N U ^ k * δ) := by
  have hg := gain_ge_one hn hu
  induction k generalizing a with
  | zero =>
    rw [pow_zero, one_mul]
    exact h.base a (Nat.eq_zero_of_le_zero ha)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos (T.depth a) with hz | hz
    · exact (h.base a hz).mono (le_mul_of_one_le_left hδ (one_le_pow₀ hg))
    have hs : gain N U ^ k * δ ≤ 1 := hsmall
    have hs' : gain N U ^ (k - 1) * δ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg (Nat.sub_le _ _)) hδ).trans hs
    rw [pow_succ', mul_assoc]
    refine h.propagate hz (le_mul_of_one_le_left hδ (one_le_pow₀ hg)) hs ?_ ?_
    · exact fun i => ih hs' _ (Nat.le_of_lt_succ (((h.step a hz).left_lt i).trans_le ha))
    · exact fun i => ih hs' _ (Nat.le_of_lt_succ (((h.step a hz).right_lt i).trans_le ha))

end Evaluation

/-! ## Sufficient binary working precision -/

/-- If `N ≤ 2^a` and `U ≤ 2^b`, reserve `4 + a + 3b` bits per step. -/
def workingBits (a b k t : ℕ) : ℕ := (4 + a + 3 * b) * k + t

variable {a b k t : ℕ}

theorem gain_le_pow (hN : N ≤ 2 ^ a) (hu : 1 ≤ U) (hU : U ≤ 2 ^ b) :
    gain N U ≤ 2 ^ (4 + a + 3 * b) := by
  have hn : (N : ℝ) ≤ 2 ^ a := by exact_mod_cast hN
  have h₀ : 0 ≤ U := zero_le_one.trans hu
  calc
    gain N U ≤ 16 * (2 : ℝ) ^ a * (2 ^ b) ^ 3 := by unfold gain; gcongr
    _ = _ := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add, ← pow_add,
        Nat.mul_comm b 3]

theorem dyadic_budget (hN : N ≤ 2 ^ a) (hu : 1 ≤ U) (hU : U ≤ 2 ^ b) (k t : ℕ) :
    gain N U ^ k * (1 / 2 : ℝ) ^ workingBits a b k t ≤ (1 / 2 : ℝ) ^ t := by
  have hg : 0 ≤ gain N U := by
    have : 0 ≤ U := zero_le_one.trans hu
    unfold gain
    positivity
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg (gain_le_pow hN hu hU) k)
    (by positivity : (0 : ℝ) ≤ (1 / 2) ^ workingBits a b k t)).trans_eq ?_
  rw [← pow_mul, workingBits, pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]
  norm_num

/-- Accuracy at all nodes of depth at most `k`. The prescribed local
tolerance guarantees the small-error condition at every intermediate step. -/
theorem Evaluation.Valid.dyadic {ι : Type*} {T : Evaluation ι} {δ : ℝ}
    (h : T.Valid N U δ) (hn : 0 < N) (hN : N ≤ 2 ^ a) (hU : U ≤ 2 ^ b)
    (hδ : 0 ≤ δ) (hwork : δ ≤ (1 / 2 : ℝ) ^ workingBits a b k t)
    (x : ι) (hx : T.depth x ≤ k) : T.Within x ((1 / 2 : ℝ) ^ t) := by
  have hu := (h.mass_mem x).1.trans (h.mass_mem x).2
  have hg := gain_ge_one hn hu
  have hbudget : gain N U ^ k * δ ≤ (1 / 2 : ℝ) ^ t :=
    (mul_le_mul_of_nonneg_left hwork
      (pow_nonneg (zero_le_one.trans hg) _)).trans (dyadic_budget hN hu hU k t)
  have hs : gain N U ^ (k - 1) * δ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg (Nat.sub_le _ _)) hδ).trans
      (hbudget.trans ?_)
    exact pow_le_one₀ (by norm_num) (by norm_num)
  exact (h.accumulated hn hu hδ k hs x hx).mono hbudget

end
end DLog.DuplicationError
