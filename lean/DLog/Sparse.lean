import Mathlib

/-!
# Sparse truncation of finite tensor products

Level costs are natural numbers. We use powers of `(1 / 2 : ℝ)` to express
negative binary exponents. No independence of the test phase is needed.
-/

namespace DLog.Sparse

open Finset

noncomputable section

/-- One level in each coordinate, including both the initial and final levels. -/
abbrev Index (D J : ℕ) := Fin D → Fin (J + 1)

/-- The initial approximation is free. Positive levels have dyadic costs. -/
def cost (m₀ j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ j * m₀

variable {D J m₀ b : ℕ}

/-- Total cost of the tensor indexed by `k`. -/
def totalCost (c : ℕ → ℕ) (k : Index D J) : ℕ := ∑ i, c (k i)

theorem cost_ge (hm : 2 ≤ m₀) (j : ℕ) : 2 * j ≤ cost m₀ j := by
  unfold cost
  split
  · subst j
    simp
  · rw [Nat.mul_comm 2 j]
    exact Nat.mul_le_mul (le_of_lt Nat.lt_two_pow_self) hm

theorem geometric_sum_le_two (J : ℕ) :
    ∑ j : Fin (J + 1), (1 / 2 : ℝ) ^ j.val ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ j),
      geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have h (x : ℝ) : (x - 1) / (1 / 2 - 1) = 2 - 2 * x := by norm_num; ring
  rw [h]
  exact sub_le_self _ (by positivity)

/-- Above budget `2 * t`, the total cost pays for `t` bits of decay and
at least one additional bit per unit of level in each coordinate. -/
theorem tail_exponent {c : ℕ → ℕ} (hc : ∀ j, 2 * j ≤ c j)
    {t : ℕ} (k : Index D J) (hk : 2 * t < totalCost c k) :
    t + ∑ i, (k i).val ≤ totalCost c k := by
  have h : 2 * ∑ i, (k i).val ≤ totalCost c k := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => hc _
  omega

/-- Finite sparse-grid tail bound for any level costs satisfying `2 * j ≤ c j`. -/
theorem tail_bound (J t : ℕ) {c : ℕ → ℕ} (hc : ∀ j, 2 * j ≤ c j)
    (L : Fin D → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (∑ k : Index D J with 2 * t < totalCost c k,
      ∏ i, (2 * L i) * (1 / 2 : ℝ) ^ c (k i)) ≤
    4 ^ D * (∏ i, L i) * (1 / 2 : ℝ) ^ t := by
  let g (i : Fin D) (j : Fin (J + 1)) := 2 * L i * (1 / 2 : ℝ) ^ j.val
  have hg : ∀ i j, 0 ≤ g i j := by
    intro i j
    unfold g
    have := hL i
    positivity
  have hsum (i : Fin D) : ∑ j, g i j ≤ 4 * L i := by
    unfold g
    rw [← mul_sum]
    have := mul_le_mul_of_nonneg_left (geometric_sum_le_two J)
      (show 0 ≤ 2 * L i by have := hL i; positivity)
    linarith
  calc
    _ ≤ ∑ k : Index D J with 2 * t < totalCost c k,
        (∏ i, g i (k i)) * (1 / 2 : ℝ) ^ t := by
      refine sum_le_sum fun k hk => ?_
      have he := tail_exponent hc k (mem_filter.mp hk).2
      unfold g
      rw [prod_mul_distrib,
        prod_mul_distrib (f := fun i => 2 * L i) (g := fun i => (1 / 2 : ℝ) ^ (k i).val),
        prod_pow_eq_pow_sum,
        prod_pow_eq_pow_sum, mul_assoc, ← pow_add, Nat.add_comm _ t]
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) he
      · exact prod_nonneg fun i _ => mul_nonneg (by norm_num) (hL i)
    _ ≤ ∑ k : Index D J, (∏ i, g i (k i)) * (1 / 2 : ℝ) ^ t := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => ?_
      exact mul_nonneg (prod_nonneg fun i _ => hg i _) (by positivity)
    _ = (∏ i, ∑ j, g i j) * (1 / 2 : ℝ) ^ t := by
      rw [← sum_mul, Fintype.prod_sum g]
    _ ≤ (∏ i, 4 * L i) * (1 / 2 : ℝ) ^ t := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact prod_le_prod (fun i _ => sum_nonneg fun j _ => hg i j) fun i _ => hsum i
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem dyadic_tail_bound (J b : ℕ) (hm : 2 ≤ m₀)
    (L : Fin D → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (∑ k : Index D J with 64 * b < totalCost (cost m₀) k,
      ∏ i, (2 * L i) * (1 / 2 : ℝ) ^ cost m₀ (k i)) ≤
    4 ^ D * (∏ i, L i) * (1 / 2 : ℝ) ^ (32 * b) := by
  simpa only [← Nat.mul_assoc, show 2 * 32 = (64 : ℕ) from rfl] using
    tail_bound J (32 * b) (cost_ge hm) L hL

section Discrete

variable {Y : Type*} [Fintype Y]

/-- Counting-measure ℓ¹ norm on a finite space. -/
def l1 (f : Y → ℂ) : ℝ := ∑ y, ‖f y‖

theorem l1_nonneg (f : Y → ℂ) : 0 ≤ l1 f :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem l1_sum_le {ι : Type*} (s : Finset ι) (f : ι → Y → ℂ) :
    l1 (fun y => ∑ i ∈ s, f i y) ≤ ∑ i ∈ s, l1 (f i) := by
  unfold l1
  rw [sum_comm (s := s)]
  exact sum_le_sum fun _ _ => norm_sum_le _ _

/-- A bounded test function can be an arbitrary joint phase on all coordinates. -/
theorem weighted_error_le (f g phase : Y → ℂ) (hp : ∀ y, ‖phase y‖ ≤ 1) :
    ‖(∑ y, phase y * f y) - ∑ y, phase y * g y‖ ≤ l1 (fun y => f y - g y) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hp y)

end Discrete

section Tensor

variable {X : Fin D → Type*} [∀ i, Fintype (X i)]

/-- Tensor of coordinate functions, evaluated pointwise on the product space. -/
def tensor (F : ∀ i, X i → ℂ) (x : ∀ i, X i) : ℂ := ∏ i, F i (x i)

theorem l1_tensor (F : ∀ i, X i → ℂ) :
    l1 (tensor F) = ∏ i, l1 (F i) := by
  unfold l1 tensor
  simp only [norm_prod]
  exact (Fintype.prod_sum (fun i y => ‖F i y‖)).symm

/-- A single multi-index term. -/
def term (Δ : ∀ i, Fin (J + 1) → X i → ℂ) (k : Index D J) : (∀ i, X i) → ℂ :=
  tensor (fun i => Δ i (k i))

/-- Only terms of cost at most `64 * b` are retained. -/
def sparseApprox (m₀ b : ℕ) (Δ : ∀ i, Fin (J + 1) → X i → ℂ)
    (x : ∀ i, X i) : ℂ :=
  ∑ k : Index D J with totalCost (cost m₀) k ≤ 64 * b, term Δ k x

omit [∀ i, Fintype (X i)] in
theorem tensor_sub_sparse (m₀ b : ℕ) (F : ∀ i, X i → ℂ)
    (Δ : ∀ i, Fin (J + 1) → X i → ℂ) (hF : ∀ i y, F i y = ∑ j, Δ i j y)
    (x : ∀ i, X i) :
    tensor F x - sparseApprox m₀ b Δ x =
      ∑ k : Index D J with 64 * b < totalCost (cost m₀) k, term Δ k x := by
  have he : tensor F x = ∑ k : Index D J, term Δ k x := by
    unfold tensor
    simp only [hF]
    exact Fintype.prod_sum (fun i j => Δ i j (x i))
  rw [he, sub_eq_iff_eq_add', sparseApprox]
  simpa only [not_le] using
    (sum_filter_add_sum_filter_not (univ : Finset (Index D J))
      (fun k => totalCost (cost m₀) k ≤ 64 * b) (fun k => term Δ k x)).symm

/-- Error on the full discrete box, assuming a decomposition and ℓ¹ bounds
on each coordinate. The coordinate spaces need not have the same size. -/
theorem sparse_l1_bound (b : ℕ) (hm : 2 ≤ m₀)
    (L : Fin D → ℝ) (hL : ∀ i, 0 ≤ L i)
    (F : ∀ i, X i → ℂ) (Δ : ∀ i, Fin (J + 1) → X i → ℂ)
    (hF : ∀ i y, F i y = ∑ j, Δ i j y)
    (hΔ : ∀ i j, l1 (Δ i j) ≤ 2 * L i * (1 / 2 : ℝ) ^ cost m₀ j) :
    l1 (fun x => tensor F x - sparseApprox m₀ b Δ x) ≤
      4 ^ D * (∏ i, L i) * (1 / 2 : ℝ) ^ (32 * b) := by
  simp only [tensor_sub_sparse m₀ b F Δ hF]
  refine (l1_sum_le _ (term Δ)).trans ?_
  refine le_trans ?_ (dyadic_tail_bound J b hm L hL)
  refine sum_le_sum fun k _ => ?_
  rw [term, l1_tensor]
  exact prod_le_prod (fun _ _ => l1_nonneg _) fun i _ => hΔ i _

/-- Uniform in all complex phases of modulus at most one. -/
theorem sparse_phase_bound (b : ℕ) (hm : 2 ≤ m₀)
    (L : Fin D → ℝ) (hL : ∀ i, 0 ≤ L i)
    (F : ∀ i, X i → ℂ) (Δ : ∀ i, Fin (J + 1) → X i → ℂ)
    (hF : ∀ i y, F i y = ∑ j, Δ i j y)
    (hΔ : ∀ i j, l1 (Δ i j) ≤ 2 * L i * (1 / 2 : ℝ) ^ cost m₀ j)
    (phase : (∀ i, X i) → ℂ) (hp : ∀ x, ‖phase x‖ ≤ 1) :
    ‖(∑ x, phase x * tensor F x) - ∑ x, phase x * sparseApprox m₀ b Δ x‖ ≤
      4 ^ D * (∏ i, L i) * (1 / 2 : ℝ) ^ (32 * b) :=
  (weighted_error_le _ _ phase hp).trans (sparse_l1_bound b hm L hL F Δ hF hΔ)

end Tensor

/-- A retained multi-index cannot use the exact correction, provided its
level has cost above the cutoff. -/
theorem retained_lt_last (hJ : 64 * b < cost m₀ J) (k : Index D J)
    (hk : totalCost (cost m₀) k ≤ 64 * b) (i : Fin D) : (k i).val < J := by
  have hi : cost m₀ (k i) ≤ totalCost (cost m₀) k :=
    single_le_sum (f := fun r => cost m₀ (k r)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hj : (k i).val ≠ J := by
    intro he
    rw [he] at hi
    exact (not_lt_of_ge (hi.trans hk)) hJ
  exact lt_of_le_of_ne (Nat.le_of_lt_succ (k i).isLt) hj

theorem cost_step (m₀ j : ℕ) : cost m₀ j ≤ cost m₀ (j + 1) := by
  unfold cost
  rw [if_neg (Nat.succ_ne_zero _)]
  split
  · exact Nat.zero_le _
  · rw [pow_succ]
    exact Nat.mul_le_mul_right _ (by omega)

section Absolute

variable {Y : Type*}

/-- Uniform control of all finite subsums of the absolute values. This
formulation also works on infinite discrete spaces, including ℤ and ℤᴰ. -/
def L1Bound (f : Y → ℂ) (B : ℝ) : Prop := ∀ s : Finset Y, ∑ y ∈ s, ‖f y‖ ≤ B

variable {f g : Y → ℂ} {B C : ℝ}

theorem l1Bound_iff_tsum :
    L1Bound f B ↔ Summable (fun y => ‖f y‖) ∧ ∑' y, ‖f y‖ ≤ B := by
  constructor
  · intro h
    exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) h,
      Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) h⟩
  · rintro ⟨hs, hb⟩ s
    exact (hs.sum_le_tsum s (fun _ _ => norm_nonneg _)).trans hb

theorem l1Bound_iff_finite [Fintype Y] : L1Bound f B ↔ l1 f ≤ B := by
  rw [l1Bound_iff_tsum, tsum_fintype]
  exact and_iff_right (hasSum_fintype _).summable

theorem L1Bound.mono (h : L1Bound f B) (hBC : B ≤ C) : L1Bound f C :=
  fun s => (h s).trans hBC

theorem L1Bound.summable_norm (h : L1Bound f B) : Summable (fun y => ‖f y‖) :=
  (l1Bound_iff_tsum.mp h).1

theorem L1Bound.tsum_norm_le (h : L1Bound f B) : ∑' y, ‖f y‖ ≤ B :=
  (l1Bound_iff_tsum.mp h).2

theorem L1Bound.sub (hf : L1Bound f B) (hg : L1Bound g C) :
    L1Bound (fun y => f y - g y) (B + C) := by
  intro s
  refine le_trans ?_ (add_le_add (hf s) (hg s))
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_sub_le _ _

theorem L1Bound.weight (hf : L1Bound f B) (phase : Y → ℂ) (hp : ∀ y, ‖phase y‖ ≤ 1) :
    L1Bound (fun y => phase y * f y) B := by
  intro s
  refine le_trans (sum_le_sum fun y _ => ?_) (hf s)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hp y)

theorem l1Bound_sum {ι : Type*} (s : Finset ι) (f : ι → Y → ℂ)
    (a : ι → ℝ) (hf : ∀ i ∈ s, L1Bound (f i) (a i)) :
    L1Bound (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, a i) := by
  intro u
  refine le_trans (sum_le_sum fun y _ => norm_sum_le s (fun i => f i y)) ?_
  rw [sum_comm]
  exact sum_le_sum fun i hi => hf i hi u

/-- Both weighted sums converge absolutely, and their difference is bounded
by the ℓ¹ error. The approximant's summability follows from the error bound. -/
theorem L1Bound.phase_error (hf : L1Bound f B) (he : L1Bound (fun y => f y - g y) C)
    (phase : Y → ℂ) (hp : ∀ y, ‖phase y‖ ≤ 1) :
    Summable (fun y => ‖phase y * f y‖) ∧ Summable (fun y => ‖phase y * g y‖) ∧
      ‖(∑' y, phase y * f y) - ∑' y, phase y * g y‖ ≤ C := by
  have hg : L1Bound g (B + C) := by simpa only [sub_sub_cancel] using hf.sub he
  have hs := (hf.weight phase hp).summable_norm
  have ht := (hg.weight phase hp).summable_norm
  have hu := he.weight phase hp
  refine ⟨hs, ht, ?_⟩
  rw [← hs.of_norm.tsum_sub ht.of_norm]
  simp only [← mul_sub]
  exact (norm_tsum_le_tsum_norm hu.summable_norm).trans hu.tsum_norm_le

end Absolute

section Differences

variable {Y : Type*}

/-- At step zero the previous approximation is zero. -/
def previous (A : ℕ → Y → ℂ) : ℕ → Y → ℂ
  | 0 => 0
  | j + 1 => A j

/-- Interpolate from zero through `A 0, …, A (J-1)` to the exact target. -/
def stage (J : ℕ) (F : Y → ℂ) (A : ℕ → Y → ℂ) (n : ℕ) : Y → ℂ :=
  if n ≤ J then previous A n else F

/-- The final difference uses the exact target, even for `J = 0`. -/
def increment (F : Y → ℂ) (A : ℕ → Y → ℂ) (j : Fin (J + 1)) (y : Y) : ℂ :=
  stage J F A (j.val + 1) y - stage J F A j.val y

/-- Differences computed using the approximants alone. -/
def detail (A : ℕ → Y → ℂ) (j : Fin (J + 1)) (y : Y) : ℂ :=
  A j.val y - previous A j.val y

theorem increment_of_lt (F : Y → ℂ) (A : ℕ → Y → ℂ) (j : Fin (J + 1))
    (hj : j.val < J) : increment F A j = detail A j := by
  funext y
  simp only [increment, stage, if_pos (Nat.succ_le_of_lt hj), if_pos hj.le, previous, detail]

theorem increment_last (F : Y → ℂ) (A : ℕ → Y → ℂ) (J : ℕ) (y : Y) :
    increment F A (Fin.last J) y = F y - previous A J y := by
  simp [increment, stage]

theorem sum_increment (J : ℕ) (F : Y → ℂ) (A : ℕ → Y → ℂ) (y : Y) :
    F y = ∑ j : Fin (J + 1), increment F A j y := by
  unfold increment
  rw [Fin.sum_univ_eq_sum_range (fun j => stage J F A (j + 1) y - stage J F A j y),
    sum_range_sub (fun j => stage J F A j y)]
  simp [stage, previous]

/-- The precision needed for `A j` is that of the *next* difference,
since `A j` serves as its previous approximation. -/
theorem stage_error_bound (m₀ J : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (F : Y → ℂ) (A : ℕ → Y → ℂ) (hF : L1Bound F L)
    (hA : ∀ j < J, L1Bound (fun y => F y - A j y) (L * (1 / 2 : ℝ) ^ (2 ^ (j + 1) * m₀)))
    (n : ℕ) :
    L1Bound (fun y => F y - stage J F A n y) (L * (1 / 2 : ℝ) ^ cost m₀ n) := by
  cases n with
  | zero => simpa [stage, previous, cost] using hF
  | succ j =>
    by_cases hj : j < J
    · simpa [stage, Nat.succ_le_of_lt hj, previous, cost] using hA j hj
    · intro s
      simp only [stage, if_neg (not_le.mpr (by omega : J < j + 1)), sub_self,
        norm_zero, sum_const_zero]
      positivity

theorem increment_error_bound (m₀ : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (F : Y → ℂ) (A : ℕ → Y → ℂ) (hF : L1Bound F L)
    (hA : ∀ j < J, L1Bound (fun y => F y - A j y) (L * (1 / 2 : ℝ) ^ (2 ^ (j + 1) * m₀)))
    (j : Fin (J + 1)) :
    L1Bound (increment F A j) (2 * L * (1 / 2 : ℝ) ^ cost m₀ j) := by
  have hs := stage_error_bound m₀ J hL F A hF hA
  have hu := (hs j.val).sub (hs (j.val + 1))
  simp only [sub_sub_sub_cancel_left] at hu
  refine hu.mono ?_
  rw [mul_assoc, two_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (cost_step m₀ _)) hL)

theorem increment_l1_le [Fintype Y] (m₀ : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (F : Y → ℂ) (A : ℕ → Y → ℂ) (hF : l1 F ≤ L)
    (hA : ∀ j < J, l1 (fun y => F y - A j y) ≤ L * (1 / 2 : ℝ) ^ (2 ^ (j + 1) * m₀))
    (j : Fin (J + 1)) :
    l1 (increment F A j) ≤ 2 * L * (1 / 2 : ℝ) ^ cost m₀ j :=
  l1Bound_iff_finite.mp <| increment_error_bound m₀ hL F A (l1Bound_iff_finite.mpr hF)
    (fun i hi => l1Bound_iff_finite.mpr (hA i hi)) j

end Differences

section UnboundedTensor

variable {X : Fin D → Type*}

/-- Enclose a finite subset of the product in the product of its projections.
No interchange of conditionally convergent series is involved. -/
theorem l1Bound_tensor (F : ∀ i, X i → ℂ) (B : Fin D → ℝ)
    (hF : ∀ i, L1Bound (F i) (B i)) : L1Bound (tensor F) (∏ i, B i) := by
  classical
  intro s
  let t (i : Fin D) := s.image (fun x => x i)
  have hs : s ⊆ Fintype.piFinset t := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hx
  calc
    _ ≤ ∑ x ∈ Fintype.piFinset t, ‖tensor F x‖ :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => norm_nonneg _
    _ = ∏ i, ∑ y ∈ t i, ‖F i y‖ := by
      simp only [tensor, norm_prod, prod_univ_sum t (fun i y => ‖F i y‖)]
    _ ≤ _ := prod_le_prod (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) fun i _ => hF i _

/-- Sparse error bound on arbitrary discrete product spaces. -/
theorem sparse_error_bound (b : ℕ) (hm : 2 ≤ m₀)
    (L : Fin D → ℝ) (hL : ∀ i, 0 ≤ L i)
    (F : ∀ i, X i → ℂ) (Δ : ∀ i, Fin (J + 1) → X i → ℂ)
    (hF : ∀ i y, F i y = ∑ j, Δ i j y)
    (hΔ : ∀ i j, L1Bound (Δ i j) (2 * L i * (1 / 2 : ℝ) ^ cost m₀ j)) :
    L1Bound (fun x => tensor F x - sparseApprox m₀ b Δ x)
      (4 ^ D * (∏ i, L i) * (1 / 2 : ℝ) ^ (32 * b)) := by
  simp only [tensor_sub_sparse m₀ b F Δ hF]
  refine L1Bound.mono ?_ (dyadic_tail_bound J b hm L hL)
  refine l1Bound_sum _ (term Δ) _ (fun k _ => ?_)
  exact l1Bound_tensor (fun i => Δ i (k i)) _ fun i => hΔ i _

/-- The implementable approximation uses only successive differences of
approximants. Its definition does not involve the exact target. -/
def grid (m₀ J b : ℕ) (A : ∀ i, ℕ → X i → ℂ) : (∀ i, X i) → ℂ :=
  sparseApprox (J := J) m₀ b (fun i => detail (A i))

theorem grid_eq_sparse (hJ : 64 * b < cost m₀ J)
    (F : ∀ i, X i → ℂ) (A : ∀ i, ℕ → X i → ℂ) :
    grid m₀ J b A =
      sparseApprox (J := J) m₀ b (fun i => increment (F i) (A i)) := by
  funext x
  unfold grid sparseApprox
  refine sum_congr rfl fun k hk => ?_
  unfold term tensor
  refine prod_congr rfl fun i _ => ?_
  exact congrFun (increment_of_lt (F i) (A i) (k i)
    (retained_lt_last hJ k (mem_filter.mp hk).2 i)).symm (x i)

/-- A bound from one-dimensional approximation errors alone, for arbitrary
discrete coordinate spaces. No bound is needed on `A i j` at `j ≥ J`. -/
theorem grid_error_bound (hm : 2 ≤ m₀) (hJ : 64 * b < cost m₀ J)
    (L : Fin D → ℝ) (hL : ∀ i, 0 ≤ L i)
    (F : ∀ i, X i → ℂ) (A : ∀ i, ℕ → X i → ℂ)
    (hF : ∀ i, L1Bound (F i) (L i))
    (hA : ∀ i j, j < J → L1Bound (fun y => F i y - A i j y)
      (L i * (1 / 2 : ℝ) ^ (2 ^ (j + 1) * m₀))) :
    L1Bound (fun x => tensor F x - grid m₀ J b A x)
      (4 ^ D * (∏ i, L i) * (1 / 2 : ℝ) ^ (32 * b)) := by
  rw [grid_eq_sparse hJ F A]
  exact sparse_error_bound b hm L hL F _ (fun i => sum_increment J (F i) (A i))
    fun i => increment_error_bound m₀ (hL i) (F i) (A i) (hF i) (hA i)

end UnboundedTensor

section IntegerBox

/-- The indicator of a finite subset of ℤ. -/
def indicator (I : Finset ℤ) (z : ℤ) : ℂ := if z ∈ I then 1 else 0

theorem indicator_bound (I : Finset ℤ) : L1Bound (indicator I) I.card := by
  intro s
  calc
    _ = ((s ∩ I).card : ℝ) := by
      simp [indicator, apply_ite norm]
    _ ≤ _ := Nat.cast_le.mpr (card_le_card inter_subset_right)

theorem box_sum_eq (I : Fin D → Finset ℤ) (phase : (Fin D → ℤ) → ℂ) :
    (∑' x : Fin D → ℤ, phase x * tensor (fun i => indicator (I i)) x) =
      ∑ x ∈ Fintype.piFinset I, phase x := by
  rw [tsum_eq_sum (s := Fintype.piFinset I)]
  · refine sum_congr rfl fun x hx => ?_
    have hx' := Fintype.mem_piFinset.mp hx
    simp [tensor, indicator, hx']
  · intro x hx
    obtain ⟨i, hi⟩ := not_forall.mp (mt Fintype.mem_piFinset.mpr hx)
    have hi' : indicator (I i) (x i) = 0 := if_neg hi
    unfold tensor
    rw [prod_eq_zero (mem_univ i) hi', mul_zero]

/-- For an integer box, the grid error is absolutely summable over ℤᴰ and
the same bound holds for every bounded phase. Only one-dimensional accuracy
and summability assumptions occur on the input. -/
theorem integer_box_bound (hm : 2 ≤ m₀) (hJ : 0 < J) (hcut : 64 * b < 2 ^ J * m₀)
    (I : Fin D → Finset ℤ) (A : Fin D → ℕ → ℤ → ℂ)
    (hA : ∀ i j, j < J →
      Summable (fun z => ‖indicator (I i) z - A i j z‖) ∧
      (∑' z, ‖indicator (I i) z - A i j z‖) ≤
        (I i).card * (1 / 2 : ℝ) ^ (2 ^ (j + 1) * m₀))
    (phase : (Fin D → ℤ) → ℂ) (hp : ∀ x, ‖phase x‖ ≤ 1) :
    let E := 4 ^ D * (∏ i, ((I i).card : ℝ)) * (1 / 2 : ℝ) ^ (32 * b)
    let F := tensor (X := fun _ : Fin D => ℤ) (fun i => indicator (I i))
    let G := grid (X := fun _ : Fin D => ℤ) m₀ J b A
    Summable (fun x => ‖F x - G x‖) ∧
    (∑' x, ‖F x - G x‖) ≤ E ∧
    Summable (fun x => ‖phase x * G x‖) ∧
    ‖(∑ x ∈ Fintype.piFinset I, phase x) - ∑' x, phase x * G x‖ ≤ E := by
  have hc : 64 * b < cost m₀ J := by simpa [cost, hJ.ne'] using hcut
  let L (i : Fin D) := ((I i).card : ℝ)
  let F (i : Fin D) := indicator (I i)
  have hF (i : Fin D) : L1Bound (F i) (L i) := indicator_bound _
  have he := grid_error_bound (X := fun _ : Fin D => ℤ) hm hc L (fun i => Nat.cast_nonneg _)
    F A hF (fun i j hj => l1Bound_iff_tsum.mpr (hA i j hj))
  have hw := (l1Bound_tensor (X := fun _ : Fin D => ℤ) F L hF).phase_error he phase hp
  refine ⟨he.summable_norm, he.tsum_norm_le, hw.2.1, ?_⟩
  rw [← box_sum_eq I phase]
  exact hw.2.2

end IntegerBox

end

end DLog.Sparse
