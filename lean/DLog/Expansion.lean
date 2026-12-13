import DLog.Box

/-!
# Finite Gaussian expansion of the sparse window

A product index records the retained precision vector and, for each axis, the
side of its finite difference, the dyadic scale and the integer center index.
The phase need not separate along any of the axes.
-/

namespace DLog.Box

open Finset

noncomputable section

variable {b D J : ℕ}

/-- A scale and a center index. -/
abbrev Point := Σ _ : ℕ, ℤ

/-- Left tags select the current approximation. Right tags select the previous
approximation and give it the opposite sign. -/
abbrev Axis := Point ⊕ Point

/-- A retained precision vector together with one choice on each axis. -/
abbrev ProductIndex (D J : ℕ) := Σ _ : Sparse.Index D J, Fin D → Axis

/-- Precision at ladder position `j`. -/
def precision (b j : ℕ) : ℕ := 2 ^ j * basePrecision b

def points (m L : ℕ) : Finset Point :=
  (range (Boundary.levels m L + 1)).sigma (Boundary.indices m)

/-- The initial level has no previous approximation. -/
def axis (b L j : ℕ) : Finset Axis :=
  (points (precision b j) L).disjSum
    (if j = 0 then ∅ else points (precision b (j - 1)) L)

def retained (D b J : ℕ) : Finset (Sparse.Index D J) :=
  univ.filter fun k => Sparse.totalCost (Sparse.cost (basePrecision b)) k ≤ 64 * b

/-- The Cartesian product is taken separately for each retained vector. -/
def products (b J : ℕ) (L : Fin D → ℕ) : Finset (ProductIndex D J) :=
  (retained D b J).sigma fun k => Fintype.piFinset fun i => axis b (L i) (k i)

def point : Axis → Point := Sum.elim id id

def position (j : ℕ) : Axis → ℕ := Sum.elim (fun _ => j) (fun _ => j - 1)

def axisCoeff (b j : ℕ) : Axis → ℝ
  | .inl q => Boundary.coefficient (precision b j) q.1 q.2
  | .inr q => -Boundary.coefficient (precision b (j - 1)) q.1 q.2

def axisWidth (L : ℕ) (a : Axis) : ℝ := Boundary.scale L (point a).1

def axisCenter (b : ℕ) (z : ℤ) (L j : ℕ) (a : Axis) : ℝ :=
  Boundary.center (precision b (position j a)) z L (point a).1 (point a).2

/-- Signed coefficient of a Gaussian product, cast to the phase field. -/
def coeff (b : ℕ) (p : ProductIndex D J) : ℂ :=
  ∏ i, (axisCoeff b (p.1 i) (p.2 i) : ℂ)

def width (L : Fin D → ℕ) (p : ProductIndex D J) (i : Fin D) : ℝ :=
  axisWidth (L i) (p.2 i)

def center (b : ℕ) (z : Fin D → ℤ) (L : Fin D → ℕ) (p : ProductIndex D J)
    (i : Fin D) : ℝ :=
  axisCenter b (z i) (L i) (p.1 i) (p.2 i)

/-- Real Gaussian product on an integer lattice. -/
def gaussian (S c : Fin D → ℝ) (x : Fin D → ℤ) : ℝ :=
  ∏ i, Gaussian.G (S i) (c i) (x i)

theorem point_sum (m : ℕ) (z : ℤ) (L : ℕ) (x : ℤ) :
    Boundary.expansion m z L x = ∑ q ∈ points m L,
      Boundary.coefficient m q.1 q.2 *
        Gaussian.G (Boundary.scale L q.1) (Boundary.center m z L q.1 q.2) x := by
  rw [points, sum_sigma, Boundary.expansion_sum]

/-- Each coordinate difference is a signed finite Gaussian sum. -/
theorem detail_sum (b : ℕ) (z : Fin D → ℤ) (L : Fin D → ℕ) (i : Fin D)
    (j : Fin (J + 1)) (x : ℤ) :
    Sparse.detail (approx b z L i) j x =
      ∑ a ∈ axis b (L i) j, (axisCoeff b j a : ℂ) *
        (Gaussian.G (axisWidth (L i) a) (axisCenter b (z i) (L i) j a) x : ℂ) := by
  rw [Sparse.detail, axis, sum_disjSum]
  cases hj : j.val with
  | zero =>
    rw [if_pos rfl]
    simp only [Sparse.previous, Pi.zero_apply, sub_zero, sum_empty, add_zero,
      axisCoeff, axisWidth, point, axisCenter, position, Sum.elim_inl, id_eq]
    unfold approx
    rw [point_sum]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, precision]
  | succ t =>
    simp only [Sparse.previous, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, axisCoeff,
      axisWidth, point, axisCenter, position, Sum.elim_inl, Sum.elim_inr, id_eq]
    unfold approx
    rw [point_sum, point_sum]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg, neg_mul,
      sum_neg_distrib, sub_eq_add_neg, precision]

/-- Exact finite expansion of the window, valid in dimension zero as well. -/
theorem weight_eq_sum (b J : ℕ) (z : Fin D → ℤ) (L : Fin D → ℕ) (x : Fin D → ℤ) :
    weight b J z L x = ∑ p ∈ products b J L,
      coeff b p * (gaussian (width L p) (center b z L p) x : ℂ) := by
  rw [products, sum_sigma]
  unfold weight Sparse.grid Sparse.sparseApprox retained
  apply sum_congr rfl
  intro k _
  unfold Sparse.term Sparse.tensor
  simp only [detail_sum]
  rw [prod_univ_sum (fun i => axis b (L i) (k i))]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib, gaussian, Complex.ofReal_prod]
  rfl

/-! ## Absolute convergence and the exchange with the finite sum -/

/-- The phase may depend jointly on all coordinates. -/
def joint (z : Fin D → ℤ) (L : Fin D → ℕ) (phase : (Fin D → ℤ) → ℂ)
    (b : ℕ) (p : ProductIndex D J) : ℂ :=
  ∑' x, phase x * (gaussian (width L p) (center b z L p) x : ℂ)

theorem width_pos (L : Fin D → ℕ) (hL : ∀ i, 0 < L i) (p : ProductIndex D J)
    (i : Fin D) : 0 < width L p i :=
  Boundary.scale_pos (hL i) _

theorem gaussian_l1 (S c : Fin D → ℝ) (hS : ∀ i, 0 < S i) :
    Sparse.L1Bound (fun x => (gaussian S c x : ℂ)) (∏ i, (1 + S i)) := by
  simp only [gaussian, Complex.ofReal_prod]
  refine Sparse.l1Bound_tensor (X := fun _ : Fin D => ℤ)
    (fun i x => (Gaussian.G (S i) (c i) x : ℂ)) _ ?_
  intro i
  rw [Sparse.l1Bound_iff_tsum]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Gaussian.G_pos _ _ _)]
  exact ⟨Gaussian.G_summable (hS i) _, Gaussian.G_mass (hS i) _⟩

theorem joint_summable (z : Fin D → ℤ) (L : Fin D → ℕ) (hL : ∀ i, 0 < L i)
    (phase : (Fin D → ℤ) → ℂ) (hp : ∀ x, ‖phase x‖ ≤ 1)
    (b : ℕ) (p : ProductIndex D J) :
    Summable (fun x => ‖phase x * (gaussian (width L p) (center b z L p) x : ℂ)‖) :=
  ((gaussian_l1 _ _ (width_pos L hL p)).weight phase hp).summable_norm

/-- Interchange between the sparse expansion and the full integer lattice. -/
theorem phase_weight_eq (b J : ℕ) (z : Fin D → ℤ) (L : Fin D → ℕ) (hL : ∀ i, 0 < L i)
    (phase : (Fin D → ℤ) → ℂ) (hp : ∀ x, ‖phase x‖ ≤ 1) :
    (∑' x, phase x * weight b J z L x) =
      ∑ p ∈ products b J L, coeff b p * joint z L phase b p := by
  let f := fun (p : ProductIndex D J) (x : Fin D → ℤ) =>
    phase x * (gaussian (width L p) (center b z L p) x : ℂ)
  have hf (p : ProductIndex D J) : Summable (f p) := (joint_summable z L hL phase hp b p).of_norm
  have hg (p : ProductIndex D J) (_ : p ∈ products b J L) :
      Summable (fun x => coeff b p * f p x) := (hf p).mul_left _
  calc
    _ = ∑' x, ∑ p ∈ products b J L, coeff b p * f p x := by
      apply tsum_congr
      intro x
      rw [weight_eq_sum, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      rw [Summable.tsum_finsetSum hg]
      exact sum_congr rfl fun p _ => (hf p).tsum_mul_left _

/-- Each product is split after coordinate `m`, using the same order of
variables as `Fin.append`. -/
def blockTerm {m n : ℕ} (S c : Fin (m + n) → ℝ) (phase : (Fin (m + n) → ℤ) → ℂ)
    (v : (Fin m → ℤ) × (Fin n → ℤ)) : ℂ :=
  phase (Fin.append v.1 v.2) *
    ((gaussian (S ∘ Fin.castAdd n) (c ∘ Fin.castAdd n) v.1 : ℂ) *
     (gaussian (S ∘ Fin.natAdd m) (c ∘ Fin.natAdd m) v.2 : ℂ))

theorem blockTerm_eq {m n : ℕ} (S c : Fin (m + n) → ℝ) (phase : (Fin (m + n) → ℤ) → ℂ)
    (v : (Fin m → ℤ) × (Fin n → ℤ)) :
    blockTerm S c phase v =
      phase (Fin.appendEquiv m n v) * (gaussian S c (Fin.appendEquiv m n v) : ℂ) := by
  rw [gaussian, Fin.prod_univ_add, Complex.ofReal_mul]
  simp only [blockTerm, gaussian, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right,
    Function.comp_apply]
  rfl

theorem blockTerm_summable {m n : ℕ} (S c : Fin (m + n) → ℝ) (hS : ∀ i, 0 < S i)
    (phase : (Fin (m + n) → ℤ) → ℂ) (hp : ∀ x, ‖phase x‖ ≤ 1) :
    Summable (fun v => ‖blockTerm S c phase v‖) := by
  simp only [blockTerm_eq]
  exact (Fin.appendEquiv m n).summable_iff.mpr ((gaussian_l1 _ _ hS).weight phase hp).summable_norm

theorem joint_eq_blocks {m n : ℕ} (z : Fin (m + n) → ℤ) (L : Fin (m + n) → ℕ)
    (phase : (Fin (m + n) → ℤ) → ℂ) (b : ℕ) (p : ProductIndex (m + n) J) :
    joint z L phase b p = ∑' v, blockTerm (width L p) (center b z L p) phase v := by
  simp only [blockTerm_eq]
  exact ((Fin.appendEquiv m n).tsum_eq (fun x =>
    phase x * (gaussian (width L p) (center b z L p) x : ℂ))).symm

theorem phase_weight_eq_blocks {m n : ℕ} (b J : ℕ) (z : Fin (m + n) → ℤ)
    (L : Fin (m + n) → ℕ) (hL : ∀ i, 0 < L i) (phase : (Fin (m + n) → ℤ) → ℂ)
    (hp : ∀ x, ‖phase x‖ ≤ 1) :
    (∑' x, phase x * weight b J z L x) =
      ∑ p ∈ products b J L, coeff b p *
        ∑' v, blockTerm (width L p) (center b z L p) phase v := by
  rw [phase_weight_eq b J z L hL phase hp]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (joint_eq_blocks _ _ _ _ _)

/-! ## Uniform bounds independent of the ladder length -/

theorem precision_lower (hb : 4 ≤ b) (j : ℕ) : 64 ≤ precision b j :=
  (precision_pos hb).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem precision_mono (b : ℕ) {r j : ℕ} (h : r ≤ j) : precision b r ≤ precision b j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

theorem precision_upper (k : Sparse.Index D J) (hk : k ∈ retained D b J)
    (i : Fin D) : precision b (k i) ≤ 64 * b := by
  by_cases hz : (k i).val = 0
  · rw [hz, precision, pow_zero, one_mul, basePrecision]
    exact Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow (show b < 2 ^ b from Nat.lt_two_pow_self))
  · have h : Sparse.cost (basePrecision b) (k i) ≤ 64 * b :=
      le_trans (single_le_sum (f := fun r => Sparse.cost (basePrecision b) (k r))
        (fun _ _ => Nat.zero_le _) (mem_univ i)) (mem_filter.mp hk).2
    rw [Sparse.cost, if_neg hz] at h
    exact h

theorem ladder_position_le (hb : 4 ≤ b) (k : Sparse.Index D J) (hk : k ∈ retained D b J)
    (i : Fin D) : (k i).val ≤ b := by
  have h := precision_upper k hk i
  have he : 64 * 2 ^ (k i).val ≤ 64 * b := by
    rw [mul_comm 64 (2 ^ _)]
    exact (Nat.mul_le_mul_left _ (precision_pos hb)).trans h
  exact (show (k i).val < 2 ^ (k i).val from Nat.lt_two_pow_self).le.trans
    (Nat.le_of_mul_le_mul_left he (by decide))

/-- Even if the supplied cutoff is very large, only `b + 1` choices per
coordinate can occur in a retained vector. -/
theorem retained_card_le (hb : 4 ≤ b) (D J : ℕ) : (retained D b J).card ≤ (b + 1) ^ D := by
  let t := Fintype.piFinset fun _ : Fin D => range (b + 1)
  have ht : t.card = (b + 1) ^ D := by
    unfold t
    rw [Fintype.card_piFinset]
    simp
  rw [← ht]
  refine card_le_card_of_injOn (fun k i => (k i).val) ?_ ?_
  · intro k hk
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le
      (ladder_position_le hb k hk i))
  · intro k _ k' _ he
    exact funext fun i => Fin.ext (congrFun he i)

theorem points_card_le {m L : ℕ} (hm : 64 ≤ m) (hm' : m ≤ 64 * b) (hmax : L ≤ 2 ^ b) :
    (points m L).card ≤ 524288 * (b + 1) ^ 2 := by
  rw [points, card_sigma]
  refine (Boundary.indices_card m L).trans ?_
  have hr : Boundary.rho m ≤ 64 * b := by have := Boundary.two_rho_le hm; omega
  have hk : Boundary.rho m ^ 2 ≤ 16 * (64 * b) :=
    (Boundary.rho_sq_lt (show 0 < m by omega)).le.trans (Nat.mul_le_mul_left _ hm')
  have hj : Boundary.levels m L ≤ b + 1 + 64 * b :=
    (Boundary.levels_linear hm hmax).trans (Nat.add_le_add_left hm' _)
  refine (Nat.add_le_add hr (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hk) hj)).trans ?_
  nlinarith

theorem axis_card_le (hb : 4 ≤ b) {j L : ℕ} (hp : precision b j ≤ 64 * b)
    (hmax : L ≤ 2 ^ b) : (axis b L j).card ≤ 128 ^ 3 * (b + 1) ^ 2 := by
  rw [axis, card_disjSum]
  have h₁ := points_card_le (precision_lower hb j) hp hmax
  have h₂ := points_card_le (precision_lower hb (j - 1))
    ((precision_mono b (Nat.sub_le _ _)).trans hp) hmax
  split
  · rw [card_empty]
    omega
  · omega

/-- Size of the finite expansion of the sparse window. -/
theorem products_card_le (hb : 4 ≤ b) (J : ℕ) (L : Fin D → ℕ)
    (hmax : ∀ i, L i ≤ 2 ^ b) :
    (products b J L).card ≤ (128 * (b + 1)) ^ (3 * D) := by
  rw [products, card_sigma]
  have h (k : Sparse.Index D J) (hk : k ∈ retained D b J) :
      (Fintype.piFinset fun i => axis b (L i) (k i)).card ≤ (128 ^ 3 * (b + 1) ^ 2) ^ D := by
    rw [Fintype.card_piFinset]
    have hprod := prod_le_prod (s := (univ : Finset (Fin D))) (fun _ _ => Nat.zero_le _)
      (fun i _ => axis_card_le hb (precision_upper k hk i) (hmax i))
    simpa only [prod_const, card_univ, Fintype.card_fin] using hprod
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (retained_card_le hb D J)).trans_eq ?_
  rw [← mul_pow, pow_mul]
  congr 1
  ring

theorem axisCoeff_le_one (hb : 4 ≤ b) (j : ℕ) (a : Axis) : |axisCoeff b j a| ≤ 1 := by
  have h (r : ℕ) (q : Point) : |Boundary.coefficient (precision b r) q.1 q.2| ≤ 1 := by
    have hm := precision_lower hb r
    have hρ := Boundary.rho_pos (precision b r)
    have hr : 4 ≤ Boundary.rho (precision b r) := by
      by_contra! hh
      have h := Nat.pow_le_pow_left hh.le 2
      have hk := Boundary.rho_sq_ge (precision b r)
      omega
    refine (Boundary.coefficient_bound hm _ _).trans ?_
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hr
  cases a with
  | inl q => exact h _ _
  | inr q =>
    rw [axisCoeff, abs_neg]
    exact h _ _

theorem coeff_le_one (hb : 4 ≤ b) (p : ProductIndex D J) : ‖coeff b p‖ ≤ 1 := by
  rw [coeff, norm_prod]
  apply prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact axisCoeff_le_one hb _ _

/-- The same bound controls the total absolute weight, since each signed
product coefficient has modulus at most one. -/
theorem coeff_mass_le (hb : 4 ≤ b) (J : ℕ) (L : Fin D → ℕ) (hmax : ∀ i, L i ≤ 2 ^ b) :
    ∑ p ∈ products b J L, ‖coeff b p‖ ≤ (128 * ((b : ℝ) + 1)) ^ (3 * D) := by
  refine (sum_le_card_nsmul _ _ 1 (fun p _ => coeff_le_one hb p)).trans ?_
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast products_card_le hb J L hmax

/-- Both sides of a difference use legal scale and center indices. -/
theorem axis_membership {L j : ℕ} {a : Axis} (ha : a ∈ axis b L j) :
    position j a ≤ j ∧
      (point a).1 ≤ Boundary.levels (precision b (position j a)) L ∧
      (point a).2 ∈ Boundary.indices (precision b (position j a)) (point a).1 := by
  cases a with
  | inl q =>
    rw [axis, inl_mem_disjSum, points, mem_sigma, mem_range] at ha
    exact ⟨le_rfl, Nat.le_of_lt_succ ha.1, ha.2⟩
  | inr q =>
    rw [axis, inr_mem_disjSum] at ha
    split at ha
    · exact (notMem_empty _ ha).elim
    · rw [points, mem_sigma, mem_range] at ha
      exact ⟨Nat.sub_le _ _, Nat.le_of_lt_succ ha.1, ha.2⟩

/-- The effective precision can be one step below the retained ladder position. -/
def effective (b : ℕ) (p : ProductIndex D J) (i : Fin D) : ℕ :=
  precision b (position (p.1 i) (p.2 i))

theorem product_membership {L : Fin D → ℕ} {p : ProductIndex D J}
    (hp : p ∈ products b J L) (i : Fin D) :
    effective b p i ≤ 64 * b ∧
      (point (p.2 i)).1 ≤ Boundary.levels (effective b p i) (L i) ∧
      (point (p.2 i)).2 ∈ Boundary.indices (effective b p i) (point (p.2 i)).1 := by
  obtain ⟨hk, ha⟩ := mem_sigma.mp hp
  have hi := axis_membership (Fintype.mem_piFinset.mp ha i)
  exact ⟨(precision_mono b hi.1).trans (precision_upper p.1 hk i), hi.2⟩

/-- Widths are bounded uniformly in the number of layers and the dimension. -/
theorem width_bounds (hb : 4 ≤ b) {L : Fin D → ℕ} (hL : ∀ i, 0 < L i)
    {p : ProductIndex D J} (hp : p ∈ products b J L) (i : Fin D) :
    1 / (128 * (b : ℝ)) ≤ width L p i ∧ width L p i ≤ L i := by
  have h := product_membership hp i
  have hm : 64 ≤ effective b p i := precision_lower hb _
  have hs := Boundary.scale_bounds hm (hL i) h.2.1
  refine ⟨le_trans ?_ hs.1, hs.2⟩
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (show 2 * effective b p i ≤ 128 * b by have := h.1; omega)

/-- The sparse window sum itself converges absolutely even before choosing a
cutoff for the error estimate. -/
theorem phase_weight_summable (b J : ℕ) (z : Fin D → ℤ) (L : Fin D → ℕ)
    (hL : ∀ i, 0 < L i) (phase : (Fin D → ℤ) → ℂ) (hp : ∀ x, ‖phase x‖ ≤ 1) :
    Summable (fun x => ‖phase x * weight b J z L x‖) := by
  have h (p : ProductIndex D J) (_ : p ∈ products b J L) :
      Summable (fun x =>
        coeff b p * (phase x * (gaussian (width L p) (center b z L p) x : ℂ))) :=
    (joint_summable z L hL phase hp b p).of_norm.mul_left _
  refine (summable_sum h).norm.congr ?_
  intro x
  rw [weight_eq_sum, mul_sum]
  exact congrArg norm (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

/-! ## Dyadic encoding of a retained product -/

/-- Each axis uses its initial precision plus at most its contribution to the
retention budget. -/
theorem effective_sum_le {L : Fin D → ℕ} {p : ProductIndex D J}
    (hp : p ∈ products b J L) :
    ∑ i, effective b p i ≤ 64 * b + D * basePrecision b := by
  obtain ⟨hk, ha⟩ := mem_sigma.mp hp
  have hi (i : Fin D) : effective b p i ≤
      Sparse.cost (basePrecision b) (p.1 i) + basePrecision b := by
    have hx := axis_membership (Fintype.mem_piFinset.mp ha i)
    refine (precision_mono b hx.1).trans ?_
    rw [precision, Sparse.cost]
    split
    · next h => rw [h, pow_zero, one_mul, zero_add]
    · exact Nat.le_add_right _ _
  refine (sum_le_sum (s := univ) (fun i _ => hi i)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.add_le_add_right (mem_filter.mp hk).2 _

theorem axisCoeff_dyadic (hb : 4 ≤ b) (j : ℕ) (a : Axis) :
    ∃ (u : ℤ) (e : ℕ), axisCoeff b j a = (u : ℝ) / 2 ^ e ∧
      e ≤ 5 * precision b (position j a) := by
  cases a with
  | inl q =>
    obtain ⟨u, e, he, hb', _⟩ := Boundary.coefficient_bits (precision_lower hb j) q.1 q.2
    exact ⟨u, e, he, hb'⟩
  | inr q =>
    obtain ⟨u, e, he, hb', _⟩ := Boundary.coefficient_bits (precision_lower hb (j - 1)) q.1 q.2
    exact ⟨-u, e, by rw [axisCoeff, he, Int.cast_neg, neg_div], hb'⟩

/-- A single signed integer suffices for the entire product coefficient.
The retained cost is paid once across the axes. -/
theorem coeff_dyadic (hb : 4 ≤ b) {L : Fin D → ℕ} {p : ProductIndex D J}
    (hp : p ∈ products b J L) :
    ∃ (u : ℤ) (e : ℕ), coeff b p = (u : ℂ) / 2 ^ e ∧
      e ≤ 5 * (64 * b + D * basePrecision b) ∧ |u| ≤ (2 : ℤ) ^ e := by
  choose a e ha he using fun i => axisCoeff_dyadic hb (p.1 i) (p.2 i)
  have hc : coeff b p = ((∏ i, a i : ℤ) : ℂ) / 2 ^ (∑ i, e i) := by
    simp only [coeff, ha, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_intCast,
      Complex.ofReal_ofNat, prod_div_distrib, prod_pow_eq_pow_sum, Int.cast_prod]
  refine ⟨_, _, hc, ?_, ?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_left 5 (effective_sum_le hp))
    rw [mul_sum]
    exact sum_le_sum fun i _ => he i
  · have h := coeff_le_one hb p
    rw [hc, norm_div, Complex.norm_intCast, norm_pow, Complex.norm_ofNat,
      div_le_iff₀ (by positivity), one_mul] at h
    exact_mod_cast h

theorem width_dyadic (hb : 4 ≤ b) {L : Fin D → ℕ} (hmax : ∀ i, L i ≤ 2 ^ b)
    {p : ProductIndex D J} (hp : p ∈ products b J L) (i : Fin D) :
    ∃ (u e : ℕ), width L p i = (u : ℝ) / 2 ^ e ∧ e ≤ 65 * b + 1 ∧ u ≤ 2 ^ b := by
  obtain ⟨hm, hidx, _⟩ := product_membership hp i
  obtain ⟨u, e, he, he', hu⟩ :=
    Boundary.scale_bits (precision_lower hb _) (hmax i) hidx
  exact ⟨u, e, he, by unfold effective at hm; omega, hu⟩

theorem center_dyadic (hb : 4 ≤ b) {L : Fin D → ℕ} (hmax : ∀ i, L i ≤ 2 ^ b)
    {z : Fin D → ℤ} (hz : ∀ i, |z i| ≤ 2 ^ b) {p : ProductIndex D J}
    (hp : p ∈ products b J L) (i : Fin D) :
    ∃ (u : ℤ) (e : ℕ), center b z L p i = (u : ℝ) / 2 ^ e ∧
      e ≤ 129 * b + 2 ∧ |u| ≤ 2 ^ (194 * b + 2) := by
  obtain ⟨hm, hidx, hk⟩ := product_membership hp i
  obtain ⟨u, e, he, he', hu⟩ :=
    Boundary.center_bits (precision_lower hb _) (hmax i) (hz i) hidx hk
  unfold effective at hm
  exact ⟨u, e, he, by omega, hu.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

end
end DLog.Box
