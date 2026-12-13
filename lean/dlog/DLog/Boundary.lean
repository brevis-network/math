import Mathlib

/-!
# Finite two-scale refinement on the integer grid

The samples and the mask are arbitrary real functions of an integer. Only values of
the mask on `offsets K` enter the refinement. The two parity sums are the exact
hypothesis responsible for cancellation in the interior. No limit is used to regroup
the sums. All the half-open intervals, including the two end bands, are integer finsets.
-/

namespace DLog.Boundary

open Finset

noncomputable section

/-- Allowed mask indices, including both endpoints. -/
def offsets (K : ℕ) : Finset ℤ := Icc (-(K : ℤ)) K

theorem mem_offsets {K : ℕ} {u : ℤ} : u ∈ offsets K ↔ |u| ≤ (K : ℤ) := by
  rw [offsets, mem_Icc, abs_le]

theorem card_offsets (K : ℕ) : (offsets K).card = 2 * K + 1 := by
  rw [offsets, Int.card_Icc]
  omega

/-- The indices of the mask with residue `r` modulo two. -/
def parity (K : ℕ) (r : ℤ) : Finset ℤ := (offsets K).filter fun u => u % 2 = r

/-- Exact normalization on both parity classes. -/
def Balanced (K : ℕ) (b : ℤ → ℝ) : Prop :=
  ∀ r : ℤ, r = 0 ∨ r = 1 → ∑ u ∈ parity K r, b u = 1

/-- The correction at the two representatives in (6), extended by zero. -/
def normalize (K : ℕ) (d : ℤ → ℝ) (u : ℤ) : ℝ :=
  if u ∈ offsets K then
    d u + if u = u % 2 then 1 - ∑ v ∈ parity K (u % 2), d v else 0
  else 0

theorem normalize_outside {K : ℕ} {u : ℤ} (d : ℤ → ℝ) (hu : (K : ℤ) < |u|) :
    normalize K d u = 0 := by
  simp [normalize, mem_offsets, not_le.mpr hu]

theorem normalize_other {K : ℕ} {u : ℤ} (d : ℤ → ℝ) (hu : u ∈ offsets K)
    (hzero : u ≠ 0) (hone : u ≠ 1) : normalize K d u = d u := by
  have : u ≠ u % 2 := by omega
  simp [normalize, hu, this]

theorem mem_parity_rep {K : ℕ} (hK : 0 < K) {r : ℤ} (hr : r = 0 ∨ r = 1) :
    r ∈ parity K r := by
  simp only [parity, mem_filter, offsets, mem_Icc]
  omega

theorem normalize_rep {K : ℕ} (hK : 0 < K) (d : ℤ → ℝ) {r : ℤ}
    (hr : r = 0 ∨ r = 1) :
    normalize K d r = d r + 1 - ∑ v ∈ parity K r, d v := by
  have hm := mem_filter.mp (mem_parity_rep hK hr)
  rw [normalize, if_pos hm.1, hm.2, if_pos rfl]
  ring

theorem normalize_balanced {K : ℕ} (hK : 0 < K) (d : ℤ → ℝ) :
    Balanced K (normalize K d) := by
  intro r hr
  calc
    _ = ∑ u ∈ parity K r, (d u + if u = r then 1 - ∑ v ∈ parity K r, d v else 0) := by
      apply sum_congr rfl
      intro u hu
      obtain ⟨hu', hur⟩ := mem_filter.mp hu
      rw [normalize, if_pos hu', hur]
    _ = 1 := by
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_parity_rep hK hr)]
      ring

/-- An interval containing both the original fine samples and the expanded ones. -/
def cover (N K : ℕ) : Finset ℤ := Ico (-(K : ℤ)) ((N : ℤ) + K)

/-- The two bands in (10). A finset union counts a shared grid point once. -/
def bands (N K : ℕ) : Finset ℤ :=
  Ico (-(K : ℤ)) K ∪ Ico ((N : ℤ) - K) ((N : ℤ) + K)

theorem bands_subset (N K : ℕ) : bands N K ⊆ cover N K := by
  intro k hk
  simp only [bands, cover, mem_union, mem_Ico] at hk ⊢
  omega

theorem card_bands_le (N K : ℕ) : (bands N K).card ≤ 4 * K := by
  unfold bands
  refine (card_union_le _ _).trans ?_
  rw [Int.card_Ico, Int.card_Ico]
  omega

/-- Exact count, including the case when the two bands overlap. -/
theorem card_bands (N K : ℕ) : (bands N K).card = min (4 * K) (N + 2 * K) := by
  by_cases h : N ≤ 2 * K
  · have he : bands N K = cover N K := by
      ext k
      simp only [bands, cover, mem_union, mem_Ico]
      omega
    rw [he, cover, Int.card_Ico]
    omega
  · have hd : Disjoint (Ico (-(K : ℤ)) K) (Ico ((N : ℤ) - K) ((N : ℤ) + K)) := by
      rw [disjoint_left]
      intro k hk hk'
      simp only [mem_Ico] at hk hk'
      omega
    rw [bands, card_union_of_disjoint hd, Int.card_Ico, Int.card_Ico]
    omega

/-- Reconstructed coefficient at fine coordinate `k` in (8). -/
def beta (N K : ℕ) (b : ℤ → ℝ) (k : ℤ) : ℝ :=
  ∑ u ∈ offsets K with u % 2 = k % 2 ∧ 0 ≤ k - u ∧ k - u < (N : ℤ), b u

/-- Fine sum on the half-open interval before division by the scale factor. -/
def fine (N : ℕ) (f : ℤ → ℝ) : ℝ :=
  ∑ k ∈ range N, f k

/-- Expand each of the `N / 2` coarse indices into the fine grid. -/
def expanded (N K : ℕ) (b f : ℤ → ℝ) : ℝ :=
  ∑ j ∈ range (N / 2), ∑ u ∈ offsets K, b u * f (2 * (j : ℤ) + u)

/-- At a fixed offset the inverse index is exactly `(k - u) / 2`. -/
theorem coarse_index_iff {N : ℕ} (hN : Even N) (k u : ℤ) :
    (∃ j ∈ range (N / 2), 2 * (j : ℤ) + u = k) ↔
      u % 2 = k % 2 ∧ 0 ≤ k - u ∧ k - u < (N : ℤ) := by
  rw [Nat.even_iff] at hN
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [mem_range] at hj
    omega
  · intro h
    exact ⟨((k - u) / 2).toNat, mem_range.mpr (by omega), by omega⟩

theorem expanded_eq_sum {N : ℕ} (hN : Even N) (K : ℕ) (b f : ℤ → ℝ) :
    expanded N K b f = ∑ k ∈ cover N K, beta N K b k * f k := by
  unfold expanded
  rw [sum_comm]
  simp only [beta, sum_mul, sum_filter, ite_mul, zero_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [← sum_filter]
  refine sum_bij (fun j _ => 2 * (j : ℤ) + u) ?_ ?_ ?_ (by intros; rfl)
  · intro j hj
    have hp := (coarse_index_iff hN (2 * (j : ℤ) + u) u).mp ⟨j, hj, rfl⟩
    refine mem_filter.mpr ⟨?_, hp⟩
    simp only [offsets, cover, mem_Icc, mem_Ico] at hu ⊢
    omega
  · intro j _ j' _ h
    omega
  · intro k hk
    obtain ⟨j, hj, he⟩ := (coarse_index_iff hN k u).mpr (mem_filter.mp hk).2
    exact ⟨j, hj, he⟩

theorem beta_outside {N K : ℕ} (b : ℤ → ℝ) {k : ℤ} (hk : k ∉ cover N K) :
    beta N K b k = 0 := by
  apply sum_eq_zero
  intro u hu
  simp only [offsets, cover, mem_filter, mem_Icc, mem_Ico] at hu hk
  omega

/-- The integer series in (8) has finite support, even for unbounded `f`. -/
theorem expanded_eq_tsum {N : ℕ} (hN : Even N) (K : ℕ) (b f : ℤ → ℝ) :
    expanded N K b f = ∑' k : ℤ, beta N K b k * f k := by
  rw [expanded_eq_sum hN]
  exact (tsum_eq_sum fun k hk => by rw [beta_outside b hk, zero_mul]).symm

theorem beta_interior {N K : ℕ} {b : ℤ → ℝ} (hb : Balanced K b) {k : ℤ}
    (hl : (K : ℤ) ≤ k) (hr : k < (N : ℤ) - K) :
    beta N K b k = 1 := by
  unfold beta
  refine Eq.trans ?_ (hb (k % 2) (Int.emod_two_eq_zero_or_one k))
  apply sum_congr _ (fun _ _ => rfl)
  ext u
  simp only [parity, offsets, mem_filter, mem_Icc]
  omega

/-- The coefficient of a fine sample on the full grid. -/
def indicator (N : ℕ) (k : ℤ) : ℝ := if 0 ≤ k ∧ k < (N : ℤ) then 1 else 0

theorem fine_eq_sum (N K : ℕ) (f : ℤ → ℝ) :
    fine N f = ∑ k ∈ cover N K, indicator N k * f k := by
  simp only [fine, indicator, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  refine sum_nbij' (fun j => (j : ℤ)) Int.toNat ?_ ?_ ?_ ?_ (by intros; rfl)
  all_goals
    intro j hj
    simp only [cover, mem_filter, mem_Ico, mem_range] at hj ⊢
    omega

/-- The two coefficients agree everywhere except in the union of the end bands. -/
theorem indicator_eq_beta_off_bands {N K : ℕ} {b : ℤ → ℝ} (hb : Balanced K b)
    {k : ℤ} (hk : k ∉ bands N K) : indicator N k = beta N K b k := by
  simp only [bands, mem_union, mem_Ico] at hk
  by_cases hc : k ∈ cover N K
  · simp only [cover, mem_Ico] at hc
    rw [indicator, if_pos (by omega), beta_interior hb (by omega) (by omega)]
  · rw [beta_outside b hc, indicator]
    simp only [cover, mem_Ico] at hc
    exact if_neg (by omega)

/-- The signed coefficient in (10), including the common factor `1 / A`. -/
def weight (N K : ℕ) (A : ℝ) (b : ℤ → ℝ) (k : ℤ) : ℝ :=
  (indicator N k - beta N K b k) / A

/-- The short sum uses only the two end bands. -/
def sparse (N K : ℕ) (A : ℝ) (b f : ℤ → ℝ) : ℝ :=
  ∑ k ∈ bands N K, weight N K A b k * f k

/-- Formula (10). The coarse expansion is reindexed by (8) before cancellation. -/
theorem fine_sub_expanded {N K : ℕ} (hN : Even N) {b : ℤ → ℝ} (hb : Balanced K b)
    (A : ℝ) (f : ℤ → ℝ) :
    (1 / A) * fine N f - (1 / A) * expanded N K b f = sparse N K A b f := by
  rw [fine_eq_sum N K, expanded_eq_sum hN, mul_sum, mul_sum, ← sum_sub_distrib]
  calc
    _ = ∑ k ∈ cover N K, weight N K A b k * f k := by
      apply sum_congr rfl
      intro k _
      unfold weight
      ring
    _ = _ := by
      symm
      apply sum_subset (bands_subset N K)
      intro k _ hk
      simp [weight, indicator_eq_beta_off_bands hb hk]

theorem abs_beta_le (N K : ℕ) (b : ℤ → ℝ) (k : ℤ) :
    |beta N K b k| ≤ ∑ u ∈ offsets K, |b u| := by
  unfold beta
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _

theorem abs_weight_le {K : ℕ} {A : ℝ} (hA : 0 < A) {b : ℤ → ℝ}
    (hb : ∑ u ∈ offsets K, |b u| ≤ 3) (N : ℕ) (k : ℤ) :
    |weight N K A b k| ≤ 4 / A := by
  rw [weight, abs_div, abs_of_pos hA]
  apply div_le_div_of_nonneg_right _ hA.le
  have hi : |indicator N k| ≤ 1 := by
    unfold indicator
    split <;> norm_num
  have hβ := (abs_beta_le N K b k).trans hb
  exact (abs_sub _ _).trans (by linarith)

theorem sum_abs_weight_le {K : ℕ} {A : ℝ} (hA : 0 < A) {b : ℤ → ℝ}
    (hb : ∑ u ∈ offsets K, |b u| ≤ 3) (N : ℕ) :
    ∑ k ∈ bands N K, |weight N K A b k| ≤ 16 * K / A := by
  refine (sum_le_card_nsmul _ _ (4 / A) (fun k _ => abs_weight_le hA hb N k)).trans ?_
  rw [nsmul_eq_mul]
  have h : ((bands N K).card : ℝ) ≤ 4 * K := by exact_mod_cast card_bands_le N K
  refine (mul_le_mul_of_nonneg_right h (show 0 ≤ 4 / A by positivity)).trans ?_
  exact le_of_eq (by ring)

/-! ## Absolute error bounds on the whole integer line -/

/-- Include summability explicitly so that the bound cannot use the default value
of `tsum` for a divergent series. -/
def L1Bound (f : ℤ → ℝ) (C : ℝ) : Prop :=
  Summable (fun x => |f x|) ∧ ∑' x : ℤ, |f x| ≤ C

namespace L1Bound

variable {f g : ℤ → ℝ} {C D : ℝ}

theorem mono (hf : L1Bound f C) (h : C ≤ D) : L1Bound f D :=
  ⟨hf.1, hf.2.trans h⟩

theorem of_majorant (hg : Summable g) (hfg : ∀ x, |f x| ≤ g x) (hc : ∑' x, g x ≤ C) :
    L1Bound f C := by
  have hs := hg.of_nonneg_of_le (fun i => abs_nonneg (f i)) hfg
  exact ⟨hs, (hs.tsum_le_tsum hfg hg).trans hc⟩

theorem add (hf : L1Bound f C) (hg : L1Bound g D) :
    L1Bound (fun x => f x + g x) (C + D) := by
  apply of_majorant (hf.1.add hg.1) (fun x => abs_add_le (f x) (g x))
  rw [hf.1.tsum_add hg.1]
  exact add_le_add hf.2 hg.2

theorem mul (hf : L1Bound f C) {a : ℝ} (ha : 0 ≤ a) :
    L1Bound (fun x => a * f x) (a * C) := by
  unfold L1Bound
  simp only [abs_mul, abs_of_nonneg ha]
  refine ⟨hf.1.mul_left _, ?_⟩
  rw [hf.1.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hf.2 ha

theorem sum {ι : Type*} {s : Finset ι} {F : ι → ℤ → ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, L1Bound (F i) (c i)) :
    L1Bound (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, c i) := by
  have hs : ∀ i ∈ s, Summable (fun x => |F i x|) := fun i hi => (h i hi).1
  apply of_majorant (summable_sum hs) (fun x => abs_sum_le_sum_abs _ _)
  rw [Summable.tsum_finsetSum hs]
  exact sum_le_sum fun i hi => (h i hi).2

theorem sum_const {ι : Type*} {s : Finset ι} {F : ι → ℤ → ℝ}
    (h : ∀ i ∈ s, L1Bound (F i) C) :
    L1Bound (fun x => ∑ i ∈ s, F i x) (s.card * C) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using sum (c := fun _ => C) h

end L1Bound

/-! ## Error of the parity correction -/

/-- Mask restricted to one residue class, including its zero values on the other. -/
def residue (r : ℤ) (f : ℤ → ℝ) : ℤ → ℝ := Set.indicator {u : ℤ | u % 2 = r} f

theorem residue_summable {f : ℤ → ℝ} (hf : Summable f) (r : ℤ) :
    Summable (residue r f) := hf.indicator _

theorem residue_tsum {K : ℕ} {d : ℤ → ℝ} (hd : ∀ u ∉ offsets K, d u = 0) (r : ℤ) :
    ∑' u, residue r d u = ∑ u ∈ parity K r, d u := by
  rw [tsum_eq_sum (s := offsets K) (fun u hu => by simp [residue, hd u hu]),
    parity, sum_filter]
  simp [residue, Set.indicator_apply]

theorem L1Bound.abs_tsum {f : ℤ → ℝ} {C : ℝ} (hf : L1Bound f C) :
    |∑' u, f u| ≤ C := by
  have hs : Summable (fun u => ‖f u‖) := by simpa only [Real.norm_eq_abs] using hf.1
  refine le_trans ?_ hf.2
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs

theorem residue_error {d c : ℤ → ℝ} {η : ℝ} (hd : Summable d) (hc : Summable c)
    (hdc : L1Bound (fun u => d u - c u) η) (r : ℤ) :
    |(∑' u, residue r d u) - ∑' u, residue r c u| ≤ η := by
  rw [← (residue_summable hd r).tsum_sub (residue_summable hc r)]
  apply L1Bound.abs_tsum
  refine L1Bound.of_majorant hdc.1 ?_ hdc.2
  intro u
  simp only [residue, Set.indicator_apply, Set.mem_ofPred_eq]
  split <;> simp

/-- Each corrected entry changes by at most `2η`, provided (5) and the initial
approximation error hold. -/
theorem normalize_change {K : ℕ} (hK : 0 < K) {d c : ℤ → ℝ} {η : ℝ}
    (hd : ∀ u ∉ offsets K, d u = 0) (hc : Summable c)
    (hdc : L1Bound (fun u => d u - c u) η) {r : ℤ} (hr : r = 0 ∨ r = 1)
    (hp : |(∑' u, residue r c u) - 1| ≤ η) :
    |normalize K d r - d r| ≤ 2 * η := by
  have he := residue_error (summable_of_ne_finset_zero hd) hc hdc r
  rw [residue_tsum hd] at he
  rw [normalize_rep hK d hr, show d r + 1 - ∑ u ∈ parity K r, d u - d r =
      1 - ∑ u ∈ parity K r, d u by ring, abs_sub_comm]
  refine (abs_sub_le _ (∑' u, residue r c u) _).trans ?_
  linarith only [he, hp]

/-- The total change in the two entries is at most `4η`. -/
theorem normalize_l1_change {K : ℕ} (hK : 0 < K) {d c : ℤ → ℝ} {η : ℝ}
    (hd : ∀ u ∉ offsets K, d u = 0) (hc : Summable c)
    (hdc : L1Bound (fun u => d u - c u) η)
    (hp : ∀ r : ℤ, r = 0 ∨ r = 1 → |(∑' u, residue r c u) - 1| ≤ η) :
    L1Bound (fun u => normalize K d u - d u) (4 * η) := by
  have hs : ∀ u ∉ ({0, 1} : Finset ℤ), |normalize K d u - d u| = 0 := by
    intro u hu
    simp only [mem_insert, mem_singleton, not_or] at hu
    by_cases h : u ∈ offsets K
    · rw [normalize_other d h hu.1 hu.2, sub_self, abs_zero]
    · simp [normalize, h, hd u h]
  refine ⟨summable_of_ne_finset_zero hs, ?_⟩
  rw [tsum_eq_sum hs, sum_pair (by decide : (0 : ℤ) ≠ 1)]
  have h := fun r hr => normalize_change hK hd hc hdc hr (hp r hr)
  linarith only [h 0 (Or.inl rfl), h 1 (Or.inr rfl)]

/-- Quantitative error in (6) on all integer indices, including the two tails. -/
theorem normalize_l1 {K : ℕ} (hK : 0 < K) {d c : ℤ → ℝ} {η : ℝ}
    (hd : ∀ u ∉ offsets K, d u = 0) (hc : Summable c)
    (hdc : L1Bound (fun u => d u - c u) η)
    (hp : ∀ r : ℤ, r = 0 ∨ r = 1 → |(∑' u, residue r c u) - 1| ≤ η) :
    L1Bound (fun u => normalize K d u - c u) (5 * η) := by
  have ht := (normalize_l1_change hK hd hc hdc hp).add hdc
  simp only [sub_add_sub_cancel] at ht
  exact ht.mono (by linarith)

/-- If the original, untruncated mask is nonnegative, the two estimates (5)
bound its total absolute mass by `2 + 2η`. -/
theorem original_l1 {c : ℤ → ℝ} {η : ℝ} (hc : Summable c) (hpos : ∀ u, 0 ≤ c u)
    (hp : ∀ r : ℤ, r = 0 ∨ r = 1 → |(∑' u, residue r c u) - 1| ≤ η) :
    L1Bound c (2 + 2 * η) := by
  refine ⟨hc.abs, ?_⟩
  have he : (∑' u, |c u|) = (∑' u, residue 0 c u) + ∑' u, residue 1 c u := by
    rw [← (residue_summable hc 0).tsum_add (residue_summable hc 1)]
    apply tsum_congr
    intro u
    rcases Int.emod_two_eq_zero_or_one u with h | h <;>
      simp [residue, Set.indicator_apply, h, abs_of_nonneg (hpos u)]
  rw [he]
  linarith only [(abs_le.mp (hp 0 (Or.inl rfl))).2, (abs_le.mp (hp 1 (Or.inr rfl))).2]

/-- All three conclusions of (6) from its approximation and parity hypotheses. -/
theorem normalize_spec {K : ℕ} (hK : 0 < K) {d c : ℤ → ℝ} {η : ℝ}
    (hd : ∀ u ∉ offsets K, d u = 0) (hc : Summable c) (hpos : ∀ u, 0 ≤ c u)
    (hdc : L1Bound (fun u => d u - c u) η)
    (hp : ∀ r : ℤ, r = 0 ∨ r = 1 → |(∑' u, residue r c u) - 1| ≤ η)
    (hη : 7 * η ≤ 1) :
    Balanced K (normalize K d) ∧
      L1Bound (fun u => normalize K d u - c u) (5 * η) ∧
      (∑ u ∈ offsets K, |normalize K d u|) ≤ 2 + 7 * η ∧
      (∑ u ∈ offsets K, |normalize K d u|) ≤ 3 := by
  have he := normalize_l1 hK hd hc hdc hp
  have hm := he.add (original_l1 hc hpos hp)
  simp only [sub_add_cancel] at hm
  have h : (∑ u ∈ offsets K, |normalize K d u|) ≤ 2 + 7 * η := by
    exact (hm.1.sum_le_tsum _ (fun _ _ => abs_nonneg _)).trans (hm.2.trans (by linarith))
  exact ⟨normalize_balanced hK d, he, h, by linarith⟩

/-! ## Propagation between levels -/

/-- The exact finite-layer telescoping identity, with `R i` the refinement of
`E i` expressed on the grid of level `i + 1`. -/
theorem telescope (J : ℕ) (E R : ℕ → ℝ) (g : ℝ) :
    E 0 + ∑ i ∈ range J, (E (i + 1) - R i) - g =
      (E J - g) + ∑ i ∈ range J, (E i - R i) := by
  have h := sum_range_sub E J
  simp only [sum_sub_distrib] at h ⊢
  linear_combination h

/-- The errors may vary with the level. The conclusion includes absolute
summability of the final error. -/
theorem telescope_l1 {J : ℕ} {E R : ℕ → ℤ → ℝ} {g : ℤ → ℝ} {C : ℝ} {c : ℕ → ℝ}
    (htop : L1Bound (fun x => E J x - g x) C)
    (hstep : ∀ i ∈ range J, L1Bound (fun x => E i x - R i x) (c i)) :
    L1Bound (fun x => E 0 x + ∑ i ∈ range J, (E (i + 1) x - R i x) - g x)
      (C + ∑ i ∈ range J, c i) := by
  have h := htop.add (L1Bound.sum (F := fun i x => E i x - R i x) hstep)
  convert h using 1
  funext x
  exact telescope J (fun i => E i x) (fun i => R i x) (g x)

/-- The first inequality of (9) follows by summing the individual errors in (7).
The sample families are indexed by evaluation point, then by grid coordinate. -/
theorem refinement_l1 {N K : ℕ} (hN : Even N) {A η s : ℝ} (hA : 0 < A)
    {b : ℤ → ℝ} {F G : ℤ → ℤ → ℝ}
    (h : ∀ j ∈ range (N / 2), L1Bound
      (fun x => F x j - ∑ u ∈ offsets K, b u * G x (2 * (j : ℤ) + u)) (7 * η * (1 + s))) :
    L1Bound (fun x => (1 / A) * fine (N / 2) (F x) - (1 / A) * expanded N K b (G x))
      (7 * η * N / (2 * A) * (1 + s)) := by
  have ht := (L1Bound.sum_const
    (F := fun (j : ℕ) x => F x j - ∑ u ∈ offsets K, b u * G x (2 * (j : ℤ) + u)) h).mul
      (show 0 ≤ 1 / A by positivity)
  simp only [sum_sub_distrib, mul_sub, card_range, Nat.cast_div_charZero hN.two_dvd,
    Nat.cast_ofNat] at ht
  refine ht.mono ?_
  exact le_of_eq (by ring)

/-- Numerical part of (9), using the grid relation `N * s = A * L` and the lower
width bound. The weak lower bound suffices. -/
theorem refinement_cost {N : ℕ} {A L η s : ℝ} (hA : 1 ≤ A) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hs : 1 / (4 * A) ≤ s) (hgrid : (N : ℝ) * s = A * L) :
    7 * η * N / (2 * A) * (1 + s) ≤ 18 * A * L * η := by
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have h1 := (div_le_iff₀ (by positivity : 0 < 4 * A)).mp hs
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) N)
  have h3 := mul_le_mul_of_nonneg_right hA (show 0 ≤ A * L by positivity)
  have h4 : 7 * (N : ℝ) * (1 + s) ≤ 36 * A * A * L := by
    have h5 := congrArg (fun t : ℝ => t * (4 * A)) hgrid
    linarith only [h2, h3, h5, hgrid, show 0 ≤ A * A * L by positivity]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * A)]
  linarith only [mul_le_mul_of_nonneg_right h4 hη]

/-! ## The dyadic sequence of levels -/

/-- Number of samples at level `i`. -/
def count (A i : ℕ) : ℕ := A * 2 ^ i

theorem count_succ (A i : ℕ) : count A (i + 1) = count A i * 2 := by
  rw [count, count, pow_succ, mul_assoc]

theorem count_even (A i : ℕ) : Even (count A (i + 1)) := by
  rw [count_succ, Nat.even_iff]
  omega

theorem half_count (A i : ℕ) : count A (i + 1) / 2 = count A i := by
  rw [count_succ]
  omega

/-- The full, uncompressed layer `E i` in (2). -/
def layer (A : ℕ) (F : ℕ → ℤ → ℤ → ℝ) (i : ℕ) (x : ℤ) : ℝ :=
  (1 / (A : ℝ)) * fine (count A i) (F i x)

/-- The refinement of layer `i` expressed in the samples of layer `i + 1`. -/
def refined (A K : ℕ) (b : ℤ → ℝ) (F : ℕ → ℤ → ℤ → ℝ) (i : ℕ) (x : ℤ) : ℝ :=
  (1 / (A : ℝ)) * expanded (count A (i + 1)) K b (F (i + 1) x)

/-- The coarse layer and the `J` short boundary sums, with no full fine layer. -/
def approximation (A K J : ℕ) (b : ℤ → ℝ) (F : ℕ → ℤ → ℤ → ℝ) (x : ℤ) : ℝ :=
  layer A F 0 x + ∑ i ∈ range J, sparse (count A (i + 1)) K A b (F (i + 1) x)

theorem approximation_eq {K : ℕ} {b : ℤ → ℝ} (hb : Balanced K b)
    (A J : ℕ) (F : ℕ → ℤ → ℤ → ℝ) (x : ℤ) :
    approximation A K J b F x = layer A F 0 x +
      ∑ i ∈ range J, (layer A F (i + 1) x - refined A K b F i x) := by
  unfold approximation
  congr 1
  apply sum_congr rfl
  intro i _
  exact (fine_sub_expanded (count_even A i) hb _ _).symm

/-- The bound from (3) and (9) for the explicit sparse expansion. -/
theorem approximation_l1 {A K J : ℕ} {b : ℤ → ℝ} (hb : Balanced K b)
    {F : ℕ → ℤ → ℤ → ℝ} {g : ℤ → ℝ} {L η : ℝ}
    (htop : L1Bound (fun x => layer A F J x - g x) (20 * A * L * η))
    (hstep : ∀ i ∈ range J, L1Bound (fun x => layer A F i x - refined A K b F i x)
      (18 * A * L * η)) :
    L1Bound (fun x => approximation A K J b F x - g x) ((20 + 18 * J) * A * L * η) := by
  simp only [approximation_eq hb]
  have h := telescope_l1 (E := layer A F) (R := refined A K b F)
    (c := fun _ => 18 * A * L * η) htop hstep
  refine h.mono ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Starting directly from the single-center bounds (7), this supplies each
layer hypothesis of `approximation_l1`. -/
theorem layer_l1 {A K i : ℕ} (hA : 0 < A) {b : ℤ → ℝ} {F : ℕ → ℤ → ℤ → ℝ}
    {L s η : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hs : 1 / (4 * (A : ℝ)) ≤ s) (hgrid : (count A (i + 1) : ℝ) * s = A * L)
    (h : ∀ j ∈ range (count A i), L1Bound
      (fun x => F i x j - ∑ u ∈ offsets K, b u * F (i + 1) x (2 * (j : ℤ) + u))
      (7 * η * (1 + s))) :
    L1Bound (fun x => layer A F i x - refined A K b F i x) (18 * A * L * η) := by
  have he := refinement_l1 (count_even A i) (A := A) (K := K) (b := b)
    (F := F i) (G := F (i + 1)) (η := η) (s := s) (by positivity)
    (by rw [half_count]; exact h)
  rw [half_count] at he
  exact he.mono (refinement_cost (by exact_mod_cast hA) hL hη hs hgrid)

/-- Total number of summands in the displayed expansion, retaining the level as
part of the index and counting each grid point only once on its own level. -/
theorem total_card_le (A K J : ℕ) :
    count A 0 + ∑ i ∈ range J, (bands (count A (i + 1)) K).card ≤ A + 4 * K * J := by
  have h := sum_le_sum (s := range J) (fun i _ => card_bands_le (count A (i + 1)) K)
  simp only [sum_const, card_range, smul_eq_mul] at h
  rw [count, pow_zero, mul_one, mul_comm (4 * K)]
  exact Nat.add_le_add_left h A

/-- Total absolute weight bound when `K = A²`, including the coarse terms. -/
theorem total_weight_le {A : ℕ} (hA : 0 < A) {b : ℤ → ℝ}
    (hb : ∑ u ∈ offsets (A ^ 2), |b u| ≤ 3) (J : ℕ) :
    (∑ _j ∈ range (count A 0), |1 / (A : ℝ)|) +
      (∑ i ∈ range J, ∑ k ∈ bands (count A (i + 1)) (A ^ 2),
        |weight (count A (i + 1)) (A ^ 2) A b k|) ≤ 1 + 16 * A * J := by
  have ha : 0 < (A : ℝ) := by positivity
  have h := sum_le_sum (s := range J)
    (fun i _ => sum_abs_weight_le ha hb (count A (i + 1)))
  rw [sum_const, card_range, nsmul_eq_mul, count, pow_zero, mul_one, abs_of_pos (by positivity)]
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow] at h
  refine (add_le_add le_rfl h).trans ?_
  exact le_of_eq (by field_simp)

/-! ## Relative accuracy for a length bounded by a power of two -/

/-- A polynomial prefactor can use half the available exponent once `m ≥ 64`. -/
theorem polynomial_le_pow {m : ℕ} (hm : 64 ≤ m) :
    20 * m * (m + 1) ≤ 2 ^ (m / 2) := by
  have h (k : ℕ) (hk : 32 ≤ k) : 20 * (2 * k + 1) * (2 * k + 2) ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      nlinarith
  refine le_trans ?_ (h (m / 2) (by omega))
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 20 (by omega)) (by omega)

/-- The natural length of the dyadic refinement satisfies the required level
bound whenever `2 * A ≤ m` and `L ≤ 2^b`. -/
theorem levels_le {A L b m : ℕ} (hA : 2 * A ≤ m) (hL : L ≤ 2 ^ b) :
    Nat.clog 2 (2 * A * L) ≤ b + 1 + Nat.clog 2 m := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, pow_succ, mul_comm (2 ^ b * 2)]
  exact Nat.mul_le_mul (hA.trans (Nat.le_pow_clog (by decide) _))
    (hL.trans (by omega))

theorem levels_product_le {b J m : ℕ} (hJ : J ≤ b + 1 + Nat.clog 2 m) :
    J ≤ (b + 1) * (m + 1) := by
  have h : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow (show m < 2 ^ m from Nat.lt_two_pow_self).le
  nlinarith

/-- With `m ≥ 64 ⌈log₂(b+1)⌉`, the mask size and number of levels use at most
`m` bits of the precision budget. The weaker upper bound `A ≤ m` suffices. -/
theorem coefficient_le_pow {b J A m : ℕ} (hb : 4 ≤ b)
    (hm : 64 * Nat.clog 2 (b + 1) ≤ m) (hA : A ≤ m) (hJ : J ≤ (b + 1) * (m + 1)) :
    (20 + 18 * J) * A ≤ 2 ^ m := by
  have h₀ := Nat.clog_pos (by decide : 1 < 2) (show 1 < b + 1 by omega)
  have hm' : 64 ≤ m := by omega
  have hj : 20 + 18 * J ≤ 20 * ((b + 1) * (m + 1)) := by nlinarith
  calc
    _ ≤ 20 * ((b + 1) * (m + 1)) * m := Nat.mul_le_mul hj hA
    _ = 20 * m * (m + 1) * (b + 1) := by ring
    _ ≤ 2 ^ (m / 2) * 2 ^ Nat.clog 2 (b + 1) :=
      Nat.mul_le_mul (polynomial_le_pow hm') (Nat.le_pow_clog (by decide) _)
    _ ≤ 2 ^ m := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The relative accuracy budget, with the factor `L` retained on both sides. -/
theorem relative_cost {b J A m : ℕ} {L : ℝ} (hb : 4 ≤ b)
    (hm : 64 * Nat.clog 2 (b + 1) ≤ m) (hA : A ≤ m) (hJ : J ≤ (b + 1) * (m + 1))
    (hL : 0 ≤ L) :
    (20 + 18 * J) * A * L * ((2 : ℝ) ^ (3 * m))⁻¹ ≤ L * ((2 : ℝ) ^ (2 * m))⁻¹ := by
  have hc : (20 + 18 * (J : ℝ)) * A ≤ 2 ^ m := by
    exact_mod_cast coefficient_le_pow hb hm hA hJ
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hL)
    (show 0 ≤ ((2 : ℝ) ^ (3 * m))⁻¹ by positivity)).trans ?_
  rw [show 3 * m = m + 2 * m by omega, pow_add, mul_inv]
  exact le_of_eq (by field_simp)

/-- With the specified precision, the dyadic approximation has relative
`ℓ¹` error at most `2^(-2m)`. -/
theorem approximation_relative {bits A K J m : ℕ} {b : ℤ → ℝ} (hb : Balanced K b)
    {F : ℕ → ℤ → ℤ → ℝ} {g : ℤ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hbits : 4 ≤ bits) (hm : 64 * Nat.clog 2 (bits + 1) ≤ m)
    (hA : A ≤ m) (hJ : J ≤ (bits + 1) * (m + 1))
    (htop : L1Bound (fun x => layer A F J x - g x) (20 * A * L * ((2 : ℝ) ^ (3 * m))⁻¹))
    (hstep : ∀ i ∈ range J, L1Bound (fun x => layer A F i x - refined A K b F i x)
      (18 * A * L * ((2 : ℝ) ^ (3 * m))⁻¹)) :
    L1Bound (fun x => approximation A K J b F x - g x) (L * ((2 : ℝ) ^ (2 * m))⁻¹) :=
  (approximation_l1 hb htop hstep).mono (relative_cost hbits hm hA hJ hL)

end

end DLog.Boundary
