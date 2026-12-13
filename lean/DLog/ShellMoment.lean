import DLog.BallInterpolation

/-!
# Moments of the Lagrange weights at one

At each degree we add the contributions of all nodes before taking the norm.
For nodes in the unit interval the resulting moments are nonnegative and the
sum of the node values controls their growth. In particular this bound does
not require an inverse separation factor.
-/

namespace DLog.ShellMoment

open Finset

noncomputable section

section Moments

variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {x : ι → ℝ}

/-- Lagrange weight at one for a variable finite set of nodes. -/
def nodeWeight (S : Finset ι) (x : ι → ℝ) (i : ι) : ℝ :=
  ∏ l ∈ S.erase i, (1 - x l) / (x i - x l)

/-- Moment of degree `S.card - 1 + r`. -/
def moment (S : Finset ι) (x : ι → ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ S, x i ^ (S.card - 1 + r) * nodeWeight S x i

open Polynomial in
theorem basis_at_one (S : Finset ι) (x : ι → ℝ) (i : ι) :
    eval (1 : ℝ) (Lagrange.basis S x i) = nodeWeight S x i := by
  rw [Lagrange.basis, eval_prod, nodeWeight]
  refine prod_congr rfl fun l _ => ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, div_eq_mul_inv,
    mul_comm]

open Polynomial in
theorem monomial_exact (hx : Set.InjOn x S) {s : ℕ} (hs : s < S.card) :
    ∑ i ∈ S, x i ^ s * nodeWeight S x i = 1 := by
  have hdeg : ((X : ℝ[X]) ^ s).degree < S.card := by
    rw [degree_X_pow]
    exact_mod_cast hs
  have h := congrArg (eval (1 : ℝ)) (Lagrange.eq_interpolate hx hdeg)
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, eval_X_pow,
    basis_at_one, one_pow] using h.symm

theorem moment_zero (hx : Set.InjOn x S) (hS : S.Nonempty) : moment S x 0 = 1 := by
  unfold moment
  exact monomial_exact hx (by have := hS.card_pos; omega)

theorem moment_singleton (x : ι → ℝ) (j : ι) (r : ℕ) :
    moment {j} x r = x j ^ r := by
  simp [moment, nodeWeight]

/-- Removing a node cancels exactly one denominator in the weight. -/
theorem weight_erase (hx : Set.InjOn x S) {j i : ι} (hj : j ∈ S) (hi : i ∈ S.erase j) :
    nodeWeight S x i * (x i - x j) = (1 - x j) * nodeWeight (S.erase j) x i := by
  obtain ⟨hne, hi'⟩ := mem_erase.mp hi
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hne.symm, hj⟩
  have hdiff := sub_ne_zero.mpr (hx.ne hi' hj hne)
  unfold nodeWeight
  rw [← prod_erase_mul _ _ hj', mul_assoc, div_mul_cancel₀ _ hdiff, erase_right_comm,
    mul_comm]

/-- One step of the moment recurrence. It also holds for a singleton since
the contribution of the empty set is zero. -/
theorem moment_succ (hx : Set.InjOn x S) {j : ι} (hj : j ∈ S) (r : ℕ) :
    moment S x (r + 1) =
      (1 - x j) * moment (S.erase j) x (r + 1) + x j * moment S x r := by
  rw [← sub_eq_iff_eq_add]
  unfold moment
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  calc
    _ = ∑ i ∈ S, x i ^ (S.card - 1 + r) * (nodeWeight S x i * (x i - x j)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← Nat.add_assoc, pow_succ]
      ring
    _ = ∑ i ∈ S.erase j, x i ^ (S.card - 1 + r) * (nodeWeight S x i * (x i - x j)) := by
      rw [← add_sum_erase _ _ hj, sub_self, mul_zero, mul_zero, zero_add]
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      have hcard := one_lt_card.mpr
        ⟨i, (mem_erase.mp hi).2, j, hj, (mem_erase.mp hi).1⟩
      have he : (S.erase j).card - 1 + (r + 1) = S.card - 1 + r := by
        rw [card_erase_of_mem hj]
        omega
      rw [weight_erase hx hj hi, he]
      ring

/-- A stronger estimate than the maximum-node bound. The moment cannot
exceed the corresponding power of the sum of the nodes. -/
theorem moment_bounds (hx : Set.InjOn x S) (hu : ∀ i ∈ S, x i ∈ Set.Icc (0 : ℝ) 1)
    (r : ℕ) : 0 ≤ moment S x r ∧ moment S x r ≤ (∑ i ∈ S, x i) ^ r := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
    simp only [moment, sum_empty, le_refl, true_and]
    exact pow_nonneg le_rfl _
  | @insert j S hj ih =>
    have hx' : Set.InjOn x S := hx.mono (by exact_mod_cast subset_insert j S)
    have hu' : ∀ i ∈ S, x i ∈ Set.Icc (0 : ℝ) 1 :=
      fun i hi => hu i (mem_insert_of_mem hi)
    have hj' := mem_insert_self j S
    have hxj := hu j hj'
    have hs : 0 ≤ ∑ i ∈ S, x i := sum_nonneg fun i hi => (hu' i hi).1
    induction r with
    | zero => rw [moment_zero hx ⟨j, hj'⟩, pow_zero]; exact ⟨zero_le_one, le_rfl⟩
    | succ r hr =>
      have hd := ih hx' hu' (r + 1)
      rw [moment_succ hx hj', erase_insert hj]
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hxj.2) hd.1) (mul_nonneg hxj.1 hr.1)
      · have hpow : (∑ i ∈ S, x i) ^ r ≤ (∑ i ∈ insert j S, x i) ^ r := by
          rw [sum_insert hj]
          exact pow_le_pow_left₀ hs (le_add_of_nonneg_left hxj.1) _
        have hd' := (mul_le_of_le_one_left hd.1 (sub_le_self 1 hxj.1)).trans hd.2
        rw [pow_succ'] at hd'
        refine (add_le_add (hd'.trans (mul_le_mul_of_nonneg_left hpow hs))
          (mul_le_mul_of_nonneg_left hr.2 hxj.1)).trans_eq ?_
        rw [← add_mul, sum_insert hj, pow_succ', add_comm (∑ i ∈ S, x i)]

theorem moment_bound (hx : Set.InjOn x S) {ρ : ℝ} (hρ : ρ ≤ 1)
    (hu : ∀ i ∈ S, x i ∈ Set.Icc (0 : ℝ) ρ) (r : ℕ) :
    |moment S x r| ≤ ((S.card : ℝ) * ρ) ^ r := by
  have h := moment_bounds hx (fun i hi => ⟨(hu i hi).1, (hu i hi).2.trans hρ⟩) r
  rw [abs_of_nonneg h.1]
  refine h.2.trans (pow_le_pow_left₀ (sum_nonneg fun i hi => (hu i hi).1) ?_ _)
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i hi => (hu i hi).2

end Moments

/-! ## The weights of the interpolation module -/

open BallInterpolation

variable {N : ℕ} {x : Index N → ℝ} {ρ R B C : ℝ} {a : ℕ → ℂ}

/-- Moment of degree `N + r` on the `N + 1` nodes of the estimator. -/
def powerMoment (x : Index N → ℝ) (r : ℕ) : ℝ :=
  moment univ x r

theorem powerMoment_eq (x : Index N → ℝ) (r : ℕ) :
    powerMoment x r = ∑ i, weight x i * x i ^ (N + r) := by
  rw [powerMoment, moment, card_univ, Fintype.card_fin, Nat.succ_sub_one]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem powerMoment_zero (hx : Function.Injective x) : powerMoment x 0 = 1 :=
  moment_zero hx.injOn univ_nonempty

theorem weighted_power_exact (hx : Function.Injective x) {s : ℕ} (hs : s ≤ N) :
    ∑ i, weight x i * x i ^ s = 1 := by
  have hl : s < (univ : Finset (Index N)).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans (monomial_exact hx.injOn hl)

theorem powerMoment_bounds (hx : Function.Injective x) (hu : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hR : ∑ i, x i ≤ R) (r : ℕ) :
    0 ≤ powerMoment x r ∧ powerMoment x r ≤ R ^ r := by
  have h := moment_bounds (S := univ) hx.injOn (fun i _ => hu i) r
  exact ⟨h.1, h.2.trans (pow_le_pow_left₀ (sum_nonneg fun i _ => (hu i).1) hR _)⟩

theorem sum_nodes_le (hu : ∀ i, x i ∈ Set.Icc (0 : ℝ) ρ) :
    ∑ i, x i ≤ ((N : ℝ) + 1) * ρ := by
  simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
    sum_le_card_nsmul univ x ρ (fun i _ => (hu i).2)

/-- Maximum-node version of the moment bound in the notation of
`DLog.BallInterpolation.weight`. -/
theorem weighted_power_bound (hx : Function.Injective x) (hρ : ρ ≤ 1)
    (hu : ∀ i, x i ∈ Set.Icc (0 : ℝ) ρ) (r : ℕ) :
    |∑ i, weight x i * x i ^ (N + r)| ≤ (((N : ℝ) + 1) * ρ) ^ r := by
  rw [← powerMoment_eq]
  simpa only [powerMoment, card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    moment_bound (S := univ) hx.injOn hρ (fun i _ => hu i) r

theorem estimate_monomial (x : Index N → ℝ) (r : ℕ) :
    estimate x (fun j => (x j : ℂ) ^ (N + r)) = (powerMoment x r : ℂ) := by
  rw [estimate, powerMoment_eq, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]

/-! ## Exact summation by degree -/

/-- A single power-series term after combining the nodes. Its first degree
is `N+1`. No absolute value is taken at an individual node. -/
def tailTerm (x : Index N → ℝ) (a : ℕ → ℂ) (r : ℕ) : ℂ :=
  a (N + (r + 1)) * (powerMoment x (r + 1) : ℂ)

/-- The identity only needs summability at the finitely many nodes. It does
not require convergence of the power series at one. -/
theorem series_error_eq (hx : Function.Injective x)
    (hs : ∀ i, Summable (fun s => a s * (x i : ℂ) ^ s)) :
    estimate x (fun i => series a (x i)) - ∑ s ∈ range (N + 1), a s =
      ∑' r, tailTerm x a r := by
  let g (i : Index N) (s : ℕ) := (a s * (x i : ℂ) ^ s) * ((weight x i : ℝ) : ℂ)
  have hg (i : Index N) (_ : i ∈ (univ : Finset (Index N))) : Summable (g i) :=
    (hs i).mul_right _
  have hfull : estimate x (fun i => series a (x i)) = ∑' s, ∑ i, g i s := by
    rw [estimate, Summable.tsum_finsetSum hg]
    exact sum_congr rfl fun i _ => ((hs i).tsum_mul_right _).symm
  have hhead : ∑ s ∈ range (N + 1), ∑ i, g i s = ∑ s ∈ range (N + 1), a s := by
    rw [sum_comm, ← truncation_one, ← exact_interpolation hx, estimate]
    simp only [truncation, sum_mul, g]
  rw [hfull, ← (summable_sum hg).sum_add_tsum_nat_add (N + 1), hhead, add_sub_cancel_left]
  apply tsum_congr
  intro r
  rw [tailTerm, ← estimate_monomial, estimate, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show r + (N + 1) = N + (r + 1) by omega]
  exact mul_assoc _ _ _

/-! ## Absolute convergence and the geometric estimate -/

private theorem product_bound {r : ℕ} {u v : ℂ} (hu : ‖u‖ ≤ C * B ^ r)
    (hv : ‖v‖ ≤ R ^ r) : ‖u * v‖ ≤ C * (R * B) ^ r := by
  rw [norm_mul]
  refine (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)).trans_eq ?_
  rw [mul_assoc, ← mul_pow, mul_comm B]

private theorem geometric_bound {g : ℕ → ℂ} {q : ℝ} (hq : 0 ≤ q) (hsmall : q < 1)
    (hg : ∀ r, ‖g r‖ ≤ C * q ^ (r + 1)) :
    Summable (fun r => ‖g r‖) ∧ (∑' r, ‖g r‖) ≤ C * q / (1 - q) := by
  have hm := (summable_geometric_of_lt_one hq hsmall).mul_left (C * q)
  have he (r : ℕ) : ‖g r‖ ≤ C * q * q ^ r := by
    rw [mul_assoc, ← pow_succ']
    exact hg r
  have hs := hm.of_nonneg_of_le (fun r => norm_nonneg (g r)) he
  refine ⟨hs, (hs.tsum_le_tsum he hm).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq hsmall, div_eq_mul_inv]

/-- A bound just on degrees strictly above `N` implies absolute convergence
at each node. The first `N+1` coefficients are unrestricted. -/
theorem series_summable {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (huR : u ≤ R)
    (hB : 0 ≤ B) (hsmall : R * B < 1)
    (ha : ∀ r : ℕ, 0 < r → ‖a (N + r)‖ ≤ C * B ^ r) :
    Summable (fun s => ‖a s * (u : ℂ) ^ s‖) := by
  let g (r : ℕ) := a (r + (N + 1)) * (u : ℂ) ^ (r + (N + 1))
  have he (r : ℕ) : ‖g r‖ ≤ C * (R * B) ^ (r + 1) := by
    unfold g
    rw [show r + (N + 1) = N + (r + 1) by omega]
    apply product_bound (ha _ (Nat.succ_pos r))
    rw [norm_pow, Complex.norm_of_nonneg hu.1, pow_add]
    exact (mul_le_of_le_one_left (pow_nonneg hu.1 _) (pow_le_one₀ hu.1 hu.2)).trans
      (pow_le_pow_left₀ hu.1 huR _)
  exact (summable_nat_add_iff (N + 1)).mp
    (geometric_bound (mul_nonneg (hu.1.trans huR) hB) hsmall he).1

/-- Absolute sum after adding the contributions of all nodes at each degree.
The individual Lagrange weights need not be small. -/
theorem tail_bound (hx : Function.Injective x) (hu : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hR : ∑ i, x i ≤ R) (hB : 0 ≤ B) (hsmall : R * B < 1)
    (ha : ∀ r : ℕ, 0 < r → ‖a (N + r)‖ ≤ C * B ^ r) :
    Summable (fun r => ‖tailTerm x a r‖) ∧
      (∑' r, ‖tailTerm x a r‖) ≤ C * (R * B) / (1 - R * B) := by
  have hR₀ := (sum_nonneg (s := univ) fun i _ => (hu i).1).trans hR
  refine geometric_bound (mul_nonneg hR₀ hB) hsmall fun r => ?_
  unfold tailTerm
  apply product_bound (ha _ (Nat.succ_pos r))
  have hm := powerMoment_bounds hx hu hR (r + 1)
  rw [Complex.norm_of_nonneg hm.1]
  exact hm.2

/-- The error bound depends on a bound for the sum of the nodes. -/
theorem series_error_le_of_sum (hx : Function.Injective x) (hu : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hR : ∑ i, x i ≤ R) (hB : 0 ≤ B) (hsmall : R * B < 1)
    (ha : ∀ r : ℕ, 0 < r → ‖a (N + r)‖ ≤ C * B ^ r) :
    ‖estimate x (fun i => series a (x i)) - ∑ s ∈ range (N + 1), a s‖ ≤
      C * (R * B) / (1 - R * B) := by
  have hs (i : Index N) := series_summable (hu i)
    ((single_le_sum (fun j _ => (hu j).1) (mem_univ i)).trans hR) hB hsmall ha
  have ht := tail_bound hx hu hR hB hsmall ha
  rw [series_error_eq hx (fun i => (hs i).of_norm)]
  exact (norm_tsum_le_tsum_norm ht.1).trans ht.2

/-- For `N+1` nodes in `[0, ρ]`, use `(N+1) ρ B` as the geometric ratio. -/
theorem series_error_le (hx : Function.Injective x) (hρ : ρ ≤ 1)
    (hu : ∀ i, x i ∈ Set.Icc (0 : ℝ) ρ) (hB : 0 ≤ B)
    (hsmall : ((N : ℝ) + 1) * ρ * B < 1)
    (ha : ∀ r : ℕ, 0 < r → ‖a (N + r)‖ ≤ C * B ^ r) :
    ‖estimate x (fun i => series a (x i)) - ∑ s ∈ range (N + 1), a s‖ ≤
      C * (((N : ℝ) + 1) * ρ * B) / (1 - ((N : ℝ) + 1) * ρ * B) :=
  series_error_le_of_sum hx (fun i => ⟨(hu i).1, (hu i).2.trans hρ⟩)
    (sum_nodes_le hu) hB hsmall ha

/-- Direct form for an arbitrary function represented by the series at the
nodes. Only the sampled values of `f` matter. -/
theorem interpolation_error {f : ℝ → ℂ} (hx : Function.Injective x) (hρ : ρ ≤ 1)
    (hu : ∀ i, x i ∈ Set.Icc (0 : ℝ) ρ)
    (hsmall : ((N : ℝ) + 1) * ρ * B < 1)
    (ha : ∀ r : ℕ, ‖a (N + r)‖ ≤ C * B ^ r)
    (hf : ∀ i, f (x i) = series a (x i)) :
    ‖(∑ i, ((weight x i : ℝ) : ℂ) * f (x i)) - ∑ s ∈ range (N + 1), a s‖ ≤
      C * (((N : ℝ) + 1) * ρ * B) / (1 - ((N : ℝ) + 1) * ρ * B) := by
  have he : ∑ i, ((weight x i : ℝ) : ℂ) * f (x i) = estimate x (fun i => series a (x i)) := by
    unfold estimate
    exact sum_congr rfl fun i _ => by rw [hf, mul_comm]
  rw [he]
  by_cases hB : 0 ≤ B
  · exact series_error_le hx hρ hu hB hsmall (fun r _ => ha r)
  · have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (ha 0)
    have hCB : 0 ≤ C * B := by simpa using (norm_nonneg _).trans (ha 1)
    have hzero : C = 0 := by
      rcases hC.eq_or_lt with h | h
      · exact h.symm
      · exact False.elim ((mul_neg_of_pos_of_neg h (not_le.mp hB)).not_ge hCB)
    have ha' : ∀ r : ℕ, 0 < r → ‖a (N + r)‖ ≤ (0 : ℝ) * (0 : ℝ) ^ r :=
      fun r _ => by simpa only [hzero, zero_mul] using ha r
    simpa only [hzero, zero_mul, zero_div] using
      series_error_le hx hρ hu (le_refl (0 : ℝ)) (by simp) ha'

/-! ## Approximate samples and moving nodes -/

variable {z : Index N → ℝ} {v : Index N → ℂ} {σ ε A : ℝ}

/-- Only the error in the supplied samples is multiplied by the absolute
weight sum. The analytic tail is bounded after summation over the nodes. -/
theorem sampled_error (hx : Separated x σ) (hR : ∑ i, x i ≤ R)
    (hB : 0 ≤ B) (hsmall : R * B < 1)
    (ha : ∀ r : ℕ, 0 < r → ‖a (N + r)‖ ≤ C * B ^ r)
    (hv : ∀ i, ‖v i - series a (x i)‖ ≤ ε) :
    ‖estimate x v - ∑ s ∈ range (N + 1), a s‖ ≤
      amplification N σ * ε + C * (R * B) / (1 - R * B) := by
  have hu (i : Index N) : x i ∈ Set.Icc (0 : ℝ) 1 := ⟨(hx.mem i).1.le, (hx.mem i).2.le⟩
  have he := series_error_le_of_sum hx.injective hu hR hB hsmall ha
  refine (norm_sub_le_norm_sub_add_norm_sub _ (estimate x (fun i => series a (x i))) _).trans
    (add_le_add ?_ he)
  rw [estimate, estimate, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hx.sum_weight_le
    ((norm_nonneg _).trans (hv 0))))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

private theorem half_slope (N : ℕ) :
    HasSum (fun r : ℕ => ((N : ℝ) + 1 + r) * (1 / 2 : ℝ) ^ r) (2 * (N + 2)) := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hd := hasSum_coe_mul_geometric_of_norm_lt_one
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  convert! ((hg.mul_left ((N : ℝ) + 1)).add hd) using 1
  · funext r
    ring
  · ring

/-- Control moving a sample from `u` to `v` using a bound `A` on the
first `N+1` coefficients and the geometric growth of the remaining ones. -/
theorem series_lipschitz {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (huR : u ≤ R) (hvR : v ≤ R)
    (hB : 0 ≤ B) (hsmall : R * B ≤ 1 / 2)
    (hA : ∑ s ∈ range (N + 1), ‖a s‖ ≤ A)
    (ha : ∀ r : ℕ, 0 < r → ‖a (N + r)‖ ≤ C * B ^ r) :
    ‖series a u - series a v‖ ≤
      (N * A + 2 * (N + 2) * (C * B)) * |u - v| := by
  have hCB : 0 ≤ C * B := by simpa using (norm_nonneg _).trans (ha 1 (by decide))
  have hq : R * B < 1 := hsmall.trans_lt (by norm_num)
  let g (t : ℝ) (s : ℕ) := a s * (t : ℂ) ^ s
  have hs : Summable (fun s => g u s - g v s) :=
    (series_summable hu huR hB hq ha).of_norm.sub (series_summable hv hvR hB hq ha).of_norm
  have he : series a u - series a v = (truncation N a u - truncation N a v) +
      ∑' r : ℕ, (g u (r + (N + 1)) - g v (r + (N + 1))) := by
    rw [series, series, ← (series_summable hu huR hB hq ha).of_norm.tsum_sub
      (series_summable hv hvR hB hq ha).of_norm, ← hs.sum_add_tsum_nat_add (N + 1),
      sum_sub_distrib]
    rfl
  have hdiff (r : ℕ) :
      ‖g u (r + (N + 1)) - g v (r + (N + 1))‖ ≤
        C * B * |u - v| * (((N : ℝ) + 1 + r) * (1 / 2 : ℝ) ^ r) := by
    have hmax₀ : 0 ≤ max |u| |v| := (abs_nonneg _).trans (le_max_left _ _)
    have hmax₁ : max |u| |v| ≤ 1 :=
      max_le ((abs_of_nonneg hu.1).trans_le hu.2) ((abs_of_nonneg hv.1).trans_le hv.2)
    have hmax : max |u| |v| ≤ R :=
      max_le ((abs_of_nonneg hu.1).trans_le huR) ((abs_of_nonneg hv.1).trans_le hvR)
    have hpow : max |u| |v| ^ (N + (r + 1) - 1) ≤ R ^ r := by
      rw [show N + (r + 1) - 1 = N + r by omega, pow_add]
      exact (mul_le_of_le_one_left (pow_nonneg hmax₀ _) (pow_le_one₀ hmax₀ hmax₁)).trans
        (pow_le_pow_left₀ hmax₀ hmax _)
    unfold g
    rw [show r + (N + 1) = N + (r + 1) by omega, ← mul_sub, norm_mul, ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hcoef := ha (r + 1) (Nat.succ_pos _)
    refine (mul_le_mul hcoef ((abs_pow_sub_pow_le _ _ _).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))) (abs_nonneg _)
      ((norm_nonneg _).trans hcoef)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (hu.1.trans huR) hB) hsmall r)
      (by positivity : (0 : ℝ) ≤ N + 1 + r)) (mul_nonneg hCB (abs_nonneg (u - v))))
    rw [pow_succ B, mul_pow]
    push_cast
    exact le_of_eq (by ring)
  have hm := (half_slope N).mul_left (C * B * |u - v|)
  have ht := hm.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdiff
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    (truncation_error ((abs_of_nonneg hu.1).trans_le hu.2) ((abs_of_nonneg hv.1).trans_le hv.2) hA)
    ((norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum hdiff hm.summable).trans_eq
      hm.tsum_eq))).trans_eq ?_)
  ring

/-- The data and location tolerances may differ. Both enter the amplified
part of the error, while the geometric tail stays outside. -/
theorem perturbed_error {δ : ℝ} (hx : Separated x σ)
    (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) (hzR : ∀ i, z i ≤ R)
    (hR : ∑ i, x i ≤ R) (hB : 0 ≤ B) (hsmall : R * B ≤ 1 / 2)
    (hA : ∑ s ∈ range (N + 1), ‖a s‖ ≤ A)
    (ha : ∀ r : ℕ, 0 < r → ‖a (N + r)‖ ≤ C * B ^ r)
    (hn : ∀ i, |z i - x i| ≤ δ) (hv : ∀ i, ‖v i - series a (z i)‖ ≤ ε) :
    ‖estimate x v - ∑ s ∈ range (N + 1), a s‖ ≤
      amplification N σ * (ε + (N * A + 2 * (N + 2) * (C * B)) * δ) +
        C * (R * B) / (1 - R * B) := by
  have hA₀ := (sum_nonneg fun _ _ => norm_nonneg _).trans hA
  have hCB : 0 ≤ C * B := by simpa using (norm_nonneg _).trans (ha 1 (by decide))
  refine sampled_error hx hR hB (hsmall.trans_lt (by norm_num)) ha ?_
  intro i
  have hui : x i ∈ Set.Icc (0 : ℝ) 1 := ⟨(hx.mem i).1.le, (hx.mem i).2.le⟩
  have hi := (single_le_sum (fun j _ => (hx.mem j).1.le) (mem_univ i)).trans hR
  have hm := series_lipschitz (hz i) hui (hzR i) hi hB hsmall hA ha
  exact (norm_sub_le_norm_sub_add_norm_sub _ (series a (z i)) _).trans
    (add_le_add (hv i) (hm.trans (mul_le_mul_of_nonneg_left (hn i) (by positivity))))

end
end DLog.ShellMoment
