import DLog.PairSparse
import DLog.PairKernel
import DLog.AnalyticSums

/-!
# Paired quadrature on the full integer lattice

The bound for a single pair is obtained directly from `PairKernel.pair_quadrature`.
Any permutation into pairs is allowed. The pointwise majorant is a diagonal
Gaussian, so its full lattice mass is controlled by `Poisson.mass_sample`.
-/

noncomputable section

namespace DLog.PairSparse

open PairProducts AnalyticSums Finset Real

variable {b d n : ℕ} {ε : ℝ}

section Local

open MeasureTheory

/-- Both orientations of an interval are covered, including negative fine
corrections. -/
theorem phi_bounds (t : ℝ) : 0 ≤ Plackett.Φ t ∧ Plackett.Φ t ≤ 1 := by
  unfold Plackett.Φ
  constructor
  · exact integral_nonneg fun x => exp_nonneg _
  · refine (setIntegral_le_integral (integrable_exp_neg_mul_sq pi_pos)
      (Filter.Eventually.of_forall fun x => exp_nonneg _)).trans_eq ?_
    rw [integral_gaussian, div_self pi_pos.ne', sqrt_one]

theorem phi_sub_le (s t : ℝ) : |Plackett.Φ s - Plackett.Φ t| ≤ 1 := by
  obtain ⟨hs, hs'⟩ := phi_bounds s
  obtain ⟨ht, ht'⟩ := phi_bounds t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The signed corner combination at one pair, including the damping. -/
def pairTarget (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) : ℝ :=
  (Plackett.Φ x₁ - Plackett.Φ x₀) * (Plackett.Φ y₁ - Plackett.Φ y₀) *
    exp (-π * ε * (z₁ ^ 2 + z₂ ^ 2))

/-- No regularity or accuracy assumption is left on the quadrature here. -/
theorem pair_valid {z₁ z₂ x₀ x₁ y₀ y₁ : ℝ} (hε : 2 ≤ ε)
    (hx₀ : PairKernel.Admissible z₁ x₀) (hx₁ : PairKernel.Admissible z₁ x₁)
    (hy₀ : PairKernel.Admissible z₂ y₀) (hy₁ : PairKernel.Admissible z₂ y₁) :
    Valid (pairTarget ε z₁ z₂ x₀ x₁ y₀ y₁)
      (fun j => PairKernel.pairedRule (precision j) ε z₁ z₂ x₀ x₁ y₀ y₁)
      (exp (-π * (z₁ ^ 2 + z₂ ^ 2))) := by
  refine ⟨exp_nonneg _, ?_, fun j =>
    PairKernel.pair_quadrature (precision j) hε hx₀ hx₁ hy₀ hy₁⟩
  rw [pairTarget, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_of_le_one_left (exp_nonneg _)
    (mul_le_one₀ (phi_sub_le _ _) (abs_nonneg _) (phi_sub_le _ _))).trans ?_
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [pi_pos]

theorem lower_admissible (fine : Bool) (z : ℝ) :
    PairKernel.Admissible z (lowerArgument fine z) := by
  cases fine
  · exact PairKernel.admissible_sub_one z
  · exact PairKernel.admissible_half z

end Local

/-- For each pair, the two summands of the domain identify its two axes. -/
abbrev Pairing (d : ℕ) := (Fin (d / 2) ⊕ Fin (d / 2)) ≃ Fin d

def pairHalves (hd : Even d) : Pairing d :=
  finSumFinEquiv.trans (finCongr (by obtain ⟨k, hk⟩ := hd; omega))

section Pairs

variable (p : Pairing d) (fine : Fin d → Bool) (z : Fin d → ℝ)

theorem prod_pairs (f : Fin d → ℝ) :
    (∏ i, f (p (.inl i)) * f (p (.inr i))) = ∏ i, f i := by
  rw [prod_mul_distrib, ← p.prod_comp f, Fintype.prod_sum_type]

theorem sum_pairs (f : Fin d → ℝ) :
    (∑ i, (f (p (.inl i)) + f (p (.inr i)))) = ∑ i, f i := by
  rw [sum_add_distrib, ← p.sum_comp f, Fintype.sum_sum_type]

/-- Exponential envelope of each paired integrand. -/
def envelope (i : Fin (d / 2)) : ℝ :=
  exp (-π * ((z (p (.inl i))) ^ 2 + (z (p (.inr i))) ^ 2))

/-- Exact paired value at the current damping parameter. -/
def exactPair (ε : ℝ) (i : Fin (d / 2)) : ℝ :=
  let a := p (.inl i)
  let a' := p (.inr i)
  pairTarget ε (z a) (z a') (lowerArgument (fine a) (z a)) (z a)
    (lowerArgument (fine a') (z a')) (z a')

/-- The same paired rule at every dyadic precision used by `PairProducts`. -/
def rules (ε : ℝ) (i : Fin (d / 2)) (j : ℕ) : ℝ :=
  let a := p (.inl i)
  let a' := p (.inr i)
  PairKernel.pairedRule (precision j) ε (z a) (z a') (lowerArgument (fine a) (z a)) (z a)
    (lowerArgument (fine a') (z a')) (z a')

theorem rules_valid (hε : 2 ≤ ε) (i : Fin (d / 2)) :
    Valid (exactPair p fine z ε i) (rules p fine z ε i) (envelope p z i) :=
  pair_valid hε (lower_admissible _ _) (PairKernel.admissible_self _)
    (lower_admissible _ _) (PairKernel.admissible_self _)

/-- The original unpaired integrand. -/
def dampedProduct (ε : ℝ) : ℝ :=
  exp (-π * ε * ∑ i, (z i) ^ 2) * ∏ i, window (fine i) (z i)

theorem prod_envelope : (∏ i, envelope p z i) = Poisson.gauss z := by
  unfold envelope Poisson.gauss
  rw [← Real.exp_sum, ← mul_sum, sum_pairs p (fun i => (z i) ^ 2)]

theorem prod_exactPair (ε : ℝ) :
    (∏ i, exactPair p fine z ε i) = dampedProduct fine z ε := by
  simp only [exactPair, pairTarget, dampedProduct, window]
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum,
    sum_pairs p (fun i => (z i) ^ 2), prod_pairs p (fun i => Plackett.Φ (z i) -
      Plackett.Φ (lowerArgument (fine i) (z i))), mul_comm]

/-- The pointwise sparse error for the actual paired rules and all real
coordinates. The bound has no dependence on the choice of pairing. -/
theorem paired_pointwise (b : ℕ) (hε : 2 ≤ ε) :
    |dampedProduct fine z ε - truncated b d (rules p fine z ε)| ≤
      tailFactor b d * Poisson.gauss z := by
  rw [← prod_exactPair p, ← prod_envelope p]
  exact retained_error b d (rules_valid p fine z hε)

end Pairs

section Lattice

variable {X : Type*} {S : Finset X} {T : Fin d → ℝ} {χ : X → Lattice d → ℂ}

/-- Multiplication by an arbitrary phase of modulus at most one preserves
the Gaussian majorant at any shift, for each fixed outer ball point. -/
theorem envelope_mass (p : Pairing d) (e : Fin d → ℝ)
    (hT : ∀ i, 0 < T i) (hW : ∀ i, T i ≤ side n d)
    {c : Lattice d → ℂ} (hc : ∀ y, ‖c y‖ ≤ 1) :
    let M := mass c (fun y => envelope p (coord T e y))
    Summable M ∧ (∑' y, M y) ≤ (1 + side n d) ^ d := by
  let M := mass c (fun y => envelope p (coord T e y))
  have hM (y) : M y = ‖c y‖ * Poisson.sample T e y := by
    unfold M mass
    rw [prod_envelope]
    rfl
  have hle (y) : M y ≤ Poisson.sample T e y := by
    rw [hM]
    exact mul_le_of_le_one_left (Poisson.sample_pos _ _ _).le (hc y)
  have hg := (Poisson.hasSum_sample hT e).summable
  have hm : Summable M := hg.of_nonneg_of_le (fun y => by
    rw [hM]
    exact mul_nonneg (norm_nonneg _) (Poisson.sample_pos _ _ _).le) hle
  refine ⟨hm, (hm.tsum_le_tsum hle hg).trans ?_⟩
  simpa only [div_one, sqrt_one, one_mul, energy, Poisson.sample, Poisson.gauss, coord] using
    gaussian_mass hT hW e (by norm_num : (0 : ℝ) < 1)

/-- Ball cardinality times the lattice mass. -/
theorem lattice_mass_binary {N : ℕ} (hN : N ≤ 2 ^ n) (hd : d ≤ n) :
    (N : ℝ) * (1 + side n d) ^ d ≤ 2 ^ (4 * n) := by
  have hs := side_ge_one n d
  have h : 0 ≤ side n d := zero_le_one.trans hs
  calc
    _ ≤ (2 : ℝ) ^ n * (2 * side n d) ^ d :=
      mul_le_mul (by exact_mod_cast hN) (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (by positivity) (by positivity)
    _ = 2 ^ n * (2 ^ d * side n d ^ d) := by rw [mul_pow]
    _ ≤ 2 ^ n * (2 ^ d * 2 ^ (2 * n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (side_pow_le hd)
        (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Sum at one multi-index of dyadic increments. -/
def levelSum (p : Pairing d) (S : Finset X) (T e : Fin d → ℝ) (fine : Fin d → Bool)
    (χ : X → Lattice d → ℂ) (ε : ℝ) (k : Index b d) : ℂ :=
  ∑ x ∈ S, ∑' y, χ x y * (term (rules p fine (coord T e y) ε) k : ℂ)

/-- Damped window sum approximated by the actual sparse paired quadrature. -/
def sparseSum (b : ℕ) (p : Pairing d) (S : Finset X) (T e : Fin d → ℝ)
    (fine : Fin d → Bool) (χ : X → Lattice d → ℂ) (ε : ℝ) : ℂ :=
  ∑ k ∈ retained b d, levelSum p S T e fine χ ε k

/-- Absolute summability holds separately for every product in the expansion. -/
theorem level_summable (p : Pairing d) (hs : Sizes S T n b)
    (e : Fin d → ℝ) (fine : Fin d → Bool) (hε : 2 ≤ ε)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) {x : X} (hx : x ∈ S) (k : Index b d) :
    Summable (fun y => ‖χ x y * (term (rules p fine (coord T e y) ε) k : ℂ)‖) := by
  have hm := envelope_mass p e hs.width_pos hs.width_le (hχ x hx)
  exact term_summable (fun y => rules_valid p fine (coord T e y) hε) hm.1 k

/-- Here the level sum moves outside both the lattice and the finite ball sum. -/
theorem sparseSum_eq (p : Pairing d) (hs : Sizes S T n b)
    (e : Fin d → ℝ) (fine : Fin d → Bool) (hε : 2 ≤ ε)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) :
    sparseSum b p S T e fine χ ε =
      ∑ x ∈ S, ∑' y, χ x y * (truncated b d (rules p fine (coord T e y) ε) : ℂ) := by
  unfold sparseSum levelSum
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have hm := envelope_mass p e hs.width_pos hs.width_le (hχ x hx)
  exact (exchange b d (fun y => rules_valid p fine (coord T e y) hε) hm.1).symm

/-- The original `AnalyticSums.H` at a real damping parameter, written with
one target per pair. -/
theorem H_eq_pairs (p : Pairing d) (S : Finset X) (T e : Fin d → ℝ) (fine : Fin d → Bool)
    (χ : X → Lattice d → ℂ) (ε : ℝ) :
    H S T e (windowCoeff T e fine χ) ε =
      ∑ x ∈ S, ∑' y, χ x y * ((∏ i, exactPair p fine (coord T e y) ε i : ℝ) : ℂ) := by
  rw [H_real]
  refine sum_congr rfl fun x _ => tsum_congr fun y => ?_
  rw [prod_exactPair, dampedProduct, windowCoeff, Complex.ofReal_mul, Complex.ofReal_prod,
    energy, mul_assoc, mul_comm (∏ i, (window (fine i) (coord T e y i) : ℂ))]

/-- The pointwise bound integrated over all `y ∈ ℤᵈ`, including the
summability needed to subtract the two lattice sums. -/
theorem lattice_l1 (p : Pairing d) (hs : Sizes S T n b)
    (e : Fin d → ℝ) (fine : Fin d → Bool) (hε : 2 ≤ ε)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) {x : X} (hx : x ∈ S) :
    let f := fun y => χ x y * ((∏ i, exactPair p fine (coord T e y) ε i : ℝ) : ℂ)
    let g := fun y => χ x y * (truncated b d (rules p fine (coord T e y) ε) : ℂ)
    Summable (fun y => ‖f y‖) ∧ Summable (fun y => ‖g y‖) ∧
      Sparse.L1Bound (fun y => f y - g y) (tailFactor b d * (1 + side n d) ^ d) := by
  have hm := envelope_mass p e hs.width_pos hs.width_le (hχ x hx)
  obtain ⟨hf, hg, he⟩ := weighted_l1 b d
    (fun y => rules_valid p fine (coord T e y) hε) hm.1
  exact ⟨hf, hg, he.mono (mul_le_mul_of_nonneg_left hm.2 (tailFactor_pos b d).le)⟩

/-- Total sparse error at a positive damping node. Inputs are the size
bounds of `AnalyticSums` and a bound on the phase. The local quadrature
estimate, absolute convergence and the lattice mass are proved above. -/
theorem H_sparse_error (p : Pairing d) (hn : 0 < n) (hs : Sizes S T n b)
    (e : Fin d → ℝ) (fine : Fin d → Bool) (hε : 2 ≤ ε)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) :
    ‖H S T e (windowCoeff T e fine χ) ε - sparseSum b p S T e fine χ ε‖ <
      (1 / 2 : ℝ) ^ (cutoff b d / 4) := by
  rw [H_eq_pairs p, sparseSum_eq p hs e fine hε hχ, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  refine (sum_le_card_nsmul _ _ (tailFactor b d * (1 + side n d) ^ d) ?_).trans_lt ?_
  · intro x hx
    obtain ⟨hf, hg, he⟩ := lattice_l1 p hs e fine hε hχ hx
    rw [← hf.of_norm.tsum_sub hg.of_norm]
    exact (norm_tsum_le_tsum_norm he.summable_norm).trans he.tsum_norm_le
  · rw [nsmul_eq_mul, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (lattice_mass_binary hs.count hs.dimension)
      (tailFactor_pos b d).le).trans_lt (quarter_budget hn hs.dimension hs.bits)

end Lattice

section Extrapolation

open CauchyInterpolation

variable {X : Type*} {S : Finset X} {T : Fin d → ℝ} {χ : X → Lattice d → ℂ}

/-- The actual positive damping nodes used before extrapolating to zero. -/
def sparseSamples (b : ℕ) (p : Pairing d) (S : Finset X) (T e : Fin d → ℝ)
    (fine : Fin d → Bool) (χ : X → Lattice d → ℂ)
    (j : Fin (8192 * lam b d + 1)) : ℂ :=
  sparseSum b p S T e fine χ (realGrid (8192 * lam b d) 2 (1 / 64) j)

private theorem two_quarters (h : 0 < lam b d) :
    (1 / 2 : ℝ) ^ (cutoff b d / 4) + (1 / 2 : ℝ) ^ (cutoff b d / 4) ≤
      (1 / 2 : ℝ) ^ (cutoff b d / 8) := by
  have he : cutoff b d / 8 + 1 ≤ cutoff b d / 4 := by unfold cutoff; omega
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) he)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  rw [pow_succ]
  ring

/-- The quadrature error and one more error of the same size fit in the
input tolerance of the damping extrapolation. -/
theorem extrapolate_sparse (p : Pairing d) (hn : 0 < n) (hs : Sizes S T n b)
    (e : Fin d → ℝ) (fine : Fin d → Bool)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1)
    {samples : Fin (8192 * lam b d + 1) → ℂ}
    (he : ∀ j, ‖sparseSamples b p S T e fine χ j - samples j‖ ≤
      (1 / 2 : ℝ) ^ (cutoff b d / 4)) :
    ‖(∑ x ∈ S, ∑' y, windowCoeff T e fine χ x y) -
      interp (grid (8192 * lam b d) 2 (1 / 64)) samples 0‖ <
      (1 / 2 : ℝ) ^ (109 * lam b d) := by
  have hb : b ≤ lam b d := Nat.le_add_right _ _
  have hl := (hn.trans_le hs.bits).trans_le hb
  apply H_error hs e fine hχ hl hb
  intro j
  rw [grid_eq_realGrid]
  have h := H_sparse_error p hn hs e fine (damping_node_ge (lam b d) j) hχ
  rw [← dist_eq_norm]
  refine (dist_triangle _ (sparseSamples b p S T e fine χ j) _).trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact (add_le_add h.le (he j)).trans (two_quarters hl)

/-- Exact sparse samples yield the undamped window sum with no additional
hypothesis on any sample or analytic function. -/
theorem extrapolate_exact (p : Pairing d) (hn : 0 < n) (hs : Sizes S T n b)
    (e : Fin d → ℝ) (fine : Fin d → Bool)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) :
    ‖(∑ x ∈ S, ∑' y, windowCoeff T e fine χ x y) -
      interp (grid (8192 * lam b d) 2 (1 / 64)) (sparseSamples b p S T e fine χ) 0‖ <
      (1 / 2 : ℝ) ^ (109 * lam b d) := by
  apply extrapolate_sparse p hn hs e fine hχ
  intro j
  rw [sub_self, norm_zero]
  positivity

end Extrapolation

end DLog.PairSparse
