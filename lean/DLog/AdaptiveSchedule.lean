import DLog.DuplicationResult

/-!
# Independent mass and gap bounds for theta duplication

The mass exponent controls the local error gain and the number of guard
bits. The separation parameter controls the depth needed to discard
nonminimal points. The two bounds can be supplied independently.
-/

namespace DLog.DuplicationTable

open DLog.Duplication (distSq IsMinimum Minima M)
open DLog.DuplicationTail (nearest nearest_card_le_M M_sub_card M_eq_tsum summable_weight)
open DLog.Precision (eps)
open DLog.RationalInput (value)
open DLog.Triangular (Mat V)
open Real

variable {d Q u J p t : ℕ} {I : Data d} {E : Exact d}

/-- For a fixed site, a bound at scale one holds at all later powers of two. -/
theorem mass_le_initial (h : Matches I E) (j : ℕ) (x : Site d) :
    E.mass j x ≤ E.mass 0 x := by
  rw [Exact.mass, Exact.mass, pow_zero, M_eq_tsum, M_eq_tsum]
  refine Summable.tsum_le_tsum ?_ (summable_weight h.nonsingular (by positivity) _ _ _)
    (summable_weight h.nonsingular zero_lt_one _ _ _)
  intro z
  rw [DuplicationTail.weight, DuplicationTail.weight, exp_le_exp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left (one_le_pow₀ (by norm_num)) (neg_nonpos.mpr pi_pos.le))
    (sub_nonneg.mpr ((h.minimum x).lower z))

/-- At scale `τ`, every omitted point pays a common factor relative to
its weight at scale one, determined solely by the first positive gap. -/
theorem omitted_mass_of_gap {F : Mat d} {s : V d} {a : Duplication.Tags d} {δ : Minima d}
    {τ : ℝ} (hf : F.det ≠ 0) (hd : IsMinimum F s a (δ s a)) (ht : 1 ≤ τ)
    (hg : ∀ z, δ s a < distSq F s a z → 1 / (Q : ℝ)^2 ≤ distSq F s a z - δ s a) :
    M F τ δ s a - (nearest hf δ s a).card ≤
      M F 1 δ s a * exp (-π * (τ - 1) / (Q : ℝ)^2) := by
  have ht' := zero_lt_one.trans_le ht
  rw [M_sub_card hf ht', M_eq_tsum, ← tsum_mul_right]
  refine Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun _ _ => mul_nonneg (exp_pos _).le (exp_pos _).le) ?_
    ((summable_weight hf ht' δ s a).subtype _)
    ((summable_weight hf zero_lt_one δ s a).mul_right _)
  intro z
  have hlt : δ s a < distSq F s a z.val :=
    lt_of_le_of_ne (hd.lower z.val) fun he =>
      z.property (DuplicationTail.mem_nearest.mpr he.symm)
  have hs := mul_le_mul_of_nonpos_left (hg z.val hlt)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (sub_nonneg.mpr ht))
  simp only [DuplicationTail.weight, ← exp_add, exp_le_exp]
  rw [← mul_div_assoc, mul_one] at hs
  linarith only [hs]

/-- A site of normalized mass at most `2^u` needs only the gap parameter
`Q` in the scale test. No integrality condition occurs here. -/
theorem tail_budget_of_gap (hq : 0 < Q) (hp : 2 ≤ p + u)
    (hJ : 1 + Q ^ 2 * (p + u) ≤ 2 ^ J) :
    (2 : ℝ) ^ u * exp (-π * ((2 : ℝ) ^ J - 1) / (Q : ℝ) ^ 2) ≤ eps (p + 4) := by
  have hq' : (0 : ℝ) < Q := by exact_mod_cast hq
  have hsize : 1 + (Q : ℝ) ^ 2 * ((p : ℝ) + u) ≤ 2 ^ J := by exact_mod_cast hJ
  have hx : (p : ℝ) + u ≤ ((2 : ℝ) ^ J - 1) / (Q : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hy : (2 : ℝ) ≤ (p : ℝ) + u := by exact_mod_cast hp
  have hz : ((u + (p + 4) : ℕ) : ℝ) ≤ π * ((2 : ℝ) ^ J - 1) / (Q : ℝ) ^ 2 := by
    push_cast
    rw [mul_div_assoc]
    calc
      _ ≤ 3 * ((p : ℝ) + u) := by linarith
      _ ≤ _ := mul_le_mul pi_gt_three.le hx (by positivity) pi_pos.le
  have he : exp (-π * ((2 : ℝ) ^ J - 1) / (Q : ℝ) ^ 2) ≤ eps (u + (p + 4)) := by
    rw [neg_mul, neg_div, eps, one_div, inv_pow]
    exact Gaussian.exp_neg_le_two_pow_inv hz
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2 : ℝ) ^ u)).trans_eq
    (Precision.scale_eps rfl)

theorem bounds_of_gap (h : Matches I E) (hn : Complete I E) (hq : 0 < Q)
    (hu : ∀ j x, E.mass j x ≤ 2 ^ u)
    (hg : ∀ (x : Site d) z, E.δ (E.shift x.1) x.2 < distSq E.F (E.shift x.1) x.2 z →
      1 / (Q : ℝ)^2 ≤ distSq E.F (E.shift x.1) x.2 z - E.δ (E.shift x.1) x.2)
    (hJ : 1 + Q^2 * (bits d u J t + u) ≤ 2^J) :
    Bounds I E (bits d u J t) u J := by
  have he (x : Site d) : I.ties x = nearest h.nonsingular E.δ (E.shift x.1) x.2 := by
    ext z
    exact (hn x z).trans DuplicationTail.mem_nearest.symm
  have hp : 2 ≤ bits d u J t + u := by unfold bits; nlinarith
  have ht : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
  have htail (x : Site d) :
      E.mass J x - (nearest h.nonsingular E.δ (E.shift x.1) x.2).card ≤
        eps (bits d u J t + 4) := by
    have hm := hu 0 x
    rw [Exact.mass, pow_zero] at hm
    exact (omitted_mass_of_gap h.nonsingular (h.minimum x) ht (hg x)).trans
      ((mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans (tail_budget_of_gap hq hp hJ))
  refine ⟨hu, ?_, ?_, ?_⟩
  · intro x
    rw [he]
    exact DuplicationTail.nearest_card_le h.nonsingular (h.minimum x)
  · intro x
    rw [he, Exact.mass, abs_of_nonneg (sub_nonneg.mpr
      (nearest_card_le_M h.nonsingular (zero_lt_one.trans_le ht) E.δ (E.shift x.1) x.2))]
    exact htail x
  · intro x
    rw [he]
    exact (DuplicationTail.norm_Z_sub_phaseSum_le h.nonsingular (zero_lt_one.trans_le ht)
      E.δ (E.shift x.1) x.2 E.ξ).trans (htail x)

/-- Run the unchanged rational halving loop with separately supplied
separation and mass parameters. -/
def adaptiveSolve (I : Data d) (Q u t : ℕ) : Pair :=
  evaluate I u (depth d Q u t) t

theorem adaptiveSolve_error (h : Matches I E) (hn : Complete I E) (hq : 0 < Q)
    (hu : ∀ j x, E.mass j x ≤ 2 ^ u)
    (hg : ∀ (x : Site d) z, E.δ (E.shift x.1) x.2 < distSq E.F (E.shift x.1) x.2 z →
      1 / (Q : ℝ)^2 ≤ distSq E.F (E.shift x.1) x.2 z - E.δ (E.shift x.1) x.2)
    (t : ℕ) :
    ‖Poisson.theta E.F E.c E.ξ - value (adaptiveSolve I Q u t)‖ < eps t :=
  evaluate_error h (bounds_of_gap h hn hq hu hg (depth_spec d Q u t).1)

/-- A single mass estimate per site, at scale one, suffices. -/
theorem adaptiveSolve_error_of_mass_zero (h : Matches I E) (hn : Complete I E) (hq : 0 < Q)
    (hu : ∀ x, E.mass 0 x ≤ 2 ^ u)
    (hg : ∀ (x : Site d) z, E.δ (E.shift x.1) x.2 < distSq E.F (E.shift x.1) x.2 z →
      1 / (Q : ℝ)^2 ≤ distSq E.F (E.shift x.1) x.2 z - E.δ (E.shift x.1) x.2)
    (t : ℕ) :
    ‖Poisson.theta E.F E.c E.ξ - value (adaptiveSolve I Q u t)‖ < eps t :=
  adaptiveSolve_error h hn hq (fun j x => (mass_le_initial h j x).trans (hu x)) hg t

/-- The ordinary schedule is the special case using the denominator-based cap. -/
theorem adaptiveSolve_eq (I : Data d) (Q t : ℕ) :
    adaptiveSolve I Q (massBits d Q) t = solve I Q t := rfl

/-- Improving either input bound can only decrease the chosen depth. -/
theorem depth_mono {Q' u' : ℕ} (hq : Q ≤ Q') (hu : u ≤ u') (d t : ℕ) :
    depth d Q u t ≤ depth d Q' u' t := by
  by_contra! h
  have hs := (depth_spec d Q u t).2.2 _ h
  apply hs.not_ge
  apply le_trans _ (depth_spec d Q' u' t).1
  unfold bits
  gcongr

theorem scheduled_bits_mono {Q' u' : ℕ} (hq : Q ≤ Q') (hu : u ≤ u') (d t : ℕ) :
    bits d u (depth d Q u t) t ≤ bits d u' (depth d Q' u' t) t := by
  have hj := depth_mono hq hu d t
  unfold bits
  gcongr

end DLog.DuplicationTable
