import DLog.PairTensor

/-!
# Continuous corrections at the endpoints of an integer interval

The unit Gaussian convolved with a Gaussian of width `√3` has width two.
After integrating this identity over a half-line, splitting at zero gives
a signed pair of integrals on the positive quadrant. The exponent in each
integrand is quadratic in the two integration variables and the sample.

We use Lebesgue measure on the real line. Open or closed endpoints in the
integrals are immaterial. The half-integer endpoints of the *digit intervals*
matter when estimating the error at integer samples.

The main theorem `grid_prefix` treats an arbitrary bounded character on a
digit box. It includes the dyadic windows, the exact exchange with the
lattice sum, and the error incurred by the equal-width cutoff in the
fine variables. Here `d` is the full number of digit coordinates across
both sides of the bilinear sum, and `Precision.bits b d` is the paper's
parameter λ. The group cardinality and the bound for the moving centers
are stated separately.

The resulting expression is a finite sum of integrals of absolutely
convergent lattice series. The subsequent Poisson transformations, lattice
enumeration and numerical evaluation are outside this file.
-/

noncomputable section

namespace DLog.ContinuousWindow

open Real MeasureTheory Set
open DLog.Plackett (Φ)

/-- The density of a Gaussian of width one. -/
def unitGaussian (x : ℝ) : ℝ := exp (-π * x ^ 2)

/-- The density of a Gaussian of width `√3`. -/
def spread (x : ℝ) : ℝ := exp (-(π / 3) * x ^ 2) / √3

private theorem unit_integrable : Integrable unitGaussian :=
  integrable_exp_neg_mul_sq pi_pos

private theorem spread_integrable : Integrable spread :=
  (integrable_exp_neg_mul_sq (by positivity : 0 < π / 3)).div_const _

theorem spread_mass : (∫ x, spread x) = 1 := by
  unfold spread
  rw [integral_div, integral_gaussian,
    show π / (π / 3) = 3 by field_simp, div_self (by positivity)]

/-- The cumulative distribution as integration over translates of a half-line. -/
theorem phi_halfline (z : ℝ) : Φ z = ∫ v in Ioi (0 : ℝ), unitGaussian (z - v) := by
  change (∫ u in Iic z, unitGaussian u) = _
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
    ← integral_sub_left_eq_self _ volume z, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  simp [indicator, show z - v < z ↔ 0 < v by constructor <;> intro <;> linarith]

/-- Before restriction to a half-line, `v` is the location of the step and
`t` the intermediate variable in the convolution. -/
def kernel (z t v : ℝ) : ℝ := unitGaussian (z - t) * spread (t - v)

private theorem kernel_nonneg (z t v : ℝ) : 0 ≤ kernel z t v := by
  unfold kernel unitGaussian spread
  positivity

private theorem section_integrable (z t : ℝ) : Integrable (kernel z t) :=
  (spread_integrable.comp_sub_left t).const_mul _

private theorem section_mass (z t : ℝ) : (∫ v, kernel z t v) = unitGaussian (z - t) := by
  unfold kernel
  rw [integral_const_mul, integral_sub_left_eq_self, spread_mass, mul_one]

/-- Absolute integrability is proved before exchanging the two integrations. -/
theorem kernel_integrable (z : ℝ) :
    Integrable (Function.uncurry (kernel z)) (volume.prod volume) := by
  have hc : Continuous (Function.uncurry (kernel z)) := by
    unfold Function.uncurry kernel unitGaussian spread
    fun_prop
  refine (integrable_prod_iff hc.aestronglyMeasurable).2
    ⟨Filter.Eventually.of_forall (section_integrable z), ?_⟩
  change Integrable (fun t => ∫ v, ‖kernel z t v‖)
  simp_rw [Real.norm_of_nonneg (kernel_nonneg z _ _), section_mass]
  exact unit_integrable.comp_sub_left z

/-- Exact convolution with the normalization used in the endpoint formula. -/
theorem convolution (z v : ℝ) :
    (∫ t, kernel z t v) = unitGaussian ((z - v) / 2) / 2 := by
  have he (t : ℝ) : kernel z t v =
      (unitGaussian ((z - v) / 2) / √3) *
        exp (-(4 * π / 3) * (t - (3 * z + v) / 4) ^ 2) := by
    unfold kernel unitGaussian spread
    rw [div_mul_eq_mul_div, ← mul_div_assoc, ← exp_add, ← exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x => exp (-(4 * π / 3) * x ^ 2)),
    integral_gaussian, show π / (4 * π / 3) = 3 / 4 by field_simp,
    Real.sqrt_div (by norm_num), show √(4 : ℝ) = 2 by norm_num]
  field_simp

private theorem restricted (z : ℝ) (S : Set ℝ) :
    Integrable (Function.uncurry (kernel z)) (volume.prod (volume.restrict S)) := by
  have h : Integrable (Function.uncurry (kernel z))
      ((volume.restrict univ).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    exact (kernel_integrable z).integrableOn
  rwa [Measure.restrict_univ] at h

/-- Integrating the convolution over the positive half-line gives the
distribution function at half the argument. -/
theorem half_convolution (z : ℝ) :
    (∫ t, ∫ v in Ioi (0 : ℝ), kernel z t v) = Φ (z / 2) := by
  rw [integral_integral_swap (restricted z (Ioi 0))]
  simp_rw [convolution]
  rw [integral_div]
  have h := integral_comp_mul_left_Ioi (fun x => unitGaussian (z / 2 - x)) 0
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [mul_zero, ← phi_halfline, smul_eq_mul] at h
  simp_rw [show ∀ v : ℝ, (z - v) / 2 = z / 2 - 1 / 2 * v by intro v; ring]
  rw [h]
  ring

/-- An individual positive-quadrant integral. The parameter `σ` selects
the direction of the displacement. The factor `1 / √3` is part of `spread`. -/
def quadrant (z σ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), unitGaussian (z - σ * t) * spread (t + v)

private theorem positive_quadrant (z : ℝ) :
    quadrant z 1 = ∫ t in Ioi (0 : ℝ), ∫ v in Iic (0 : ℝ), kernel z t v := by
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  simpa only [kernel, neg_zero, sub_neg_eq_add, one_mul] using
    integral_comp_neg_Ioi 0 (kernel z t)

private theorem negative_quadrant (z : ℝ) :
    quadrant z (-1) = ∫ t in Iic (0 : ℝ), ∫ v in Ioi (0 : ℝ), kernel z t v := by
  have h := integral_comp_neg_Ioi 0 (fun t => ∫ v in Ioi (0 : ℝ), kernel z t v)
  rw [neg_zero] at h
  rw [quadrant, ← h]
  simp only [kernel, neg_one_mul, spread, neg_sub_left, neg_sq, add_comm]

/-- The endpoint correction is an exact difference of two Gaussian
integrals. This holds at every real argument, including zero. -/
theorem endpoint (z : ℝ) : Φ z - Φ (z / 2) = quadrant z 1 - quadrant z (-1) := by
  let lower := fun t => ∫ v in Iic (0 : ℝ), kernel z t v
  let upper := fun t => ∫ v in Ioi (0 : ℝ), kernel z t v
  have hl : Integrable lower := (restricted z (Iic 0)).integral_prod_left
  have hu : Integrable upper := (restricted z (Ioi 0)).integral_prod_left
  have hall (t : ℝ) : lower t + upper t = unitGaussian (z - t) :=
    (intervalIntegral.integral_Iic_add_Ioi
      (section_integrable z t).integrableOn (section_integrable z t).integrableOn).trans
      (section_mass z t)
  have hp : Φ z = (∫ t in Ioi (0 : ℝ), lower t) + ∫ t in Ioi (0 : ℝ), upper t := by
    rw [phi_halfline, ← integral_add hl.integrableOn hu.integrableOn]
    simp_rw [hall]
  have hm : Φ (z / 2) = (∫ t in Iic (0 : ℝ), upper t) + ∫ t in Ioi (0 : ℝ), upper t :=
    (half_convolution z).symm.trans
      (intervalIntegral.integral_Iic_add_Ioi hu.integrableOn hu.integrableOn).symm
  rw [hp, hm, positive_quadrant, negative_quadrant]
  unfold lower upper
  abel

/-- At the coarsest scale the whole interval needs just one finite integral. -/
theorem coarse (z : ℝ) : Φ z - Φ (z - 1) = ∫ t in (0 : ℝ)..1, unitGaussian (z - t) := by
  change (∫ u in Iic z, unitGaussian u) - (∫ u in Iic (z - 1), unitGaussian u) = _
  rw [intervalIntegral.integral_Iic_sub_Iic unit_integrable.integrableOn
    unit_integrable.integrableOn, intervalIntegral.integral_comp_sub_left, sub_zero]

/-! ## Moving the centers of the Gaussian factors -/

/-- The unit-interval integral of the coarse window. -/
def coarseIntegral (s e x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Gaussian.G s (e + s * t) x

/-- One of the four integrals of a dyadic detail. The endpoint `e` and
direction `σ` determine the center `e + σ s t`. -/
def correction (s e x σ : ℝ) : ℝ :=
  (1 / √3) * ∫ t in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
    exp (-π * (t + v) ^ 2 / 3) * Gaussian.G s (e + σ * s * t) x

private theorem shift {s : ℝ} (hs : 0 < s) (e x σ t : ℝ) :
    Gaussian.G s (e + σ * s * t) x = unitGaussian ((x - e) / s - σ * t) := by
  unfold Gaussian.G unitGaussian
  congr 1
  field_simp
  ring

theorem coarse_eq {s : ℝ} (hs : 0 < s) (e x : ℝ) :
    coarseIntegral s e x = Φ ((x - e) / s) - Φ ((x - e) / s - 1) := by
  rw [coarseIntegral, coarse]
  apply intervalIntegral.integral_congr
  intro t _
  simpa only [one_mul] using shift hs e x 1 t

theorem correction_eq {s : ℝ} (hs : 0 < s) (e x σ : ℝ) :
    correction s e x σ = quadrant ((x - e) / s) σ := by
  rw [correction, quadrant, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  dsimp only
  rw [shift hs, spread, show -π * (t + v) ^ 2 / 3 = -(π / 3) * (t + v) ^ 2 by ring]
  ring

/-- The difference of two smoothed jumps at the same endpoint. -/
theorem jump_difference {s : ℝ} (hs : 0 < s) (e x : ℝ) :
    Φ ((x - e) / s) - Φ ((x - e) / (2 * s)) =
      correction s e x 1 - correction s e x (-1) := by
  rw [correction_eq hs, correction_eq hs, ← endpoint, div_div, mul_comm s]

/-- A smoothed interval with arbitrary real endpoints. -/
def window (s a b x : ℝ) : ℝ := Φ ((x - a) / s) - Φ ((x - b) / s)

/-- At a dyadic refinement there are two endpoints and two displacements.
All four integrals have the same Gaussian width. -/
theorem continuous_correction {s : ℝ} (hs : 0 < s) (a b x : ℝ) :
    window s a b x - window (2 * s) a b x =
      (correction s a x 1 - correction s a x (-1)) -
      (correction s b x 1 - correction s b x (-1)) := by
  rw [← jump_difference hs, ← jump_difference hs, window, window]
  abel

/-! ## Absolute bounds before cancellation -/

theorem quadrant_nonneg (z σ : ℝ) : 0 ≤ quadrant z σ := by
  apply integral_nonneg
  intro t
  apply integral_nonneg
  intro v
  unfold unitGaussian spread
  positivity

private theorem reflect_quadrant (z : ℝ) : quadrant z (-1) = quadrant (-z) 1 := by
  simp only [quadrant, unitGaussian, neg_one_mul, sub_neg_eq_add, one_mul,
    show ∀ t : ℝ, -z - t = -(z + t) by intro t; ring, neg_sq]

private theorem negative_le (z : ℝ) : quadrant z (-1) ≤ Φ (z / 2) := by
  rw [negative_quadrant, ← half_convolution]
  have hu : Integrable (fun t => ∫ v in Ioi (0 : ℝ), kernel z t v) :=
    (restricted z (Ioi 0)).integral_prod_left
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hu.integrableOn hu.integrableOn]
  exact le_add_of_nonneg_right (integral_nonneg fun t =>
    integral_nonneg fun v => kernel_nonneg z t v)

private theorem positive_le (z : ℝ) : quadrant z 1 ≤ Φ z := by
  linarith only [endpoint z, negative_le z]

/-- The bound applies to an individual positive term, before taking its
difference with the term of opposite sign. -/
theorem quadrant_bound (z : ℝ) : quadrant z 1 ≤ exp (-π * z ^ 2 / 4) / 2 := by
  rcases le_total 0 z with hz | hz
  · have h := negative_le (-z)
    rw [reflect_quadrant, neg_neg, neg_div] at h
    have ht := h.trans (PairInterval.phi_tail (div_nonneg hz (by norm_num)))
    rwa [show -π * (z / 2) ^ 2 = -π * z ^ 2 / 4 by ring] at ht
  · have h := PairInterval.phi_tail (neg_nonneg.mpr hz)
    rw [neg_neg, neg_sq] at h
    exact ((positive_le z).trans h).trans
      (div_le_div_of_nonneg_right (exp_le_exp.mpr (by
        nlinarith only [mul_nonneg pi_pos.le (sq_nonneg z)])) (by norm_num))

/-! ## The actual finite collection of integrals for one digit -/

open DLog.PairProducts (Axis levels)
open DLog.PairInterval (center width sign)
open DLog.Boundary (interval)
open DLog.Precision (eps)

variable {b L d : ℕ}

/-- The dyadic schedule for `128 (b + 1)` bits of smoothing, using the
shared construction for a budget of `32 (p + 1)` at parameter `p`. -/
def precision (b : ℕ) : ℕ := 4 * b + 3

theorem precision_eq (b : ℕ) : PairProducts.m (precision b) = 128 * (b + 1) := by
  unfold PairProducts.m precision
  omega

/-- The coarse choice, or a level with one endpoint and one direction.
The first Boolean selects the right endpoint. The second selects a
negative displacement. -/
abbrev Choice (b L : ℕ) :=
  Option ((Bool × Fin (levels (precision b) L)) × Bool)

theorem card_choice (b L : ℕ) :
    Fintype.card (Choice b L) = 1 + 4 * levels (precision b) L := by
  simp only [Choice, Fintype.card_option, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]
  ring

/-- Forget the direction to obtain the underlying endpoint and scale. -/
def axis : Choice b L → Axis (precision b) L
  | none => none
  | some (a, _) => some a

def direction (negative : Bool) : ℝ := if negative then -1 else 1

/-- One signed contribution. The right endpoint and the negative
displacement each supply one minus sign. -/
def contribution (z x : ℤ) (g : Choice b L) : ℂ :=
  let s := width (axis g)
  let e := center z (axis g)
  match g with
  | none => (coarseIntegral s e x : ℂ)
  | some (_, neg) =>
    sign (axis g) * ((direction neg * correction s e x (direction neg) : ℝ) : ℂ)

private theorem coarse_choice (b : ℕ) (z x : ℤ) (hL : 0 < L) :
    contribution z x (none : Choice b L) =
      PairInterval.signed z x (none : Axis (precision b) L) := by
  have hs := PairInterval.width_pos hL (none : Axis (precision b) L)
  simp only [contribution, axis, coarse_eq hs, PairInterval.signed, PairInterval.sign,
    one_mul, Option.isSome_none, AnalyticSums.window, AnalyticSums.lowerArgument,
    Bool.false_eq_true, if_false]

private theorem fine_choice (z x : ℤ) (hL : 0 < L)
    (a : Bool × Fin (levels (precision b) L)) :
    (∑ neg : Bool, contribution z x (some (a, neg) : Choice b L)) =
      PairInterval.signed z x (some a : Axis (precision b) L) := by
  have hs := PairInterval.width_pos hL (some a : Axis (precision b) L)
  rw [Fintype.sum_bool]
  simp only [contribution, axis, direction, if_true, Bool.false_eq_true, if_false,
    correction_eq hs, PairInterval.signed, AnalyticSums.window,
    AnalyticSums.lowerArgument, Option.isSome_some, endpoint]
  push_cast
  ring

/-- The finite integral expansion telescopes exactly to the finest
smoothed interval, without ever forming a long list of Gaussian centers. -/
theorem sum_choice (b : ℕ) (z x : ℤ) (hL : 0 < L) :
    (∑ g : Choice b L, contribution z x g) =
      PairInterval.approx (precision b) z L x := by
  rw [← PairInterval.signed_sum (precision b) z x hL,
    Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type, coarse_choice b z x hL]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => fine_choice z x hL a)

/-- The total error on the entire integer line is at most
`2 ^ (-128 (b + 1))`, expressed as a bound on every finite subsum. -/
theorem interval_error (b : ℕ) (z : ℤ) (hL : 0 < L) :
    Sparse.L1Bound (fun x => Sparse.indicator (interval z L) x -
      ∑ g : Choice b L, contribution z x g) (eps (128 * (b + 1))) := by
  simp_rw [sum_choice b z _ hL, ← precision_eq]
  exact PairInterval.approx_l1 (precision b) z hL

private theorem quadrant_abs (z : ℝ) (neg : Bool) :
    |direction neg * quadrant z (direction neg)| ≤ exp π * exp (-π * z ^ 2 / 8) := by
  have h : |direction neg * quadrant z (direction neg)| ≤ exp (-π * z ^ 2 / 4) / 2 := by
    cases neg
    · simpa only [direction, Bool.false_eq_true, if_false, one_mul,
        abs_of_nonneg (quadrant_nonneg z 1)] using quadrant_bound z
    · simp only [direction, if_true, neg_one_mul, abs_neg, abs_of_nonneg (quadrant_nonneg (-z) 1),
        reflect_quadrant]
      simpa only [neg_sq] using quadrant_bound (-z)
  apply h.trans
  refine (div_le_self (exp_pos _).le (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
  rw [← exp_add, exp_le_exp]
  nlinarith only [pi_pos, mul_nonneg pi_pos.le (sq_nonneg z)]

theorem contribution_bound (z x : ℤ) (hL : 0 < L) (g : Choice b L) :
    ‖contribution z x g‖ ≤ exp π *
      exp (-π * (((x : ℝ) - center z (axis g)) / width (axis g)) ^ 2 / 8) := by
  have hs := PairInterval.width_pos hL (axis g)
  rcases g with _ | ⟨a, neg⟩
  · simp only [contribution, coarse_eq hs, Complex.norm_real, Real.norm_eq_abs]
    exact AnalyticSums.coarse_bound _
  · simp only [contribution, correction_eq hs, norm_mul, PairInterval.sign_norm, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    rw [← abs_mul]
    exact quadrant_abs _ neg

/-! ## Products of windows against a bounded character -/

open Finset
open DLog.AnalyticSums (Lattice coord energy)

variable {length : Fin d → ℕ}

/-- One independently selected Gaussian integral per coordinate. -/
abbrev Group (b : ℕ) (length : Fin d → ℕ) :=
  (i : Fin d) → Choice b (length i)

theorem card_group (b : ℕ) (length : Fin d → ℕ) :
    Fintype.card (Group b length) =
      ∏ i, (1 + 4 * levels (precision b) (length i)) := by
  simp only [Group, Fintype.card_pi, card_choice]

/-- A single summand in the finite tensor expansion, with its sign. -/
def term (z : Lattice d) (g : Group b length) (x : Lattice d) : ℂ :=
  ∏ i, contribution (z i) (x i) (g i)

theorem sum_group (b : ℕ) (z x : Lattice d) (hl : ∀ i, 0 < length i) :
    (∑ g : Group b length, term z g x) = PairTensor.weight (precision b) z length x := by
  let f := fun (i : Fin d) (g : Choice b (length i)) => contribution (z i) (x i) g
  change (∑ g : Group b length, ∏ i, f i (g i)) = _
  rw [← Fintype.prod_sum f]
  exact prod_congr rfl fun i _ => sum_choice b (z i) (x i) (hl i)

/-- No cancellation between distinct directions or levels is needed
to sum a single term absolutely over the full integer lattice. -/
theorem term_summable (z : Lattice d) (hl : ∀ i, 0 < length i)
    (χ : Lattice d → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1) (g : Group b length) :
    Summable (fun x => ‖χ x * term z g x‖) := by
  let T := fun i => width (axis (g i))
  let e := fun i => center (z i) (axis (g i))
  have hT (i) : 0 < T i := PairInterval.width_pos (hl i) _
  have hs := AnalyticSums.gaussian_summable hT e (by norm_num : (0 : ℝ) < 8)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hs.mul_left (exp (π * d)))
  intro x
  rw [term, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hχ x)).trans
  rw [norm_prod]
  calc
    _ ≤ ∏ i, exp π * exp (-π * coord T e x i ^ 2 / 8) :=
      prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i _ => contribution_bound (z i) (x i) (hl i) (g i))
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        ← exp_nat_mul, mul_comm (d : ℝ) π, ← exp_sum, ← sum_div, ← mul_sum, energy]

/-- The approximation is given by a finite sum of absolutely convergent
lattice sums. There is no separability hypothesis on the character. -/
def expansion (b : ℕ) (z : Lattice d) (length : Fin d → ℕ) (χ : Lattice d → ℂ) : ℂ :=
  ∑ g : Group b length, ∑' x, χ x * term z g x

theorem expansion_eq (b : ℕ) (z : Lattice d) (hl : ∀ i, 0 < length i)
    (χ : Lattice d → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1) :
    expansion b z length χ = ∑' x, χ x * PairTensor.weight (precision b) z length x := by
  have hs (g : Group b length) (_ : g ∈ Finset.univ) :
      Summable (fun x => χ x * term z g x) := (term_summable z hl χ hχ g).of_norm
  rw [expansion, ← Summable.tsum_finsetSum hs]
  exact tsum_congr fun x => by rw [← mul_sum, sum_group b z x hl]

/-- A dimension- and volume-sensitive absolute error bound. -/
theorem expansion_error (b : ℕ) (z : Lattice d) (hl : ∀ i, 0 < length i)
    (χ : Lattice d → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1) :
    ‖(∑ x ∈ Fintype.piFinset (fun i => interval (z i) (length i)), χ x) -
      expansion b z length χ‖ ≤ d * (eps (128 * (b + 1)) * ∏ i, (2 : ℝ) * length i) := by
  rw [expansion_eq b z hl χ hχ, ← precision_eq]
  exact (PairTensor.phase_error (precision b) z hl χ hχ).2

/-- The two digit boxes in the prefix problem together have dimension
at most `2b` and volume at most `2^(2b)`. These bounds suffice for the
window replacement at absolute error `2^(-26b)`. -/
theorem prefix_error (b : ℕ) (z : Lattice d) (hl : ∀ i, 0 < length i)
    (hd : d ≤ 2 * b) (hv : ∏ i, length i ≤ 2 ^ (2 * b))
    (χ : Lattice d → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1) :
    ‖(∑ x ∈ Fintype.piFinset (fun i => interval (z i) (length i)), χ x) -
      expansion b z length χ‖ ≤ eps (26 * b) := by
  rw [expansion_eq b z hl χ hχ]
  refine (PairTensor.phase_error (precision b) z hl χ hχ).2.trans ?_
  have he := PairTensor.budget (b := precision b) (N := 1) (L := length)
    (Nat.one_le_pow _ _ (by decide)) (hd.trans (by unfold precision; omega))
    (hv.trans (Nat.pow_le_pow_right (by decide) (by unfold precision; omega)))
  rw [Nat.cast_one, one_mul] at he
  exact he.trans (Precision.eps_anti (by unfold precision; omega))

/-! ## Passing the lattice sum through the integrals

Each coarse choice integrates only the first real coordinate. A point
mass at zero in the second coordinate lets all factors have the same
parameter type. No extra integration variable is needed by the algorithm.
-/

abbrev Parameter := ℝ × ℝ

def law : Choice b L → Measure Parameter
  | none => (volume.restrict (Ioc (0 : ℝ) 1)).prod (Measure.dirac 0)
  | some _ => (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi 0))

instance (g : Choice b L) : SigmaFinite (law g) := by
  cases g <;> simp only [law] <;> infer_instance

def density : Choice b L → Parameter → ℝ
  | none, _ => 1
  | some _, p => spread (p.1 + p.2)

def displacement : Choice b L → ℝ
  | none => 1
  | some (_, neg) => direction neg

def orientation (g : Choice b L) : ℂ := sign (axis g) * (displacement g : ℂ)

def movingCenter (z : ℤ) (g : Choice b L) (p : Parameter) : ℝ :=
  center z (axis g) + displacement g * width (axis g) * p.1

/-- The nonnegative integrand on one axis. -/
def sample (z x : ℤ) (g : Choice b L) (p : Parameter) : ℝ :=
  density g p * Gaussian.G (width (axis g)) (movingCenter z g p) x

theorem density_pos (g : Choice b L) (p : Parameter) : 0 < density g p := by
  cases g <;> simp only [density, spread] <;> positivity

theorem density_continuous (g : Choice b L) : Continuous (density g) := by
  cases g with
  | none => exact continuous_const
  | some a =>
    change Continuous (fun p : Parameter => spread (p.1 + p.2))
    unfold spread
    fun_prop

/-- A separable majorant for the tilted density on the positive quadrant. -/
private def envelope (p : Parameter) : ℝ :=
  exp (-(π / 6) * p.1 ^ 2) * exp (-(π / 6) * p.2 ^ 2) / √3

private theorem envelope_integrable :
    Integrable envelope (volume.prod volume) := by
  have h := integrable_exp_neg_mul_sq (by positivity : 0 < π / 6)
  exact (h.mul_prod h).div_const _

private theorem tilted_le (p : Parameter) (hp : p ∈ (Ioi (0 : ℝ)) ×ˢ Set.Ioi 0) :
    exp (π * (p.1 ^ 2 + p.2 ^ 2) / 6) * spread (p.1 + p.2) ≤ envelope p := by
  have h : 0 ≤ π * (p.1 * p.2) := mul_nonneg pi_pos.le
    (mul_nonneg (le_of_lt hp.1) (le_of_lt hp.2))
  rw [spread, envelope, ← mul_div_assoc, ← exp_add, ← exp_add]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity)

/-- The unsigned weight on a single axis is integrable. -/
theorem density_integrable (g : Choice b L) : Integrable (density g) (law g) := by
  have hc := density_continuous g
  cases g with
  | none =>
    change Integrable (fun _ : Parameter => (1 : ℝ))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (Measure.dirac 0))
    exact integrable_const _
  | some a =>
    rw [law, Measure.prod_restrict]
    apply (envelope_integrable.integrableOn).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    rw [Real.norm_of_nonneg (density_pos _ _).le]
    exact (le_mul_of_one_le_left (density_pos _ _).le
      (one_le_exp_iff.mpr (by positivity))).trans (tilted_le p hp)

theorem sample_integrable (z x : ℤ) (g : Choice b L) :
    Integrable (sample z x g) (law g) := by
  have hc : Continuous (sample z x g) := by
    unfold sample Gaussian.G movingCenter
    exact (density_continuous g).mul (by fun_prop)
  apply (density_integrable g).mono' hc.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun p => ?_
  rw [sample, Real.norm_of_nonneg (mul_nonneg (density_pos _ _).le (Gaussian.G_pos _ _ _).le)]
  exact mul_le_of_le_one_right (density_pos _ _).le (Gaussian.G_le_one _ _ _)

theorem contribution_integral (z x : ℤ) (g : Choice b L) :
    contribution z x g = orientation g * (↑(∫ p, sample z x g p ∂law g) : ℂ) := by
  have hi := sample_integrable z x g
  rcases g with _ | ⟨a, neg⟩
  · rw [law, integral_prod _ hi]
    simp only [contribution, orientation, axis, PairInterval.sign, displacement, sample,
      movingCenter, density, one_mul, Complex.ofReal_one, integral_dirac, coarseIntegral,
      intervalIntegral.integral_of_le zero_le_one]
  · rw [law, integral_prod _ hi]
    simp only [contribution, orientation, displacement, sample, movingCenter, density,
      correction, spread]
    rw [← mul_assoc]
    simp_rw [div_mul_eq_mul_div, integral_div,
      show ∀ t : ℝ, -(π / 3) * t ^ 2 = -π * t ^ 2 / 3 by intro t; ring]
    push_cast
    ring

/-- The product measure of the selected coarse and fine integrations. -/
def productLaw (g : Group b length) : Measure (Fin d → Parameter) :=
  Measure.pi (fun i => law (g i))

/-- The positive part of a single tensor product. -/
def productSample (z : Lattice d) (g : Group b length) (x : Lattice d)
    (p : Fin d → Parameter) : ℝ :=
  ∏ i, sample (z i) (x i) (g i) (p i)

private theorem productSample_nonneg (z : Lattice d) (g : Group b length) (x : Lattice d)
    (p : Fin d → Parameter) : 0 ≤ productSample z g x p :=
  Finset.prod_nonneg fun _ _ =>
    mul_nonneg (density_pos _ _).le (Gaussian.G_pos _ _ _).le

theorem productSample_integrable (z : Lattice d) (g : Group b length) (x : Lattice d) :
    Integrable (productSample z g x) (productLaw g) :=
  Integrable.fintype_prod (f := fun i => sample (z i) (x i) (g i))
    (μ := fun i => law (g i)) fun _ => sample_integrable _ _ _

/-- A Gaussian product with its character and all endpoint signs. -/
def integrand (z : Lattice d) (g : Group b length) (χ : Lattice d → ℂ) (x : Lattice d)
    (p : Fin d → Parameter) : ℂ :=
  (χ x * ∏ i, orientation (g i)) * (productSample z g x p : ℂ)

theorem integrand_integrable (z : Lattice d) (g : Group b length) (χ : Lattice d → ℂ)
    (x : Lattice d) : Integrable (integrand z g χ x) (productLaw g) :=
  (productSample_integrable z g x).ofReal.const_mul _

theorem integrand_integral (z : Lattice d) (g : Group b length) (χ : Lattice d → ℂ)
    (x : Lattice d) :
    (∫ p, integrand z g χ x p ∂productLaw g) = χ x * term z g x := by
  unfold integrand
  rw [integral_const_mul, integral_complex_ofReal]
  unfold productSample productLaw term
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin d => Parameter)
    (fun i => sample (z i) (x i) (g i))]
  simp_rw [contribution_integral]
  rw [prod_mul_distrib, Complex.ofReal_prod, mul_assoc]

/-- The phase of one lattice summand does not vary with the integration
variables. Taking norms commutes with each individual integral. -/
theorem integrand_norm_integral (z : Lattice d) (g : Group b length) (χ : Lattice d → ℂ)
    (x : Lattice d) :
    (∫ p, ‖integrand z g χ x p‖ ∂productLaw g) = ‖χ x * term z g x‖ := by
  rw [← integrand_integral z g χ x]
  unfold integrand
  simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (productSample_nonneg z g x _)]
  rw [integral_const_mul, integral_const_mul, integral_complex_ofReal, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (integral_nonneg (productSample_nonneg z g x))]

/-- Fubini's theorem for each signed choice. Both the coefficient and
the displacement vary with the choice, but the widths within it are fixed. -/
theorem exchange (z : Lattice d) (hl : ∀ i, 0 < length i)
    (χ : Lattice d → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1) (g : Group b length) :
    (∑' x, χ x * term z g x) = ∫ p, ∑' x, integrand z g χ x p ∂productLaw g := by
  have hs : Summable (fun x => ∫ p, ‖integrand z g χ x p‖ ∂productLaw g) := by
    simp_rw [integrand_norm_integral]
    exact term_summable z hl χ hχ g
  rw [← integral_tsum_of_summable_integral_norm (integrand_integrable z g χ) hs]
  exact tsum_congr fun x => (integrand_integral z g χ x).symm

/-- The full digit-box replacement by integrals of lattice Gaussian sums,
including all signs, finite index choices, and the absolute error. -/
theorem continuous_prefix (b : ℕ) (z : Lattice d) (hl : ∀ i, 0 < length i)
    (hd : d ≤ 2 * b) (hv : ∏ i, length i ≤ 2 ^ (2 * b))
    (χ : Lattice d → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1) :
    ‖(∑ x ∈ Fintype.piFinset (fun i => interval (z i) (length i)), χ x) -
      ∑ g : Group b length, ∫ p, ∑' x, integrand z g χ x p ∂productLaw g‖ ≤ eps (26 * b) := by
  simp_rw [← exchange z hl χ hχ]
  exact prefix_error b z hl hd hv χ hχ

/-! ## Exponential moment and a tail estimate

Only the coordinates of the fine integrals enter this estimate. Each
coarse integration already has a fixed bounded domain.
-/

/-- Squared length contributed by one positive quadrant. -/
def fineEnergy : Choice b L → Parameter → ℝ
  | none, _ => 0
  | some _, p => p.1 ^ 2 + p.2 ^ 2

def tilted (g : Choice b L) (p : Parameter) : ℝ :=
  exp (π * fineEnergy g p / 6) * density g p

theorem tilted_nonneg (g : Choice b L) (p : Parameter) : 0 ≤ tilted g p :=
  mul_nonneg (exp_pos _).le (density_pos _ _).le

theorem tilted_integrable (g : Choice b L) : Integrable (tilted g) (law g) := by
  cases g with
  | none =>
    rw [law]
    unfold tilted
    simp only [fineEnergy, mul_zero, zero_div, exp_zero, density, mul_one]
    exact integrable_const _
  | some a =>
    have h : Continuous (tilted (some a : Choice b L)) := by
      change Continuous (fun p : Parameter =>
        exp (π * (p.1 ^ 2 + p.2 ^ 2) / 6) * spread (p.1 + p.2))
      unfold spread
      fun_prop
    rw [law, Measure.prod_restrict]
    apply (envelope_integrable.integrableOn).mono' h.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    rw [Real.norm_of_nonneg (tilted_nonneg _ _)]
    exact tilted_le p hp

private theorem envelope_mass :
    (∫ p in (Set.Ioi (0 : ℝ)) ×ˢ Set.Ioi 0, envelope p ∂volume.prod volume) ≤ 1 := by
  rw [← Measure.prod_restrict]
  unfold envelope
  rw [integral_div, integral_prod_mul
    (fun t : ℝ => exp (-(π / 6) * t ^ 2)) (fun v : ℝ => exp (-(π / 6) * v ^ 2)),
    integral_gaussian_Ioi, show π / (π / 6) = 6 by field_simp]
  rw [div_le_iff₀ (by positivity), one_mul]
  have ha := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hb := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hc : 3 / 2 ≤ √(3 : ℝ) := by nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  nlinarith

/-- A single exponential moment is bounded by one even for a fine
window before cancellation with the opposite displacement. -/
theorem tilted_mass (g : Choice b L) : (∫ p, tilted g p ∂law g) ≤ 1 := by
  have hi := tilted_integrable g
  cases g with
  | none =>
    rw [law, integral_prod _ hi]
    simp only [tilted, fineEnergy, density, mul_zero, zero_div, exp_zero, mul_one,
      integral_dirac]
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_one, sub_zero]
  | some a =>
    rw [law, Measure.prod_restrict] at hi ⊢
    exact (setIntegral_mono_on hi envelope_integrable.integrableOn
      (measurableSet_Ioi.prod measurableSet_Ioi) tilted_le).trans envelope_mass

def energySum (g : Group b length) (p : Fin d → Parameter) : ℝ :=
  ∑ i, fineEnergy (g i) (p i)

def majorant (g : Group b length) (p : Fin d → Parameter) : ℝ :=
  ∏ i, tilted (g i) (p i)

private theorem majorant_nonneg (g : Group b length) (p : Fin d → Parameter) :
    0 ≤ majorant g p :=
  Finset.prod_nonneg fun _ _ => tilted_nonneg _ _

theorem majorant_integrable (g : Group b length) :
    Integrable (majorant g) (productLaw g) :=
  Integrable.fintype_prod (f := fun i => tilted (g i))
    (μ := fun i => law (g i)) fun _ => tilted_integrable _

theorem majorant_mass (g : Group b length) : (∫ p, majorant g p ∂productLaw g) ≤ 1 := by
  unfold majorant productLaw
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin d => Parameter)
    (fun i => tilted (g i))]
  exact Finset.prod_le_one (fun _ _ => integral_nonneg (tilted_nonneg _))
    fun _ _ => tilted_mass _

private theorem orientation_norm (g : Choice b L) : ‖orientation g‖ = 1 := by
  rw [orientation, norm_mul, PairInterval.sign_norm, one_mul]
  rcases g with _ | ⟨_, neg⟩
  · simp [displacement]
  · cases neg <;> simp [displacement, direction]

private theorem density_eq (g : Group b length) (p : Fin d → Parameter) :
    (∏ i, density (g i) (p i)) = exp (-(π * energySum g p / 6)) * majorant g p := by
  unfold majorant tilted
  rw [prod_mul_distrib, ← exp_sum, ← sum_div, ← mul_sum, ← mul_assoc, exp_neg,
    energySum, inv_mul_cancel₀ (exp_pos _).ne', one_mul]

/-- Absolute convergence and a bound uniform in all the moving centers. -/
theorem lattice_mass (z : Lattice d) (hl : ∀ i, 0 < length i)
    (χ : Lattice d → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1) (g : Group b length) (p : Fin d → Parameter) :
    Summable (fun x => ‖integrand z g χ x p‖) ∧
      ‖∑' x, integrand z g χ x p‖ ≤
        (∏ i, ((1 : ℝ) + length i)) * exp (-(π * energySum g p / 6)) * majorant g p := by
  let T := fun i => width (axis (g i))
  let e := fun i => movingCenter (z i) (g i) (p i)
  let w := ∏ i, density (g i) (p i)
  have hw : 0 ≤ w := Finset.prod_nonneg fun _ _ => (density_pos _ _).le
  have hT (i) : 0 < T i := PairInterval.width_pos (hl i) _
  have hs := (Poisson.hasSum_sample hT e).summable.mul_left w
  have hb (x) : ‖integrand z g χ x p‖ ≤ w * Poisson.sample T e x := by
    rw [integrand, norm_mul, norm_mul, norm_prod, Complex.norm_real,
      Real.norm_of_nonneg (productSample_nonneg _ _ _ _)]
    simp_rw [orientation_norm, Finset.prod_const_one, mul_one]
    refine (mul_le_of_le_one_left (productSample_nonneg _ _ _ _) (hχ x)).trans_eq ?_
    rw [productSample, Poisson.sample_eq_product]
    simp only [sample, prod_mul_distrib, T, w, e]
  have ht := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨ht, (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum hb hs).trans ?_)⟩
  rw [tsum_mul_left, mul_comm w]
  have hm : (∑' x, Poisson.sample T e x) ≤ ∏ i, ((1 : ℝ) + length i) :=
    (Poisson.mass_sample hT e).trans (prod_le_prod
      (fun i _ => add_nonneg zero_le_one (hT i).le)
      (fun i _ => add_le_add le_rfl (PairInterval.width_bounds (hl i) _).2))
  refine (mul_le_mul_of_nonneg_right hm hw).trans_eq ?_
  rw [show w = _ from density_eq g p, mul_assoc]

/-- Integrability of the whole series as a function of the parameters. -/
theorem lattice_integrable (z : Lattice d) (hl : ∀ i, 0 < length i)
    (χ : Lattice d → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1) (g : Group b length) :
    Integrable (fun p => ∑' x, integrand z g χ x p) (productLaw g) := by
  have hm := (majorant_integrable g).const_mul (∏ i, ((1 : ℝ) + length i))
  apply hm.mono' (AEStronglyMeasurable.tsum
    (fun x => (integrand_integrable z g χ x).aestronglyMeasurable))
  refine Filter.Eventually.of_forall fun p => (lattice_mass z hl χ hχ g p).2.trans ?_
  have hp : 0 ≤ energySum g p := by
    apply Finset.sum_nonneg
    intro i _
    cases g i <;> simp only [fineEnergy] <;> positivity
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)))) (majorant_nonneg g p)

/-- Apply any pointwise estimate for the discarded exponential factor.
This includes unions of omitted boxes with a common bound. -/
theorem discarded_integral (z : Lattice d) (hl : ∀ i, 0 < length i)
    (χ : Lattice d → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1) (g : Group b length)
    {A : ℝ} (ha : 0 ≤ A) {S : Set (Fin d → Parameter)} (hs : MeasurableSet S)
    (hout : ∀ p ∈ S, exp (-(π * energySum g p / 6)) ≤ A) :
    ‖∫ p in S, ∑' x, integrand z g χ x p ∂productLaw g‖ ≤
      (∏ i, ((1 : ℝ) + length i)) * A := by
  let M := ∏ i, ((1 : ℝ) + length i)
  have hm := (majorant_integrable g).const_mul (M * A)
  have hm0 : 0 ≤ M := by unfold M; positivity
  have hf : ∀ᵐ p ∂(productLaw g).restrict S,
      ‖∑' x, integrand z g χ x p‖ ≤ M * A * majorant g p := by
    filter_upwards [ae_restrict_mem hs] with p hp
    exact (lattice_mass z hl χ hχ g p).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hout p hp) hm0) (majorant_nonneg g p))
  refine (norm_integral_le_of_norm_le hm.integrableOn hf).trans ?_
  rw [integral_const_mul]
  apply mul_le_of_le_one_right (mul_nonneg hm0 ha)
  exact (setIntegral_le_integral (majorant_integrable g)
    (Filter.Eventually.of_forall (majorant_nonneg g))).trans (majorant_mass g)

/-! ## Uniform truncation of the region of integration -/

private theorem choice_budget (hL : L ≤ 2 ^ (2 * b)) :
    1 + 4 * levels (precision b) L ≤ (128 * (b + 1)) ^ 2 := by
  let u := Nat.clog 2 (PairProducts.m (precision b))
  have hu : u ≤ 128 * (b + 1) := by
    unfold u
    rw [precision_eq]
    exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have he : levels (precision b) L ≤ 1 + (u + 1) / 2 + 2 * b := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul_left _ hL
  have hm : levels (precision b) L ≤ 128 * (b + 1) := by omega
  nlinarith

/-- A coarse bound on the number of groups for the absolute error budget. -/
theorem group_budget (hl : ∀ i, 0 < length i) (hv : ∏ i, length i ≤ 2 ^ (2 * b)) :
    Fintype.card (Group b length) ≤ 2 ^ (2 * Precision.bits b d) := by
  rw [card_group]
  have hL (i : Fin d) : length i ≤ 2 ^ (2 * b) :=
    (Finset.single_le_prod' (f := length) (fun j _ => hl j) (mem_univ i)).trans hv
  calc
    _ ≤ ((128 * (b + 1)) ^ 2) ^ d := by
      simpa only [card_univ, Fintype.card_fin] using
        prod_le_pow_card Finset.univ (fun i => 1 + 4 * levels (precision b) (length i))
          ((128 * (b + 1)) ^ 2) (fun i _ => choice_budget (hL i))
    _ ≤ ((2 ^ Nat.clog 2 (128 * (b + 1))) ^ 2) ^ d :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _) _
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, Precision.bits]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)

private theorem lattice_budget (hl : ∀ i, 0 < length i)
    (hd : d ≤ 2 * b) (hv : ∏ i, length i ≤ 2 ^ (2 * b)) :
    (∏ i, ((1 : ℝ) + length i)) ≤ 2 ^ (4 * b) := by
  calc
    _ ≤ ∏ i, (2 : ℝ) * length i := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro i _
      have h : (1 : ℝ) ≤ length i := by exact_mod_cast hl i
      linarith
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        show 4 * b = 2 * b + 2 * b by omega, pow_add]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hd) (by exact_mod_cast hv)
        (by positivity) (by positivity)

/-- An omitted set may be different for every group. Its points must have
large squared norm in the fine variables alone. -/
def Cutoff (keep : Group b length → Set (Fin d → Parameter)) : Prop :=
  ∀ g, MeasurableSet (keep g) ∧
    ∀ p ∈ (keep g)ᶜ, 961 * (Precision.bits b d : ℝ) ≤ energySum g p

private theorem cutoff_factor {r : ℝ} {u : ℕ} (h : 961 * (u : ℝ) ≤ r) :
    exp (-(π * r / 6)) ≤ eps (480 * u) := by
  have h0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) u]
  rw [eps, one_div, inv_pow, exp_neg]
  apply inv_anti₀ (by positivity)
  refine (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
    (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ exp 1) (480 * u)).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  push_cast
  linarith only [h, Nat.cast_nonneg (α := ℝ) u, mul_le_mul_of_nonneg_right pi_gt_three.le h0]

/-- Integral representation restricted to the regions retained for each group. -/
def truncated (z : Lattice d) (χ : Lattice d → ℂ)
    (keep : Group b length → Set (Fin d → Parameter)) : ℂ :=
  ∑ g : Group b length, ∫ p in keep g, ∑' x, integrand z g χ x p ∂productLaw g

theorem truncation_error (z : Lattice d) (hl : ∀ i, 0 < length i)
    (hd : d ≤ 2 * b) (hv : ∏ i, length i ≤ 2 ^ (2 * b))
    (χ : Lattice d → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1)
    {keep : Group b length → Set (Fin d → Parameter)} (hk : Cutoff keep) :
    ‖expansion b z length χ - truncated z χ keep‖ ≤ eps (100 * Precision.bits b d) := by
  let Λ := Precision.bits b d
  have hΛ : b ≤ Λ := Precision.base_le_bits _ _
  have hN : (Fintype.card (Group b length) : ℝ) ≤ 2 ^ (2 * Λ) := by
    exact_mod_cast group_budget hl hv
  let M := ∏ i, ((1 : ℝ) + length i)
  rw [expansion, truncated, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => M * eps (480 * Λ)) ?_).trans ?_)
  · intro g _
    rw [exchange z hl χ hχ g, ← setIntegral_compl (hk g).1 (lattice_integrable z hl χ hχ g)]
    exact discarded_integral z hl χ hχ g (Precision.eps_pos _).le (hk g).1.compl
      (fun p hp => cutoff_factor ((hk g).2 p hp))
  · rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
    have hm : 0 ≤ M := by unfold M; positivity
    apply (mul_le_mul_of_nonneg_right (mul_le_mul hN (lattice_budget hl hd hv) hm
      (by positivity)) (Precision.eps_pos (480 * Λ)).le).trans
    rw [← pow_add]
    apply Precision.scale_eps_le
    change 2 * Λ + 4 * b + 100 * Λ ≤ 480 * Λ
    omega

/-- Window replacement and the total loss from restricting the integrations.
The covering property is the only geometric input to this estimate. -/
theorem truncated_prefix (z : Lattice d) (hl : ∀ i, 0 < length i)
    (hd : d ≤ 2 * b) (hv : ∏ i, length i ≤ 2 ^ (2 * b))
    (χ : Lattice d → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1)
    {keep : Group b length → Set (Fin d → Parameter)} (hk : Cutoff keep) :
    ‖(∑ x ∈ Fintype.piFinset (fun i => interval (z i) (length i)), χ x) -
      truncated z χ keep‖ ≤ eps (26 * b) + eps (100 * Precision.bits b d) :=
  (norm_sub_le_norm_sub_add_norm_sub _ (expansion b z length χ) _).trans
    (add_le_add (prefix_error b z hl hd hv χ hχ)
      (truncation_error z hl hd hv χ hχ hk))

/-! ## The equal-width grid

The positive fine variables are rounded up to the far endpoints of
their cells. We extend this rule by reflection outside the positive
quadrant, where the product measure vanishes. The cell that touches
zero includes zero. The coarsest integral is never subdivided.
-/

/-- Far endpoint of the cell containing a nonnegative coordinate. -/
def ceilingPoint (δ t : ℝ) : ℝ := δ * max 1 (⌈|t| / δ⌉₊ : ℝ)

def cellEnergy (δ : ℝ) : Choice b L → Parameter → ℝ
  | none, _ => 1
  | some _, p => ceilingPoint δ p.1 ^ 2 + ceilingPoint δ p.2 ^ 2

def retained (δ : ℝ) (g : Group b length) : Set (Fin d → Parameter) :=
  {p | ∑ i, cellEnergy δ (g i) (p i) ≤ 1024 * (Precision.bits b d : ℝ)}

private theorem measurable_ceilingPoint (δ : ℝ) : Measurable (ceilingPoint δ) := by
  have hn : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
  exact measurable_const.mul (measurable_const.max
    (hn.comp ((measurable_id.abs.div_const δ).nat_ceil)))

private theorem measurable_cellEnergy (δ : ℝ) (g : Choice b L) :
    Measurable (cellEnergy δ g) := by
  cases g with
  | none => exact measurable_const
  | some a =>
    exact (((measurable_ceilingPoint δ).comp measurable_fst).pow_const 2).add
      (((measurable_ceilingPoint δ).comp measurable_snd).pow_const 2)

theorem retained_measurable (δ : ℝ) (g : Group b length) : MeasurableSet (retained δ g) := by
  unfold retained
  apply measurableSet_le _ measurable_const
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_cellEnergy δ (g i)).comp (measurable_pi_apply i)

private theorem ceilingPoint_sq {δ : ℝ} (hδ : 1 ≤ δ) (t : ℝ) :
    31 * ceilingPoint δ t ^ 2 ≤ 32 * t ^ 2 + 992 * δ ^ 2 := by
  have hp : 0 < δ := by linarith
  have h : ceilingPoint δ t ≤ |t| + δ := by
    rw [ceilingPoint, mul_comm, ← le_div_iff₀ hp, add_div, div_self hp.ne']
    exact max_le (le_add_of_nonneg_left (by positivity)) (Nat.ceil_lt_add_one (by positivity)).le
  have h0 : 0 ≤ ceilingPoint δ t := by unfold ceilingPoint; positivity
  nlinarith only [sq_abs t, pow_le_pow_left₀ h0 h 2, sq_nonneg (|t| - 31 * δ)]

private theorem cellEnergy_le {δ : ℝ} (hδ : 1 ≤ δ) (g : Choice b L) (p : Parameter) :
    31 * cellEnergy δ g p ≤ 32 * fineEnergy g p + 1984 * δ ^ 2 := by
  cases g with
  | none =>
    simp only [cellEnergy, fineEnergy]
    nlinarith
  | some _ =>
    simp only [cellEnergy, fineEnergy]
    linarith only [ceilingPoint_sq hδ p.1, ceilingPoint_sq hδ p.2]

/-- The grid retains every cell that meets the ball of squared radius
`961 * λ` in the fine variables. This condition is uniform in the choice
of endpoints, directions and widths. -/
theorem retained_cutoff {δ : ℝ} (hδ : 1 ≤ δ)
    (hcap : 2 * (d : ℝ) * δ ^ 2 ≤ Precision.bits b d) :
    Cutoff (length := length) (b := b) (retained δ) := by
  intro g
  refine ⟨retained_measurable δ g, ?_⟩
  intro p hp
  have h : 1024 * (Precision.bits b d : ℝ) < ∑ i, cellEnergy δ (g i) (p i) :=
    lt_of_not_ge hp
  have he := sum_le_sum (s := Finset.univ) fun i _ => cellEnergy_le hδ (g i) (p i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at he
  unfold energySum
  linarith only [h, he, hcap]

/-- An integer width computed by one integer division and one square root. -/
def gridWidth (b d : ℕ) := Nat.sqrt (Precision.bits b d / (2 * d))

theorem gridWidth_spec (b : ℕ) (hd : 0 < d) :
    1 ≤ (gridWidth b d : ℝ) ∧
    2 * (d : ℝ) * (gridWidth b d : ℝ) ^ 2 ≤ Precision.bits b d := by
  have hs : 2 ≤ Nat.clog 2 (128 * (b + 1)) :=
    le_trans (by decide : 2 ≤ Nat.clog 2 4) (Nat.clog_mono_right 2 (by omega))
  have hc : 2 * d ≤ Precision.bits b d := by
    unfold Precision.bits
    rw [mul_comm 2]
    exact (Nat.mul_le_mul_left d hs).trans (Nat.le_add_left _ _)
  have h0 : 0 < gridWidth b d := Nat.sqrt_pos.mpr (Nat.div_pos hc (by positivity))
  have h1 : 2 * d * (gridWidth b d) ^ 2 ≤ Precision.bits b d := by
    rw [pow_two]
    exact (Nat.mul_le_mul_left _ (Nat.sqrt_le _)).trans (Nat.mul_div_le _ _)
  constructor
  · exact_mod_cast (show 1 ≤ gridWidth b d from h0)
  · exact_mod_cast h1

/-- The exact box sum is approximated by the prescribed equal-width grid
of continuous Gaussian integrals. The bound is absolute for every character
of norm at most one. -/
theorem grid_prefix (z : Lattice d) (hl : ∀ i, 0 < length i)
    (hd0 : 0 < d) (hd : d ≤ 2 * b) (hv : ∏ i, length i ≤ 2 ^ (2 * b))
    (χ : Lattice d → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1) :
    ‖(∑ x ∈ Fintype.piFinset (fun i => interval (z i) (length i)), χ x) -
      truncated z χ (retained (gridWidth b d) (b := b) (length := length))‖ ≤
        eps (26 * b) + eps (100 * Precision.bits b d) := by
  have h := gridWidth_spec b hd0
  exact truncated_prefix z hl hd hv χ hχ (retained_cutoff h.1 h.2)

/-! ## A common reference center -/

theorem displacement_sq (g : Choice b L) : displacement g ^ 2 = 1 := by
  rcases g with _ | ⟨_, neg⟩
  · simp [displacement]
  · cases neg <;> simp [displacement, direction]

theorem ceilingPoint_lower {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : |t| ≤ ceilingPoint δ t := by
  rw [ceilingPoint, mul_comm, ← div_le_iff₀ hδ]
  exact (Nat.le_ceil _).trans (le_max_right _ _)

private theorem shift_le {δ : ℝ} (hδ : 0 < δ) (z : ℤ) (hL : 0 < L) (g : Choice b L)
    (p : Parameter) (hc : g = none → |p.1| ≤ 1) :
    ((movingCenter z g p - center z (axis g)) / width (axis g)) ^ 2 ≤ cellEnergy δ g p := by
  have hw := PairInterval.width_pos hL (axis g)
  have hs : (movingCenter z g p - center z (axis g)) / width (axis g) =
      displacement g * p.1 := by
    rw [movingCenter, add_sub_cancel_left]
    field_simp
  rw [hs, mul_pow, displacement_sq, one_mul]
  cases g with
  | none =>
    simpa only [cellEnergy, sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hc rfl) 2
  | some a =>
    have ht := pow_le_pow_left₀ (abs_nonneg _) (ceilingPoint_lower hδ p.1) 2
    rw [sq_abs] at ht
    exact ht.trans (le_add_of_nonneg_right (sq_nonneg _))

/-- Every moving center in a retained cell is close to its endpoint
in the rescaled metric. A coarse coordinate is integrated over `(0, 1]`. -/
theorem movingCenter_bound {δ : ℝ} (hδ : 0 < δ) (z : Lattice d)
    (hl : ∀ i, 0 < length i) (g : Group b length)
    {p : Fin d → Parameter} (hp : p ∈ retained δ g) (hc : ∀ i, g i = none → |(p i).1| ≤ 1) :
    (∑ i, ((movingCenter (z i) (g i) (p i) - center (z i) (axis (g i))) /
      width (axis (g i))) ^ 2) ≤ 1024 * (Precision.bits b d : ℝ) :=
  (sum_le_sum fun i _ => shift_le hδ (z i) (hl i) (g i) (p i) (hc i)).trans hp

private theorem coarse_support (g : Choice b L) :
    ∀ᵐ p ∂law g, g = none → |p.1| ≤ 1 := by
  cases g with
  | none =>
    rw [law, Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
    intro _
    rw [abs_of_pos hp.1.1]
    exact hp.1.2
  | some _ => exact Filter.Eventually.of_forall fun _ h => by cases h

/-- Under the actual integration measure, the displacement bound needs
no additional assumption on the coarse coordinates. -/
theorem movingCenter_ae {δ : ℝ} (hδ : 0 < δ) (z : Lattice d)
    (hl : ∀ i, 0 < length i) (g : Group b length) :
    ∀ᵐ p ∂(productLaw g).restrict (retained δ g),
      (∑ i, ((movingCenter (z i) (g i) (p i) - center (z i) (axis (g i))) /
        width (axis (g i))) ^ 2) ≤ 1024 * (Precision.bits b d : ℝ) := by
  have hc : ∀ᵐ p ∂productLaw g, ∀ i, g i = none → |(p i).1| ≤ 1 :=
    Filter.eventually_all.2 fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun i => law (g i)) (i := i)).eventually
        (coarse_support (g i))
  filter_upwards [ae_restrict_mem (retained_measurable δ g), ae_restrict_of_ae hc]
    with p hp hcp
  exact movingCenter_bound hδ z hl g hp hcp

end DLog.ContinuousWindow
