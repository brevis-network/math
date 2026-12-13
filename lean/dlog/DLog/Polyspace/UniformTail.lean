import DLog.Polyspace.MovingPoisson
import DLog.Polyspace.PrefixBlocks

/-!
# A fixed finite lattice sum on the retained integration grid

Every family of signed windows uses one reduction and one closed ball
at its reference center. The choice of coefficients is independent of
the integration variables. Following the two Poisson transformations,
we integrate the omitted Gaussian tail against the absolute window
weight. Its total mass is at most one, uniformly in the family.

Here `m + n` is the full lattice rank and `Precision.bits b (m + n)` is λ.
The error for a valid scalar request is measured before Fourier averaging.
All integrals in this file are exact. Numerical evaluation enters through
separate local error estimates.
-/

noncomputable section

namespace DLog.UniformTail

open Finset MeasureTheory
open DLog.ContinuousWindow (productLaw retained gridWidth)
open DLog.MovingPoisson
open DLog.Precision (Frame bits eps)
open DLog.RationalGeometry (QMat QV castMatrix castVec)
open DLog.Triangular (Z V)

variable {b d m n B : ℕ}

/-! ## Motion under the actual product measure -/

section Motion

open DLog.ContinuousWindow (Choice Parameter movingCenter axis displacement)
open DLog.PairInterval (center width)

private theorem shift_sq {l : ℕ} (hl : 0 < l) (z : ℤ) (g : Choice b l) (p : Parameter) :
    ((movingCenter z g p - center z (axis g)) / width (axis g)) ^ 2 = p.1 ^ 2 := by
  have hw := PairInterval.width_pos hl (axis g)
  have he : (movingCenter z g p - center z (axis g)) / width (axis g) =
      displacement g * p.1 := by
    rw [movingCenter, add_sub_cancel_left]
    field_simp
  rw [he, mul_pow, ContinuousWindow.displacement_sq, one_mul]

/-- The squared displacement budget holds almost everywhere on the
retained part of the integration domain, including the coarse axes. -/
theorem displacement_ae {L : Fin d → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (z : Z d) (hl : ∀ i, 0 < L i) (g : Family b L) :
    ∀ᵐ p ∂(productLaw g).restrict (retained δ g),
      (∑ i, (p i).1 ^ 2) ≤ 1024 * (bits b d : ℝ) := by
  filter_upwards [ContinuousWindow.movingCenter_ae hδ z hl g] with p hp
  exact (sum_congr rfl (fun i _ => shift_sq (hl i) (z i) (g i) (p i))).symm.le.trans hp

end Motion

/-! ## Size of the enlarged reference ball -/

/-- The extra factor 64 in the squared enumeration radius still fits
the width bound at the same bit parameter. -/
theorem enlarged_bits_le (hd : d ≤ 2 * b) :
    64 * bits b d ≤ (128 * (b + 1)) ^ 2 := by
  let M := 128 * (b + 1)
  have hc : Nat.clog 2 M ≤ M := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hp := Nat.mul_le_mul hd hc
  change 64 * (b + d * Nat.clog 2 M) ≤ M ^ 2
  unfold M at *
  nlinarith

theorem reference_volume (hd : 1 ≤ d) (hb : d ≤ 2 * b) :
    let R := refRadius b d
    ((d : ℝ) + 1) * Real.exp (Real.pi * d) *
      (2 * max (Real.sqrt d) (R / Real.sqrt d)) ^ d ≤ 2 ^ (4 * bits b d) := by
  intro R
  let M := 128 * (b + 1)
  let k := Nat.clog 2 M
  have hM : M ≤ 2 ^ k := Nat.le_pow_clog (by decide) _
  have hM' : (M : ℝ) ≤ 2 ^ k := by exact_mod_cast hM
  have hdim : d + 1 ≤ M := by unfold M; omega
  have hr : R ^ 2 = 64 * ((64 * bits b d : ℕ) : ℝ) := by
    unfold R refRadius
    rw [Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4096) (Nat.cast_nonneg _))]
    push_cast
    ring
  refine Precision.nodes_le_of (k := k) hd (Nat.le_add_left _ _) ?_ ?_
    ((Real.sqrt_nonneg _).trans (le_max_left _ _)) ?_
  · exact_mod_cast hdim.trans hM
  · have h : 81 ≤ M := by unfold M; omega
    exact Precision.exp_pi_le.trans (by exact_mod_cast h.trans hM)
  · exact (Precision.width_le_sq (by unfold M; omega : 16 ≤ M) hd hdim
      (enlarged_bits_le hb) hr).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hM' 2)

variable {A : Matrix (Fin m) (Fin n) ℝ} {L : Fin (m + n) → ℕ}

section Frame

variable {g : Family b L} (H : Frame.{0} A (castVec (widths g)))

/-- All internal nodes and leaves at the enlarged radius are counted.
The center need not belong to a fundamental region. -/
theorem reference_visits_le (c : V n) (z : Z (m + n))
    (hd : 1 ≤ m + n) (hb : m + n ≤ 2 * b) :
    let t := H.center c (centers z g 0)
    let s := (H.right ++ Enumeration.dual H.left).reverse
    Enumeration.visits (ExactBall.choices t s (refRadius b (m + n))) s [] ≤
      2 ^ (4 * bits b (m + n)) := by
  intro t s
  have hs := ExactBall.inBall t H.run.order.2 (refRadius b (m + n))
  have hv := H.run.weighted_visits_le Box.gaussianMass H.dim hd (Real.sqrt_nonneg _) hs
  exact_mod_cast hv.trans (reference_volume hd hb)

/-- Cardinality of the coefficient set, including points on the sphere. -/
theorem reference_card_le (c : V n) (z : Z (m + n))
    (hd : 1 ≤ m + n) (hb : m + n ≤ 2 * b) :
    (referenceBall H c z).card ≤ 2 ^ (4 * bits b (m + n)) :=
  (ExactBall.card_ball_le_visits (H.center c (centers z g 0)) H.run.order.2
    (refRadius b (m + n))).trans (reference_visits_le H c z hd hb)

/-- Both the tail and the residual energy bound hold under the same
restricted measure. The latter is used for the Taylor approximation
at each retained lattice point. -/
theorem lattice_bounds_ae {δ : ℝ} (hδ : 0 < δ) (c : V n) (z : Z (m + n))
    (hl : ∀ i, 0 < L i) (hd : 2 ≤ m + n) (hb : m + n ≤ 2 * b) :
    ∀ᵐ p ∂(productLaw g).restrict (retained δ g),
      ‖(∑' q, term H c (centers z g p) q) -
        ∑ q ∈ referenceBall H c z, term H c (centers z g p) q‖ ≤
        eps (1535 * bits b (m + n)) ∧
      ∀ q ∈ referenceBall H c z, energy H c (centers z g p) q ≤
        9216 * (bits b (m + n) : ℝ) := by
  filter_upwards [displacement_ae hδ z hl g] with p hp
  exact ⟨shared_tail_bits H c z hl hd hb hp, fun _ hq => inside_referenceBall H c z hl hp hq⟩

/-- Integrated error on any parameter region obeying the displacement
budget. The determinant, reciprocal covolume and absolute weight have
already been included. There is no factor for the volume of the region. -/
theorem integral_error_of_displacement (c : V n) (z : Z (m + n))
    (hl : ∀ i, 0 < L i) (hd : 2 ≤ m + n) (hb : m + n ≤ 2 * b)
    (hv : ∏ i, L i ≤ 2 ^ (2 * b)) (hB : 1 ≤ B) (hmax : ∀ i, L i ≤ B)
    (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b)) (ha : ∀ i j, |A i j| ≤ 1)
    {S : Set (Params (m + n))} (hs : ∀ᵐ p ∂(productLaw g).restrict S,
      (∑ i, (p i).1 ^ 2) ≤ 1024 * (bits b (m + n) : ℝ)) :
    ‖(∫ p in S, transformed c z g H p ∂productLaw g) -
      ∫ p in S, finiteKernel H c z p ∂productLaw g‖ ≤ eps (1529 * bits b (m + n)) := by
  let e := eps (1529 * bits b (m + n))
  have hi := (amplitude_integrable g).norm
  have hp : ∀ᵐ p ∂(productLaw g).restrict S,
      ‖transformed c z g H p - finiteKernel H c z p‖ ≤ ‖amplitude g p‖ * e :=
    hs.mono fun _ hp => finiteKernel_error H c z hl hd hb hv hB hmax hbudget ha hp
  rw [← integral_sub (transformed_integrable c z hl g H).integrableOn
    (finiteKernel_integrable H c z).integrableOn]
  refine (norm_integral_le_of_norm_le (hi.mul_const e).integrableOn hp).trans ?_
  rw [integral_mul_const]
  exact mul_le_of_le_one_left (Precision.eps_pos _).le
    ((setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans
      (amplitude_mass g))

/-- The cutoff centers are fixed before any point of the retained grid
is integrated. -/
theorem family_error {δ : ℝ} (hδ : 0 < δ) (c : V n) (z : Z (m + n))
    (hl : ∀ i, 0 < L i) (hd : 2 ≤ m + n) (hb : m + n ≤ 2 * b)
    (hv : ∏ i, L i ≤ 2 ^ (2 * b)) (hB : 1 ≤ B) (hmax : ∀ i, L i ≤ B)
    (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b)) (ha : ∀ i j, |A i j| ≤ 1) :
    ‖(∫ p in retained δ g, ∑' x, ContinuousWindow.integrand z g
        (WindowTheta.phase A c) x p ∂productLaw g) -
      ∫ p in retained δ g, finiteKernel H c z p ∂productLaw g‖ ≤
        eps (1529 * bits b (m + n)) := by
  simp_rw [second_poisson c z hl g H]
  exact integral_error_of_displacement H c z hl hd hb hv hB hmax hbudget ha
    (displacement_ae hδ z hl g)

end Frame

/-! ## Combining the signed families -/

section Families

abbrev Frames (A : Matrix (Fin m) (Fin n) ℝ) (b : ℕ) (L : Fin (m + n) → ℕ) :=
  ∀ g : Family b L, Frame.{0} A (castVec (widths g))

variable (H : Frames A b L)

/-- Exact value with both cutoffs applied. The retained set is a union
of cells of the integer grid. The same finite coefficient set works
on every one of those cells. -/
def gridValue (c : V n) (z : Z (m + n)) : ℂ :=
  ∑ g : Family b L, ∫ p in retained (gridWidth b (m + n)) g,
    finiteKernel (H g) c z p ∂productLaw g

/-- The entire loss due to the shared lattice cutoff. -/
theorem tail_error (c : V n) (z : Z (m + n))
    (hl : ∀ i, 0 < L i) (hd : 2 ≤ m + n) (hb : m + n ≤ 2 * b)
    (hv : ∏ i, L i ≤ 2 ^ (2 * b)) (hB : 1 ≤ B) (hmax : ∀ i, L i ≤ B)
    (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b)) (ha : ∀ i j, |A i j| ≤ 1) :
    ‖ContinuousWindow.truncated z (WindowTheta.phase A c)
        (retained (gridWidth b (m + n)) (b := b) (length := L)) -
      gridValue H c z‖ ≤ eps (1527 * bits b (m + n)) := by
  have hδ := zero_lt_one.trans_le (ContinuousWindow.gridWidth_spec b
    (show 0 < m + n by omega)).1
  have hc : (univ : Finset (Family b L)).card ≤ 2 ^ (2 * bits b (m + n)) := by
    rw [card_univ]
    exact ContinuousWindow.group_budget hl hv
  exact Precision.sum_error_le _ _ _ hc
    (fun g _ => family_error (H g) hδ c z hl hd hb hv hB hmax hbudget ha) (by omega)

/-- Error budget with each of the three analytic contributions visible. -/
theorem grid_error_split (c : V n) (z : Z (m + n))
    (hl : ∀ i, 0 < L i) (hd : 2 ≤ m + n) (hb : m + n ≤ 2 * b)
    (hv : ∏ i, L i ≤ 2 ^ (2 * b)) (hB : 1 ≤ B) (hmax : ∀ i, L i ≤ B)
    (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b)) (ha : ∀ i j, |A i j| ≤ 1) :
    ‖(∑ x ∈ Fintype.piFinset (fun i => Boundary.interval (z i) (L i)),
        WindowTheta.phase A c x) - gridValue H c z‖ ≤
      eps (26 * b) + eps (100 * bits b (m + n)) + eps (1527 * bits b (m + n)) := by
  have hw := ContinuousWindow.grid_prefix z hl (by omega) hb hv
    (WindowTheta.phase A c) (fun x => (WindowTheta.phase_norm A c x).le)
  have ht := tail_error H c z hl hd hb hv hB hmax hbudget ha
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hw ht)

private theorem combine (h : 1 ≤ b) (d : ℕ) :
    eps (26 * b) + eps (100 * bits b d) + eps (1527 * bits b d) ≤ eps (25 * b) := by
  have := Precision.base_le_bits b d
  have hu : eps (100 * bits b d) ≤ eps (27 * b) := Precision.eps_anti (by omega)
  have hv : eps (1527 * bits b d) ≤ eps (27 * b) := Precision.eps_anti (by omega)
  have h₁ : 2 * eps (27 * b) ≤ eps (26 * b) := by
    simpa only [pow_one] using Precision.scale_eps_le (i := 1) (j := 27 * b) (k := 26 * b) (by omega)
  have h₂ : 2 * eps (26 * b) ≤ eps (25 * b) := by
    simpa only [pow_one] using Precision.scale_eps_le (i := 1) (j := 26 * b) (k := 25 * b) (by omega)
  linarith only [hu, hv, h₁, h₂]

theorem grid_error (c : V n) (z : Z (m + n))
    (hl : ∀ i, 0 < L i) (hd : 2 ≤ m + n) (hb : m + n ≤ 2 * b)
    (hv : ∏ i, L i ≤ 2 ^ (2 * b)) (hB : 1 ≤ B) (hmax : ∀ i, L i ≤ B)
    (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b)) (ha : ∀ i j, |A i j| ≤ 1) :
    ‖(∑ x ∈ Fintype.piFinset (fun i => Boundary.interval (z i) (L i)),
        WindowTheta.phase A c x) - gridValue H c z‖ ≤ eps (25 * b) :=
  (grid_error_split H c z hl hd hb hv hB hmax hbudget ha).trans (combine (by omega) _)

/-- Finite sum of integrals, with the determinant factors moved out.
This expression can be evaluated one family and one coefficient at a time. -/
theorem gridValue_eq (c : V n) (z : Z (m + n)) :
    gridValue H c z =
      ∑ g : Family b L, (WindowTheta.det m n (castVec (widths g)) : ℂ) *
        ((H g).volume : ℂ)⁻¹ *
        ∑ q ∈ referenceBall (H g) c z,
          ∫ p in retained (gridWidth b (m + n)) g, weightedTerm (H g) c z q p ∂productLaw g := by
  exact sum_congr rfl fun g _ => finiteKernel_integral (H g) c z _

end Families

/-! ## Rational bilinear phases and scalar requests -/

section Request

open DLog.DigitPhase (sides corner lengths sideLength_eq)
open PrefixBlocks (Task)

/-- The frame used for each family is obtained from the algorithmic
basis change by `MovingPoisson.directFrame`. The datum for an empty box
does not require any lattice computation. -/
def gridBox (b : ℕ) (z : Z (d + d)) (L : Fin (d + d) → ℕ) (A : QMat d) (c : QV d) : ℂ :=
  if hl : ∀ i, 0 < L i then
    gridValue (b := b) (directFrame A hl) (castVec c) z
  else 0

/-- The same bound holds for the actual rational traversal using the
basis change computed from the input alone. -/
theorem direct_visits_le {L : Fin (d + d) → ℕ} (A : QMat d) (c : QV d) (z : Z (d + d))
    (hl : ∀ i, 0 < L i) (g : Family b L) (hd : 1 ≤ d) (hb : d ≤ b) :
    let I := referenceInput A c z g (Direct.changes d A (widths g))
    ExactBall.rationalVisits I.center I.sq (radiusSquare b (d + d)) ≤
      2 ^ (4 * bits b (d + d)) := by
  rw [directFrame_spec A hl g]
  dsimp only
  rw [referenceVisits_eq A c z g (directFrame A hl g)]
  exact reference_visits_le (directFrame A hl g) _ _ (by omega) (by omega)

/-- The exact retained expression, summing coefficients by the rational
closed-ball traversal. The callback at a leaf supplies its full integral. -/
theorem gridBox_eq_directFold {L : Fin (d + d) → ℕ} (b : ℕ) (z : Z (d + d))
    (A : QMat d) (c : QV d) (hl : ∀ i, 0 < L i) :
    gridBox b z L A c =
      ∑ g : Family b L, directFold A c z g
        (leafIntegral A c z hl g (retained (gridWidth b (d + d)) g)) := by
  rw [gridBox, dif_pos hl]
  exact sum_congr rfl fun g _ => integral_directFold A c z hl g _

/-- A local absolute error of 2^(-k-6λ) for each coefficient integral
suffices for an error of 2^(-k) over the whole grid. The two cardinality
bounds apply to families and lattice points. Each callback already sums
the retained cells for its coefficient. -/
theorem directFold_error {L : Fin (d + d) → ℕ} (z : Z (d + d)) (A : QMat d) (c : QV d)
    (hl : ∀ i, 0 < L i) (hd : 1 ≤ d) (hb : d ≤ b) (hv : ∏ i, L i ≤ 2 ^ (2 * b))
    (k : ℕ) (f : Family b L → List ℤ → ℂ)
    (hf : ∀ g : Family b L, ∀ q ∈ referenceBall (directFrame A hl g) (castVec c) z,
      let xs := ExactBall.coordinates _ q
      ‖leafIntegral A c z hl g (retained (gridWidth b (d + d)) g) xs - f g xs‖ ≤
        eps (6 * bits b (d + d) + k)) :
    ‖gridBox b z L A c - ∑ g : Family b L, directFold A c z g (f g)‖ ≤ eps k := by
  let Λ := bits b (d + d)
  have hc : (univ : Finset (Family b L)).card ≤ 2 ^ (2 * Λ) := by
    rw [card_univ]
    exact ContinuousWindow.group_budget hl hv
  rw [gridBox_eq_directFold b z A c hl]
  refine Precision.sum_error_le (n := 2 * Λ + k) _ _ _ hc ?_ rfl
  intro g _
  rw [directFold_eq A c z hl, directFold_eq A c z hl]
  have hq := reference_card_le (directFrame A hl g) (castVec c) z (by omega) (by omega)
  exact Precision.sum_error_le _ _ _ hq (hf g) (by unfold Λ; omega)

theorem gridBox_error {L : Fin (d + d) → ℕ} (z : Z (d + d)) (A : QMat d) (c : QV d)
    (hl : ∀ i, 0 < L i) (hd : 1 ≤ d) (hb : d ≤ b) (hv : ∏ i, L i ≤ 2 ^ (2 * b))
    (hB : 1 ≤ B) (hmax : ∀ i, L i ≤ B) (hbudget : B ^ d ≤ 2 ^ (2 * b))
    (ha : ∀ i j, |castMatrix A i j| ≤ 1) :
    ‖(∑ x ∈ Fintype.piFinset (fun i => Boundary.interval (z i) (L i)),
        WindowTheta.phase (castMatrix A) (castVec c) x) -
      gridBox b z L A c‖ ≤ eps (25 * b) := by
  have hbd : B ^ (d + d) ≤ 2 ^ (4 * b) := by
    rw [pow_add, show 4 * b = 2 * b + 2 * b by omega, pow_add]
    exact Nat.mul_le_mul hbudget hbudget
  rw [gridBox, dif_pos hl]
  exact grid_error _ _ _ hl (by omega) (by omega) hv hB hmax hbd ha

def taskValue (T : Task d) : ℂ :=
  gridBox T.b (corner T.B T.u T.v T.k) (lengths T.B T.u T.v T.k) T.A T.c

theorem task_target (T : Task d) :
    T.target = ∑ x ∈ Fintype.piFinset (sides T.B T.u T.v T.k),
      WindowTheta.phase (castMatrix T.A) (castVec T.c) x := by
  rw [← DigitPhase.joined_box, sum_image DigitPhase.join_injective.injOn]
  apply sum_congr rfl
  intro x _
  rw [DigitPhase.join, WindowTheta.phase_append]
  simp [Poisson.e, PrefixBlocks.Task.phase, castMatrix, castVec, dotProduct, Matrix.mulVec]

theorem task_lengths {T : Task d} (hT : T.Valid) (i : Fin (d + d)) :
    0 < lengths T.B T.u T.v T.k i ∧ lengths T.B T.u T.v T.k i ≤ T.B := by
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨l,u,h,hu,he⟩ := (hT.sides i).1
    simp only [lengths, Fin.append_left, sideLength_eq, he, Nat.card_Ico]
    omega
  | right i =>
    obtain ⟨l,u,h,hu,he⟩ := (hT.sides i).2
    simp only [lengths, Fin.append_right, sideLength_eq, he, Nat.card_Ico]
    omega

theorem task_matrix {T : Task d} (hT : T.Valid) (i j : Fin d) :
    |castMatrix T.A i j| ≤ 1 := by
  obtain ⟨q, hq, _, hA, _⟩ := hT.denominator
  obtain ⟨a, ha, he⟩ := hA i j
  change |(T.A i j : ℝ)| ≤ 1
  rw [he]
  push_cast
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact_mod_cast ha.le

/-- Explicit scalar accuracy with no analytic hypothesis. This concerns
the exact finite grid of integrals at the fixed reference centers. -/
theorem task_error (T : Task d) (hT : T.Valid) :
    ‖T.target - taskValue T‖ ≤ eps (25 * T.b) := by
  rw [task_target]
  exact gridBox_error _ T.A T.c (fun i => (task_lengths hT i).1)
    hT.dimension.1 hT.dimension.2 ((DigitPhase.volume _ _ _ _).le.trans hT.volume)
    hT.radix (fun i => (task_lengths hT i).2) hT.budget (task_matrix hT)

/-- The signed window integral before either of the two cutoffs. -/
def taskWindow (T : Task d) : ℂ :=
  ContinuousWindow.expansion T.b (corner T.B T.u T.v T.k) (lengths T.B T.u T.v T.k)
    (WindowTheta.phase (castMatrix T.A) (castVec T.c))

/-- The same retained grid with the full lattice series. -/
def taskIntegral (T : Task d) : ℂ :=
  ContinuousWindow.truncated (corner T.B T.u T.v T.k)
    (WindowTheta.phase (castMatrix T.A) (castVec T.c))
    (retained (gridWidth T.b (d + d)) (b := T.b) (length := lengths T.B T.u T.v T.k))

theorem task_tail (T : Task d) (hT : T.Valid) :
    ‖taskIntegral T - taskValue T‖ ≤ eps (1527 * bits T.b (d + d)) := by
  have hl := fun i => (task_lengths hT i).1
  have hd := hT.dimension.1
  have hb := hT.dimension.2
  have hbd : T.B ^ (d + d) ≤ 2 ^ (4 * T.b) := by
    rw [pow_add, show 4 * T.b = 2 * T.b + 2 * T.b by omega, pow_add]
    exact Nat.mul_le_mul hT.budget hT.budget
  rw [taskValue, gridBox, dif_pos hl]
  exact tail_error _ _ _ hl (by omega) (by omega)
    ((DigitPhase.volume _ _ _ _).le.trans hT.volume)
    hT.radix (fun i => (task_lengths hT i).2) hbd (task_matrix hT)

/-- Separate bounds matching the inputs to the numerical integration
estimate. Each loss is absolute, before any Fourier cancellation. -/
theorem task_stages (T : Task d) (hT : T.Valid) :
    ‖T.target - taskWindow T‖ ≤ eps (26 * T.b) ∧
    ‖taskWindow T - taskIntegral T‖ ≤ eps (100 * bits T.b (d + d)) ∧
    ‖taskIntegral T - taskValue T‖ ≤ eps (100 * bits T.b (d + d)) := by
  have h := hT.dimension
  have hl := fun i => (task_lengths hT i).1
  have hd : 0 < d + d := by have := h.1; omega
  have hb : d + d ≤ 2 * T.b := by have := h.2; omega
  have hv := (DigitPhase.volume T.B T.u T.v T.k).le.trans hT.volume
  have hw := ContinuousWindow.gridWidth_spec T.b hd
  have he := fun x => (WindowTheta.phase_norm (castMatrix T.A) (castVec T.c) x).le
  rw [task_target]
  exact ⟨ContinuousWindow.prefix_error T.b _ hl hb hv _ he,
    ContinuousWindow.truncation_error _ hl hb hv _ he (ContinuousWindow.retained_cutoff hw.1 hw.2),
    (task_tail T hT).trans (Precision.eps_anti (by omega))⟩

/-- Transfer a numerical estimate on the finite grid to the accuracy
criterion for the retained integral with the full lattice series.
One bit of slack suffices for the omitted lattice tail. -/
theorem task_refines (T : Task d) (hT : T.Valid) {r : ℚ × ℚ}
    (hr : ‖RationalInput.value r - taskValue T‖ ≤ eps (22 * T.b + 1)) :
    ‖RationalInput.value r - taskIntegral T‖ ≤ eps (22 * T.b) := by
  have hb := hT.dimension.1.trans hT.dimension.2
  have hl := Precision.base_le_bits T.b (d + d)
  have he : ‖taskValue T - taskIntegral T‖ ≤ eps (22 * T.b + 1) := by
    rw [norm_sub_rev]
    exact (task_tail T hT).trans (Precision.eps_anti (by omega))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hr he).trans ?_)
  rw [← two_mul]
  simpa only [pow_one] using Precision.scale_eps_le (i := 1)
    (j := 22 * T.b + 1) (k := 22 * T.b) (by omega)

/-- Any rational evaluator reaching this local error on the finite
integrals meets the accuracy condition of the prefix solver. -/
theorem task_close (T : Task d) (hT : T.Valid) {r : ℚ × ℚ}
    (hr : ‖RationalInput.value r - taskValue T‖ ≤ eps (22 * T.b)) : T.Close r := by
  have hb := hT.dimension.1.trans hT.dimension.2
  have he : ‖taskValue T - T.target‖ ≤ eps (22 * T.b) := by
    rw [norm_sub_rev]
    exact (task_error T hT).trans (Precision.eps_anti (by omega))
  have ht := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hr he)
  rw [← two_mul] at ht
  have hq : 2 * eps (22 * T.b) ≤ eps (20 * T.b) := by
    simpa only [pow_one] using Precision.scale_eps_le (i := 1)
      (j := 22 * T.b) (k := 20 * T.b) (by omega)
  simpa only [PrefixBlocks.Task.Close, eps, one_div, inv_pow] using ht.trans hq

end Request

end DLog.UniformTail
