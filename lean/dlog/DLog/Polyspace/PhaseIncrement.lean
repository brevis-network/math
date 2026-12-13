import DLog.Polyspace.MovingPoisson
import DLog.Polyspace.IntegralError
import DLog.Polyspace.CellIntegral

/-!
# The quadratic exponent for a retained lattice point

A change of Gaussian centers changes both the translation and the frequency.
Their coordinates are disjoint before the orthogonal transformation. This
orthogonality cancels the large reference frequency in the change of phase.

The names `shiftChange` and `frequencyChange` in `MovingPoisson` include the
minus signs in the paper's displacements. In the rotated frame, the first
block spans the prefix and the last block its orthogonal complement.

The angular identity `angle_move` holds in the real numbers. The theorem
`exponent_budget` bounds the complex quadratic by the explicit sum of
three contributions. Theorems `cell_integrals` and `cell_bounds` give
the exact integrals and the corresponding Taylor input bounds on each
closed parameter cube. Theorem `exponent_cast` computes the values at
rational parameters without using the real rotation matrix.
-/

noncomputable section

namespace DLog.PhaseIncrement

open Finset Real MeasureTheory Matrix
open DLog.MovingPoisson
open DLog.Precision (Frame bits)
open DLog.Triangular (V Z dual first last front projectedShift cross)
open DLog.RationalGeometry (castVec castMatrix)
open DLog.SplitGeometry (squared)
open DLog.ContinuousWindow (Choice Parameter retained cellEnergy)

variable {b m n d : ℕ}

/-! ## Exact cancellation before exponentiation -/

section Angle

variable {A : Matrix (Fin m) (Fin n) ℝ} {W : V (m + n)} (H : Frame.{0} A W)

/-- The real phase angle in turns, before reduction modulo one. -/
def angle (c : V n) (a : V (m + n)) (q : H.Point) : ℝ :=
  last H.k H.l (rotate H (WindowTheta.frequency m n W a)) ⬝ᵥ primal H c a q +
    dual (front H.k H.l (H.U * H.basis)) (H.coeffEquiv q).2 ⬝ᵥ
      projectedShift (cross H.k H.l (H.U * H.basis))
        (first H.k H.l (rotate H (WindowTheta.shift c W a))) (H.coeffEquiv q).1

theorem phase_eq (c : V n) (a : V (m + n)) (q : H.Point) :
    H.phase c a q = Poisson.e (angle H c a q) := rfl

end Angle

section Motion

variable {A : Matrix (Fin m) (Fin n) ℝ} {L : Fin (m + n) → ℕ}
  {g : Family b L} (H : Frame.{0} A (castVec (widths g)))

/-- Only the two short reference residuals and the displacements occur. -/
def increment (c : V n) (z : Z (m + n)) (q : H.Point) (p : Params (m + n)) : ℝ :=
  last H.k H.l (frequencyChange H p) ⬝ᵥ primal H c (centers z g 0) q +
    dualResidual H (centers z g 0) q ⬝ᵥ first H.k H.l (shiftChange H p) +
    last H.k H.l (frequencyChange H p) ⬝ᵥ last H.k H.l (shiftChange H p)

/-- Orthogonality of the reference frequency and the change of translation
survives the permutation and the rotation of the reduced basis. -/
theorem orthogonal (z : Z (m + n)) (p : Params (m + n)) :
    let ν := rotate H (WindowTheta.frequency m n (castVec (widths g)) (centers z g 0))
    first H.k H.l ν ⬝ᵥ first H.k H.l (shiftChange H p) +
      last H.k H.l ν ⬝ᵥ last H.k H.l (shiftChange H p) = 0 :=
  (split_dot H _ _).trans (reference_orthogonal z g p)

/-- The cancellation is an identity in the real numbers. No estimate of
the possibly large reference frequency or raw dual vector is needed. -/
theorem angle_move (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (q : H.Point) (p : Params (m + n)) :
    angle H c (centers z g p) q =
      angle H c (centers z g 0) q + increment H c z q p := by
  have h := orthogonal H z p
  dsimp only [shiftChange] at h
  rw [angle, primal_move H c z hl, shift_add c z hl, frequency_add z hl,
    rotate_add, rotate_add, last_add, first_add, angle]
  simp only [increment, dualResidual, projectedShift, shiftChange, frequencyChange,
    add_dotProduct, dotProduct_add, sub_dotProduct]
  linarith only [h]

theorem phase_move (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (q : H.Point) (p : Params (m + n)) :
    H.phase c (centers z g p) q =
      H.phase c (centers z g 0) q * Poisson.e (increment H c z q p) := by
  rw [phase_eq, phase_eq, angle_move H c z hl, Poisson.e_add]

/-- The squared Gaussian argument as a sum of squares of affine forms. -/
def displacedEnergy (c : V n) (z : Z (m + n)) (q : H.Point) (p : Params (m + n)) : ℝ :=
  squared (primal H c (centers z g 0) q + last H.k H.l (shiftChange H p)) +
    squared (dualResidual H (centers z g 0) q - first H.k H.l (frequencyChange H p))

theorem displacedEnergy_eq (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (q : H.Point) (p : Params (m + n)) :
    displacedEnergy H c z q p = energy H c (centers z g p) q := by
  rw [energy_eq, primal_move H c z hl, dual_move H z hl]
  rfl

end Motion

/-! ## Factoring the amplitude of a window -/

def penalty {L : ℕ} (a : Choice b L) (p : Parameter) : ℝ :=
  if a.isSome then (p.1 + p.2) ^ 2 / 3 else 0

def damping {L : Fin d → ℕ} (g : Family b L) (p : Params d) : ℝ :=
  ∑ i, penalty (g i) (p i)

theorem damping_nonneg {L : Fin d → ℕ} (g : Family b L) (p : Params d) :
    0 ≤ damping g p := by
  refine sum_nonneg fun i _ => ?_
  unfold penalty
  split <;> positivity

theorem density_exponent {L : ℕ} (a : Choice b L) (p : Parameter) :
    ContinuousWindow.density a p = ContinuousWindow.density a 0 * exp (-π * penalty a p) := by
  cases a with
  | none => simp [ContinuousWindow.density, penalty]
  | some _ =>
    simp only [ContinuousWindow.density, ContinuousWindow.spread,
      Prod.fst_zero, Prod.snd_zero, add_zero, penalty, Option.isSome_some, if_true]
    rw [show -(π / 3) * (p.1 + p.2) ^ 2 = -π * ((p.1 + p.2) ^ 2 / 3) by ring]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, exp_zero]
    ring

theorem amplitude_exponent {L : Fin d → ℕ} (g : Family b L) (p : Params d) :
    amplitude g p = amplitude g 0 * (exp (-π * damping g p) : ℂ) := by
  have h (i) : ContinuousWindow.density (g i) (p i) =
      ContinuousWindow.density (g i) ((0 : Params d) i) * exp (-π * penalty (g i) (p i)) :=
    density_exponent _ _
  unfold amplitude
  simp_rw [h]
  rw [prod_mul_distrib, ← exp_sum, ← mul_sum, Complex.ofReal_mul, ← mul_assoc, damping]

/-- Bound the Gaussian penalty using the far endpoints of a retained cell.
Each coarse coordinate contributes zero to this part. -/
theorem damping_bound {L : Fin d → ℕ} {δ : ℝ} (hδ : 0 < δ) (g : Family b L)
    {p : Params d} (hp : p ∈ retained δ g) :
    damping g p ≤ 2 * 1024 / 3 * (bits b d : ℝ) := by
  have h (a : ℕ) (u : Choice b a) (v : Parameter) :
      3 * penalty u v ≤ 2 * cellEnergy δ u v := by
    cases u with
    | none => norm_num [penalty, cellEnergy]
    | some _ =>
      have h₁ := pow_le_pow_left₀ (abs_nonneg _) (ContinuousWindow.ceilingPoint_lower hδ v.1) 2
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) (ContinuousWindow.ceilingPoint_lower hδ v.2) 2
      rw [sq_abs] at h₁ h₂
      simp only [penalty, Option.isSome_some, if_true, cellEnergy]
      nlinarith only [h₁, h₂, sq_nonneg (v.1 - v.2)]
  have hsum := sum_le_sum (s := univ) (fun i _ => h _ (g i) (p i))
  rw [← mul_sum, ← mul_sum] at hsum
  change (∑ i, cellEnergy δ (g i) (p i)) ≤ 1024 * (bits b d : ℝ) at hp
  unfold damping
  linarith only [hsum, hp]

/-! ## The explicit quadratic exponential -/

section Kernel

variable {A : Matrix (Fin m) (Fin n) ℝ} {L : Fin (m + n) → ℕ}
  {g : Family b L} (H : Frame.{0} A (castVec (widths g)))

/-- The scalar in the exponent after factoring out the reference phase.
The argument of the exponential is π times this scalar. -/
def exponent (c : V n) (z : Z (m + n)) (q : H.Point) (p : Params (m + n)) : ℂ :=
  ((-displacedEnergy H c z q p - damping g p : ℝ) : ℂ) +
    2 * Complex.I * (increment H c z q p : ℂ)

/-- The reference phase is computed once per retained coefficient vector.
The volume of the parameter cell is included only when changing variables. -/
def coefficient (c : V n) (z : Z (m + n)) (q : H.Point) : ℂ :=
  amplitude g 0 * ((WindowTheta.det m n (castVec (widths g)) : ℂ) * (H.volume : ℂ)⁻¹)
    * H.phase c (centers z g 0) q

theorem exponential (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (q : H.Point) (p : Params (m + n)) :
    Complex.exp (π * exponent H c z q p) =
      (exp (-π * damping g p) : ℂ) * H.gaussian c (centers z g p) q *
        Poisson.e (increment H c z q p) := by
  rw [exponent, displacedEnergy_eq H c z hl]
  change _ = (exp _ : ℂ) * (exp (-π * energy H c (centers z g p) q) : ℂ) * _
  rw [Poisson.e, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem term_eq (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (q : H.Point) (p : Params (m + n)) :
    amplitude g p * ((WindowTheta.det m n (castVec (widths g)) : ℂ) * (H.volume : ℂ)⁻¹ *
      term H c (centers z g p) q) =
      coefficient H c z q * Complex.exp (π * exponent H c z q p) := by
  rw [coefficient, exponential H c z hl, amplitude_exponent, term, phase_move H c z hl]
  ring

/-- The finite kernel used by the lattice cutoff is exactly the sum of
these quadratic exponentials. -/
theorem finiteKernel_eq (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (p : Params (m + n)) :
    finiteKernel H c z p =
      ∑ q ∈ referenceBall H c z, coefficient H c z q * Complex.exp (π * exponent H c z q p) := by
  rw [finiteKernel, Finset.mul_sum, Finset.mul_sum]
  exact sum_congr rfl fun q _ => term_eq H c z hl q p

end Kernel

/-! ## Uniform bound on every retained point -/

/-- The two elementary inequalities avoid square roots in the estimates. -/
private theorem dot_two (x y : V d) :
    2 * |x ⬝ᵥ y| ≤ squared x + squared y := by
  have hu := sq_nonnegative (x - y)
  have hv := sq_nonnegative (x + y)
  simp only [squared, sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    dotProduct_comm y x] at *
  rcases le_total 0 (x ⬝ᵥ y) with h | h
  · rw [abs_of_nonneg h]
    linarith only [hu]
  · rw [abs_of_nonpos h]
    linarith only [hv]

private theorem dot_four (v x : V d) :
    4 * |v ⬝ᵥ x| ≤ squared x + 4 * squared v := by
  have h := dot_two (v + v) x
  simp only [squared, add_dotProduct, dotProduct_add] at *
  rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith only [h]

section Bounds

variable {A : Matrix (Fin m) (Fin n) ℝ} {L : Fin (m + n) → ℕ}
  {g : Family b L} (H : Frame.{0} A (castVec (widths g)))

/-- The two linear terms cost at most `2048 λ` together. The remaining
product of displacement coordinates costs at most `512 λ`. -/
theorem increment_bound (c : V n) (z : Z (m + n))
    {q : H.Point} (hq : q ∈ referenceBall H c z)
    {p : Params (m + n)} (hp : (∑ i, (p i).1 ^ 2) ≤ 1024 * (bits b (m + n) : ℝ)) :
    |increment H c z q p| ≤ 2560 * (bits b (m + n) : ℝ) := by
  let x := primal H c (centers z g 0) q
  let y := dualResidual H (centers z g 0) q
  let u := first H.k H.l (shiftChange H p)
  let v := last H.k H.l (frequencyChange H p)
  let a := last H.k H.l (shiftChange H p)
  let w := first H.k H.l (frequencyChange H p)
  let Λ := (bits b (m + n) : ℝ)
  have hr : squared x + squared y ≤ 4096 * Λ := by
    rw [mem_referenceBall, energy_eq] at hq
    exact hq
  have hd : squared u + squared a + (squared w + squared v) ≤ 1024 * Λ :=
    (displacement_split H p).le.trans hp
  have hl : |v ⬝ᵥ x + y ⬝ᵥ u| ≤ 2048 * Λ := by
    refine (abs_add_le _ _).trans ?_
    rw [dotProduct_comm y u]
    linarith only [hr, hd, dot_four v x, dot_four u y, sq_nonnegative a, sq_nonnegative w]
  have hc : |v ⬝ᵥ a| ≤ 512 * Λ := by
    linarith only [hd, dot_two v a, sq_nonnegative u, sq_nonnegative w]
  change |v ⬝ᵥ x + y ⬝ᵥ u + v ⬝ᵥ a| ≤ 2560 * Λ
  exact (abs_add_le _ _).trans ((add_le_add hl hc).trans_eq (by ring))

theorem exponent_re (c : V n) (z : Z (m + n)) (q : H.Point) (p : Params (m + n)) :
    (exponent H c z q p).re = -displacedEnergy H c z q p - damping g p := by
  simp [exponent]

theorem exponent_im (c : V n) (z : Z (m + n)) (q : H.Point) (p : Params (m + n)) :
    (exponent H c z q p).im = 2 * increment H c z q p := by
  simp [exponent]

theorem re_nonpos (c : V n) (z : Z (m + n)) (q : H.Point) (p : Params (m + n)) :
    (exponent H c z q p).re ≤ 0 := by
  rw [exponent_re, displacedEnergy]
  exact sub_nonpos.mpr ((neg_nonpos.mpr (add_nonneg (sq_nonnegative _) (sq_nonnegative _))).trans
    (damping_nonneg _ _))

/-- Separate the bounds for the Gaussian energy, the fine-axis penalty
and twice the phase increment. -/
theorem exponent_budget (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    {q : H.Point} (hq : q ∈ referenceBall H c z)
    {δ : ℝ} (hδ : 0 < δ) {p : Params (m + n)} (hk : p ∈ retained δ g)
    (hp : (∑ i, (p i).1 ^ 2) ≤ 1024 * (bits b (m + n) : ℝ)) :
    ‖exponent H c z q p‖ ≤ (96 ^ 2 + 2 * 1024 / 3 + 2 * (64 * 32 + 512)) * (bits b (m + n) : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_nonpos (re_nonpos H c z q p), exponent_re, displacedEnergy_eq H c z hl,
    exponent_im, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [inside_referenceBall H c z hl hp hq, damping_bound hδ g hk,
    increment_bound H c z hq hp]

theorem exponent_bound (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    {q : H.Point} (hq : q ∈ referenceBall H c z)
    {δ : ℝ} (hδ : 0 < δ) {p : Params (m + n)} (hk : p ∈ retained δ g)
    (hp : (∑ i, (p i).1 ^ 2) ≤ 1024 * (bits b (m + n) : ℝ)) :
    ‖exponent H c z q p‖ ≤ 16384 * (bits b (m + n) : ℝ) := by
  exact (exponent_budget H c z hl hq hδ hk hp).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end Bounds

/-! ## Exact rational values of the exponent

The rotations in the proof are real. Computation uses the rational
projector and dual basis. The angles agree before exponentiation so
their difference is unambiguous even when they wind around many times.
-/

open DLog.RationalGeometry (QV QCols)
open DLog.RationalFrameSum (ofFrame)
open DLog.IntegralError (GaussianRat realize)

section Rational

variable {L : Fin (m + n) → ℕ} (A : QCols m n) (g : Family b L)
  (H : Frame.{0} (castMatrix A) (castVec (widths g)))
  (c : QV n) (z : Z (m + n)) (q : H.Point)

def angleQ (s : QV (m + n)) : ℚ :=
  RationalGeometry.angle H.k H.l (basisQ A g (ofFrame H))
    (shiftQ c z g (ofFrame H) s) (frequencyQ z g (ofFrame H) s) (H.coeffEquiv q)

def energyQ (s : QV (m + n)) : ℚ :=
  RationalGeometry.energy H.k H.l (basisQ A g (ofFrame H))
    (shiftQ c z g (ofFrame H) s) (frequencyQ z g (ofFrame H) s) (H.coeffEquiv q)

def dampingQ (s t : QV (m + n)) : ℚ :=
  ∑ i, if (g i).isSome then (s i + t i) ^ 2 / 3 else 0

/-- The finite basis change and integer point coefficients suffice when
both parameters on each axis are rational. -/
def exponentQ (s t : QV (m + n)) : GaussianRat :=
  ⟨-energyQ A g H c z q s - dampingQ g s t,
    2 * (angleQ A g H c z q s - angleQ A g H c z q 0)⟩

theorem angle_cast {p : Params (m + n)} {s : QV (m + n)}
    (hs : ∀ i, (p i).1 = (s i : ℝ)) :
    (angleQ A g H c z q s : ℝ) = angle H (castVec c) (centers z g p) q :=
  (MovingPoisson.angle_cast A g H c z hs q).symm

theorem angle_cast_zero :
    (angleQ A g H c z q 0 : ℝ) = angle H (castVec c) (centers z g 0) q :=
  PhaseIncrement.angle_cast A g H c z q (by simp)

theorem energy_cast {p : Params (m + n)} {s : QV (m + n)}
    (hs : ∀ i, (p i).1 = (s i : ℝ)) :
    (energyQ A g H c z q s : ℝ) = energy H (castVec c) (centers z g p) q :=
  (MovingPoisson.energy_cast A g H c z hs q).symm

theorem damping_cast {p : Params (m + n)} {s t : QV (m + n)}
    (hs : ∀ i, (p i).1 = (s i : ℝ)) (ht : ∀ i, (p i).2 = (t i : ℝ)) :
    (dampingQ g s t : ℝ) = damping g p := by
  simp only [dampingQ, damping, penalty, hs, ht, Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ),
    Rat.cast_div, Rat.cast_pow, Rat.cast_add, Rat.cast_ofNat, Rat.cast_zero]

theorem exponent_cast (hl : ∀ i, 0 < L i) {p : Params (m + n)} {s t : QV (m + n)}
    (hs : ∀ i, (p i).1 = (s i : ℝ)) (ht : ∀ i, (p i).2 = (t i : ℝ)) :
    realize (exponentQ A g H c z q s t) = exponent H (castVec c) z q p := by
  apply Complex.ext
  · change ((-energyQ A g H c z q s - dampingQ g s t : ℚ) : ℝ) = _
    rw [Rat.cast_sub, Rat.cast_neg, PhaseIncrement.energy_cast A g H c z q hs,
      damping_cast g hs ht, exponent_re, displacedEnergy_eq H _ z hl]
  · change ((2 * (angleQ A g H c z q s - angleQ A g H c z q 0) : ℚ) : ℝ) = _
    rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat, PhaseIncrement.angle_cast A g H c z q hs,
      angle_cast_zero, exponent_im, angle_move H _ z hl, add_sub_cancel_left]

end Rational

/-! ## Application to all retained cells -/

theorem displacement_bound {L : Fin d → ℕ} {δ : ℝ} (hδ : 0 < δ) (g : Family b L)
    {p : Params d} (hk : p ∈ retained δ g) (hc : ∀ i, g i = none → |(p i).1| ≤ 1) :
    (∑ i, (p i).1 ^ 2) ≤ 1024 * (bits b d : ℝ) := by
  have h (l : ℕ) (a : Choice b l) (v : Parameter) (ha : a = none → |v.1| ≤ 1) :
      v.1 ^ 2 ≤ cellEnergy δ a v := by
    cases a with
    | none =>
      simpa only [cellEnergy, sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (ha rfl) 2
    | some _ =>
      have ht := pow_le_pow_left₀ (abs_nonneg _) (ContinuousWindow.ceilingPoint_lower hδ v.1) 2
      rw [sq_abs] at ht
      exact ht.trans (le_add_of_nonneg_right (sq_nonneg _))
  exact (sum_le_sum fun i _ => h _ (g i) (p i) (hc i)).trans hk

section Cells

open DLog.CellIntegral (cells param)

variable {A : Matrix (Fin m) (Fin n) ℝ} {L : Fin (m + n) → ℕ}
  {g : Family b L} (H : Frame.{0} A (castVec (widths g)))

/-- This is the uniform input bound used by the Taylor error theorem.
It applies to the entire closed cube, including its lower-dimensional faces. -/
theorem cell_bounds (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (hd : 0 < m + n) {q : H.Point} (hq : q ∈ referenceBall H c z)
    {j : CellIntegral.Index (m + n)} (hj : j ∈ cells g) :
    IntegralError.Bounds (bits b (m + n)) (16384 * (bits b (m + n) : ℝ))
      (fun x => exponent H c z q (param g j x)) := by
  have hδ := lt_of_lt_of_le zero_lt_one (ContinuousWindow.gridWidth_spec b hd).1
  have h (x : CellIntegral.Cube (m + n)) (hx : x ∈ Set.Icc 0 1) :
      ‖exponent H c z q (param g j x)‖ ≤ 16384 * (bits b (m + n) : ℝ) := by
    have hk := CellIntegral.param_mem hd hj hx
    exact exponent_bound H c z hl hq hδ hk
      (displacement_bound hδ g hk (CellIntegral.param_coarse j hx))
  exact ⟨fun _ _ => re_nonpos H c z q _, h, h⟩

open DLog.ContinuousWindow (productLaw)

/-- Pull the constant phase and the scale factors out of a weighted lattice term. -/
theorem weightedTerm_eq (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (q : H.Point) (p : Params (m + n)) :
    ((WindowTheta.det m n (castVec (widths g)) : ℂ) * (H.volume : ℂ)⁻¹) *
      weightedTerm H c z q p =
      coefficient H c z q * Complex.exp (π * exponent H c z q p) := by
  rw [← term_eq H c z hl, weightedTerm]
  ring

theorem coefficient_ne_zero (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (q : H.Point) : coefficient H c z q ≠ 0 := by
  have hw : 0 < WindowTheta.det m n (castVec (widths g)) :=
    WindowTheta.det_pos (widths_pos hl g)
  have hv : 0 < H.volume := H.triangular.front_pos.det_pos
  have hp : 0 < ∏ i, ContinuousWindow.density (g i) ((0 : Params (m + n)) i) :=
    Finset.prod_pos fun _ _ => ContinuousWindow.density_pos _ _
  have ha : amplitude g 0 ≠ 0 := by
    rw [amplitude, ← norm_pos_iff, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp]
    simpa only [orientation_norm, Finset.prod_const_one, one_mul] using hp
  unfold coefficient
  refine mul_ne_zero (mul_ne_zero ha ?_) ?_
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne')
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne'))
  · rw [← norm_pos_iff, H.phase_norm]
    exact zero_lt_one

/-- Even without the cell cutoff, the factored exponential is integrable
against the product measure. This measure has infinite mass on fine axes. -/
theorem exponential_integrable (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (q : H.Point) :
    Integrable (fun p => Complex.exp (π * exponent H c z q p)) (productLaw g) := by
  rw [← integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (coefficient_ne_zero H c z hl q))]
  simp_rw [← weightedTerm_eq H c z hl]
  exact (weightedTerm_integrable H c z q).const_mul _

/-- Pull the constant phase and the scale factors out of the integral.
The equality holds on any measurable cell and on their union. -/
theorem kernel_integral (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (S : Set (Params (m + n))) :
    (∫ p in S, finiteKernel H c z p ∂productLaw g) =
      ∑ q ∈ referenceBall H c z, coefficient H c z q *
        ∫ p in S, Complex.exp (π * exponent H c z q p) ∂productLaw g := by
  rw [MovingPoisson.finiteKernel_integral, Finset.mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => weightedTerm_eq H c z hl q p)

open DLog.ContinuousWindow (gridWidth)
open DLog.CellIntegral (jacobian)

/-- The exact integral of the finite kernel, including all cell Jacobians,
in the order used by a traversal over the common reference ball. -/
theorem cell_integrals (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (hd : 0 < m + n) :
    (∫ p in retained (gridWidth b (m + n)) g, finiteKernel H c z p ∂productLaw g) =
      ∑ q ∈ referenceBall H c z, ∑ j ∈ cells g,
        ((jacobian g : ℂ) * coefficient H c z q) *
          IntegralError.integral (fun x => exponent H c z q (param g j x)) := by
  rw [kernel_integral H c z hl]
  refine sum_congr rfl fun q _ => ?_
  rw [CellIntegral.integral_eq hd g _ (exponential_integrable H c z hl q), Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, mul_assoc (jacobian g : ℂ), IntegralError.integral]

end Cells

end DLog.PhaseIncrement
