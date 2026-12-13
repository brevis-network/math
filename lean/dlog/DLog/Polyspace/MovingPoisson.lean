import DLog.Polyspace.ContinuousWindow
import DLog.Direct
import DLog.PairGramInput

/-!
# Partial Poisson summation with moving Gaussian centers

The continuous window expansion supplies one family of integrals per
choice of endpoints, scales and signs. Within a family, all integration
points share the two width matrices and the same integer basis change.
Only the shift, modulation and scalar amplitude vary.

We use the conventions of `DLog.WindowTheta` for the order of the two
digit vectors and `DLog.Precision.Frame` for the split into a projected
suffix and the dual of a prefix. The frame records a reduction trace.
For rational bilinear data we exhibit frames whose finite information
is exactly the change computed by `DLog.Direct.changes`.

* `rationalBox_error` specializes the full integral identity to a pair of
  digit boxes used by the prime-field solver.
* `energy_motion` and `finiteKernel_error` justify use of the same ball
  throughout a bounded family of displacements.
* `energy_cast` and `angle_cast` identify the rational data before the
  exponential is evaluated.
* `referenceVisits_eq` and `integral_directFold` relate the exact integer
  traversal to the analytic value and visit count. Numerical integration
  and machine-level resource bounds are separate questions.
-/

noncomputable section

namespace DLog.MovingPoisson

open Finset Matrix MeasureTheory
open DLog.ContinuousWindow (Choice Parameter axis orientation density movingCenter
  displacement productLaw integrand)
open DLog.Triangular (V Z)
open DLog.RationalGeometry (QMat QCols QV castMatrix castVec)
open DLog.Precision (Frame eps)

abbrev Params (d : ℕ) := Fin d → Parameter
abbrev Family {d : ℕ} (b : ℕ) (L : Fin d → ℕ) := ContinuousWindow.Group b L

variable {d b m n : ℕ}

/-! ## The widths and scalar factor of an integral -/

section FamilyData

variable {L : Fin d → ℕ}

def widths (g : Family b L) : QV d :=
  fun i => PairGramInput.axisWidth (axis (g i))

theorem width_cast (g : Family b L) (i : Fin d) :
    castVec (widths g) i = PairInterval.width (axis (g i)) :=
  PairGramInput.axisWidth_eq _

theorem widths_pos (hl : ∀ i, 0 < L i) (g : Family b L) (i : Fin d) :
    0 < castVec (widths g) i := by
  rw [width_cast]
  exact PairInterval.width_pos (hl i) _

theorem widths_pos_rat (hl : ∀ i, 0 < L i) (g : Family b L) (i : Fin d) :
    0 < widths g i :=
  Rat.cast_pos (K := ℝ) |>.mp (widths_pos hl g i)

def centers (z : Z d) (g : Family b L) (p : Params d) : V d :=
  fun i => movingCenter (z i) (g i) (p i)

def amplitude (g : Family b L) (p : Params d) : ℂ :=
  (∏ i, orientation (g i)) * ((∏ i, density (g i) (p i) : ℝ) : ℂ)

/-- The factors independent of the lattice index can be moved outside
the entire Gaussian sum. This identity includes the signs of both ends. -/
theorem separate (z : Z d) (g : Family b L) (χ : Z d → ℂ) (p : Params d) (x : Z d) :
    integrand z g χ x p =
      amplitude g p * (χ x * (Box.gaussian (castVec (widths g)) (centers z g p) x : ℂ)) := by
  simp only [integrand, ContinuousWindow.productSample, ContinuousWindow.sample,
    prod_mul_distrib, Complex.ofReal_mul, Box.gaussian, width_cast, centers, amplitude]
  ring

end FamilyData

/-! ## Two transformations with a fixed frame -/

section Transform

variable {L : Fin (m + n) → ℕ}

/-- First Poisson summation, in the second block of integer digits.
The determinant of its width matrix is constant in the parameter. -/
theorem first_poisson (A : Matrix (Fin m) (Fin n) ℝ) (c : V n) (z : Z (m + n))
    (hl : ∀ i, 0 < L i) (g : Family b L) (p : Params (m + n)) :
    (∑' x, integrand z g (WindowTheta.phase A c) x p) =
      amplitude g p * ((WindowTheta.det m n (castVec (widths g)) : ℂ) *
        WindowTheta.value A c (castVec (widths g)) (centers z g p)) := by
  simp_rw [separate]
  rw [tsum_mul_left, ← (WindowTheta.block_theta A c _ _ (widths_pos hl g)).2.2]
  simp only [Box.blockTerm_eq]
  exact congrArg (amplitude g p * ·) ((Fin.appendEquiv m n).tsum_eq
    (fun x => WindowTheta.phase A c x *
      (Box.gaussian (castVec (widths g)) (centers z g p) x : ℂ))).symm

variable {A : Matrix (Fin m) (Fin n) ℝ}

/-- One absolutely convergent lattice series, written in the same
coefficient order for all values of `p`. -/
def transformed (c : V n) (z : Z (m + n)) (g : Family b L)
    (H : Frame.{0} A (castVec (widths g))) (p : Params (m + n)) : ℂ :=
  amplitude g p * ((WindowTheta.det m n (castVec (widths g)) : ℂ) * (H.volume : ℂ)⁻¹ *
    ∑' q : H.Point, H.gaussian c (centers z g p) q * H.phase c (centers z g p) q)

/-- Partial Poisson summation in the prefix specified by the reduction.
The points of the new series use an index type independent of `p`. -/
theorem second_poisson (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (g : Family b L) (H : Frame.{0} A (castVec (widths g))) (p : Params (m + n)) :
    (∑' x, integrand z g (WindowTheta.phase A c) x p) = transformed c z g H p := by
  rw [first_poisson A c z hl, H.value_eq (widths_pos hl g) c _ id]
  rfl

/-- Absolute convergence of the transformed series for every real center. -/
theorem series_summable {W : V (m + n)} (H : Frame.{0} A W) (c : V n) (a : V (m + n)) :
    Summable (fun q : H.Point => ‖H.gaussian c a q * H.phase c a q‖) := by
  simp only [norm_mul, H.phase_norm, mul_one, Frame.gaussian, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hs := (Enumeration.gaussian_mass_le Box.gaussianMass zero_lt_one
    (H.center c a) H.run.order.2 []).1
  simp only [Enumeration.weight, one_pow, div_one] at hs
  exact hs

/-- A complete box estimate after both transformations. The reduction
can be chosen arbitrarily for each family, once for all its parameters. -/
theorem prefix_error (b : ℕ) (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (hd : m + n ≤ 2 * b) (hv : ∏ i, L i ≤ 2 ^ (2 * b))
    (H : ∀ g : Family b L, Frame.{0} A (castVec (widths g))) :
    ‖(∑ x ∈ Fintype.piFinset (fun i => Boundary.interval (z i) (L i)),
        WindowTheta.phase A c x) -
      ∑ g : Family b L, ∫ p, transformed c z g (H g) p ∂productLaw g‖ ≤ eps (26 * b) := by
  have h := ContinuousWindow.continuous_prefix b z hl hd hv
    (WindowTheta.phase A c) (fun x => (WindowTheta.phase_norm A c x).le)
  simp_rw [fun g => second_poisson c z hl g (H g)] at h
  exact h

end Transform

/-! ## Rational phases and a concrete basis change -/

section DigitBoxes

variable {L : Fin (d + d) → ℕ}

/-- The analytic frame realizes the finite change computed from rational
data. Neither the integration point nor the box corner enters this choice. -/
def directFrame (A : QMat d) (hl : ∀ i, 0 < L i) (g : Family b L) :
    Frame.{0} (castMatrix A) (castVec (widths g)) :=
  (Direct.valid d A (widths g) (widths_pos_rat hl g)).choose

theorem directFrame_spec (A : QMat d) (hl : ∀ i, 0 < L i) (g : Family b L) :
    Direct.changes d A (widths g) = RationalFrameSum.ofFrame (directFrame A hl g) :=
  (Direct.valid d A (widths g) (widths_pos_rat hl g)).choose_spec

/-- The exact integral expression before truncating the parameter region
or lattice series. An empty axis gives an empty box. -/
def integralBox (b : ℕ) (z : Z (d + d)) (L : Fin (d + d) → ℕ) (A : QMat d) (c : QV d) : ℂ :=
  if hl : ∀ i, 0 < L i then
    ∑ g : Family b L, ∫ p, transformed (castVec c) z g (directFrame A hl g) p ∂productLaw g
  else 0

theorem integralBox_error (b : ℕ) (z : Z (d + d)) (hl : ∀ i, 0 < L i)
    (hd : d + d ≤ 2 * b) (hv : ∏ i, L i ≤ 2 ^ (2 * b)) (A : QMat d) (c : QV d) :
    ‖(∑ x ∈ Fintype.piFinset (fun i => Boundary.interval (z i) (L i)),
        WindowTheta.phase (castMatrix A) (castVec c) x) -
      integralBox b z L A c‖ ≤ eps (26 * b) := by
  rw [integralBox, dif_pos hl]
  exact prefix_error b _ _ hl hd hv (directFrame A hl)

open DLog.Auxiliary (bits reducedA reducedC generator)
open DLog.FiniteField (radix)
open DLog.DigitPhase (corner lengths)

/-- Specialization to the actual lifted digit bases and the additive
character at one Fourier frequency. The only error here comes from
smoothing the endpoints of the integer box. -/
theorem rationalBox_error {p U : ℕ} (g h : (ZMod p)ˣ) (hd : 0 < d)
    (hd' : d ≤ Nat.clog 2 p) (hU : U < p) (r : ℕ) (k : Fin d × Fin d)
    (hk : k ∈ Recover.indices p d U) (t : ℕ) :
    ‖Pipeline.rationalBox g h U r k t -
      integralBox (bits p r) (corner (radix p d) U (p - 1) k) (lengths (radix p d) U (p - 1) k)
        (reducedA g d (radix p d) (generator r) t) (reducedC h d (radix p d) (generator r) t)‖ ≤
      eps (26 * bits p r) := by
  rw [DigitPhase.rationalBox_eq]
  rw [Recover.indices_eq] at hk
  have hB : 0 < radix p d := by unfold radix; positivity
  have hl := DigitPhase.length_bounds hB hk
  exact integralBox_error (bits p r) _ (fun i => (hl i).1) (by unfold bits; omega)
    (LatticeRecovery.volume_bound hd hU r k hk) _ _

end DigitBoxes

/-! ## Integrability of the transformed expressions -/

section Integrability

theorem amplitude_integrable {L : Fin d → ℕ} (g : Family b L) :
    Integrable (amplitude g) (productLaw g) := by
  have hi : Integrable (fun p : Params d => ∏ i, density (g i) (p i)) (productLaw g) :=
    Integrable.fintype_prod (f := fun i => density (g i))
      (μ := fun i => ContinuousWindow.law (g i)) (fun i => ContinuousWindow.density_integrable _)
  exact hi.ofReal.const_mul _

variable {L : Fin (m + n) → ℕ} {A : Matrix (Fin m) (Fin n) ℝ}

/-- The Bochner integral after the two transformations is absolutely
convergent. No continuity hypothesis on the reduction procedure is needed. -/
theorem transformed_integrable (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (g : Family b L) (H : Frame.{0} A (castVec (widths g))) :
    Integrable (transformed c z g H) (productLaw g) := by
  have he : transformed c z g H =
      fun p => ∑' x, integrand z g (WindowTheta.phase A c) x p :=
    funext fun p => (second_poisson c z hl g H p).symm
  rw [he]
  exact ContinuousWindow.lattice_integrable z hl _ (fun x => (WindowTheta.phase_norm A c x).le) g

end Integrability

/-! ## Rational data at rational centers -/

section Rational

open DLog.RationalFrameSum (Change ofFrame)

private def directionQ {s : ℕ} : Choice b s → ℚ
  | none => 1
  | some (_, neg) => if neg then -1 else 1

private theorem directionQ_cast {s : ℕ} (h : Choice b s) :
    (directionQ h : ℝ) = displacement h := by
  rcases h with _ | ⟨v, ε⟩
  · simp [directionQ, displacement]
  · cases ε <;> simp [directionQ, displacement, ContinuousWindow.direction]

/-- A rational displacement gives a rational center.
The second parameter only affects the density. -/
def centersQ {L : Fin d → ℕ} (z : Z d) (g : Family b L) (s : QV d) : QV d :=
  fun i => PairGramInput.axisCenter (z i) (axis (g i)) +
    directionQ (g i) * widths g i * s i

theorem centers_eq {L : Fin d → ℕ} (z : Z d) (g : Family b L)
    {p : Params d} {s : QV d} (hs : ∀ i, (p i).1 = (s i : ℝ)) :
    centers z g p = castVec (centersQ z g s) := by
  funext i
  simp only [centers, movingCenter, hs, castVec, centersQ, widths, Rat.cast_add, Rat.cast_mul,
    directionQ_cast, PairGramInput.axisWidth_eq, PairGramInput.axisCenter_eq]

variable {L : Fin (m + n) → ℕ}

/-- The rational matrix after the unimodular change. In particular, the
prefix Gram determinant can be computed before integrating. -/
def basisQ (A : QCols m n) (g : Family b L) (C : Change m n) : QMat (C.k + C.l) :=
  RationalProducts.orderedBasis A (widths g) C.order * C.M.map (Int.castRingHom ℚ)

def shiftQ (c : QV n) (z : Z (m + n)) (g : Family b L)
    (C : Change m n) (s : QV (m + n)) : QV (C.k + C.l) :=
  RationalProducts.shift c (widths g) (centersQ z g s) ∘ C.order

def frequencyQ (z : Z (m + n)) (g : Family b L)
    (C : Change m n) (s : QV (m + n)) : QV (C.k + C.l) :=
  RationalProducts.frequency m n (widths g) (centersQ z g s) ∘ C.order

variable (A : QCols m n) (g : Family b L) (H : Frame.{0} (castMatrix A) (castVec (widths g)))

theorem basis_eq : H.basis = castMatrix (basisQ A g (ofFrame H)) := by
  rw [Frame.basis, Precision.changedBasis, basisQ, RationalGeometry.cast_mul]
  have hb : castMatrix (RationalProducts.orderedBasis A (widths g) (ofFrame H).order) =
      (WindowTheta.basis (castMatrix A) (castVec (widths g))).submatrix H.order H.order :=
    RationalProducts.cast_orderedBasis A (widths g) _
  rw [hb]
  congr 1

theorem volume_eq :
    H.volume = Real.sqrt (RationalGeometry.gram H.k H.l (basisQ A g (ofFrame H)) : ℝ) :=
  RationalGeometry.volume_eq_of_cast H.k H.l H.orthogonal H.triangular (basis_eq A g H)

end Rational

/-! ## Displacements before and after the split

The two changes caused by moving the center have disjoint coordinate
supports before rotation. The inverse widths cancel. Their combined
squared norm therefore equals the sum of the squares of the first
integration parameters, even for very long integer intervals.
-/

open DLog.Triangular (first last front back cross point dual projectedShift)
open DLog.SplitGeometry (squared)

section Displacements

variable {L : Fin (m + n) → ℕ}

/-- Signed change in a normalized coordinate. -/
def move {s : ℕ} (g : Choice b s) (p : Parameter) : ℝ := -(displacement g * p.1)

theorem move_sq {s : ℕ} (g : Choice b s) (p : Parameter) :
    move g p * move g p = p.1 ^ 2 := by
  rcases g with _ | ⟨w, l⟩
  · simp [move, displacement, sq]
  · cases l <;> simp [move, displacement, ContinuousWindow.direction, sq]

/-- Change in the first transformed lattice translation. -/
def translation (m n : ℕ) {L : Fin (m + n) → ℕ} (g : Family b L)
    (p : Params (m + n)) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim (fun i => move (g (Fin.castAdd n i)) (p (Fin.castAdd n i))) 0

/-- Change in the first transformed lattice modulation. -/
def modulation (m n : ℕ) {L : Fin (m + n) → ℕ} (g : Family b L)
    (p : Params (m + n)) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim 0 (fun i => move (g (Fin.natAdd m i)) (p (Fin.natAdd m i)))

private theorem center_delta (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (g : Family b L) (p : Params (m + n)) (i : Fin (m + n)) :
    -((castVec (widths g) i)⁻¹ * centers z g p i) =
      -((castVec (widths g) i)⁻¹ * centers z g 0 i) + move (g i) (p i) := by
  rw [width_cast]
  have h := (PairInterval.width_pos (hl i) (axis (g i))).ne'
  simp only [centers, movingCenter, Pi.zero_apply, Prod.fst_zero, mul_zero, add_zero, move]
  field_simp
  ring

theorem shift_add (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (g : Family b L) (p : Params (m + n)) :
    WindowTheta.shift c (castVec (widths g)) (centers z g p) =
      WindowTheta.shift c (castVec (widths g)) (centers z g 0) + translation m n g p := by
  funext i
  cases i with
  | inl i =>
    simpa [WindowTheta.shift, Poisson.blockShift, mulVec_diagonal, translation] using
      center_delta z hl g p (Fin.castAdd n i)
  | inr i => simp [WindowTheta.shift, Poisson.blockShift, translation]

theorem frequency_add (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (g : Family b L) (p : Params (m + n)) :
    WindowTheta.frequency m n (castVec (widths g)) (centers z g p) =
      WindowTheta.frequency m n (castVec (widths g)) (centers z g 0) + modulation m n g p := by
  funext i
  cases i with
  | inl i => simp [WindowTheta.frequency, Poisson.blockFrequency, modulation]
  | inr i =>
    simpa [WindowTheta.frequency, Poisson.blockFrequency, mulVec_diagonal, modulation] using
      center_delta z hl g p (Fin.natAdd m i)

theorem displacement_sq (g : Family b L) (p : Params (m + n)) :
    translation m n g p ⬝ᵥ translation m n g p + modulation m n g p ⬝ᵥ modulation m n g p =
      ∑ i, (p i).1 ^ 2 := by
  rw [Fin.sum_univ_add]
  simp [dotProduct, Fintype.sum_sum_type, translation, modulation, move_sq]

theorem reference_orthogonal (z : Z (m + n)) (g : Family b L) (p : Params (m + n)) :
    WindowTheta.frequency m n (castVec (widths g)) (centers z g 0) ⬝ᵥ translation m n g p = 0 := by
  simp [dotProduct, Fintype.sum_sum_type, WindowTheta.frequency, Poisson.blockFrequency, translation]

end Displacements

/-! ## A common reference ball -/

section Orthogonal

variable {A : Matrix (Fin m) (Fin n) ℝ} {W : V (m + n)} (H : Frame.{0} A W)

/-- Permutation and rotation used by the reduction. -/
def rotate (x : Fin m ⊕ Fin n → ℝ) : V (H.k + H.l) :=
  H.U *ᵥ (x ∘ H.order)

theorem rotate_add (x y : Fin m ⊕ Fin n → ℝ) :
    rotate H (x + y) = rotate H x + rotate H y :=
  mulVec_add H.U (x ∘ H.order) (y ∘ H.order)

theorem split_dot (x y : Fin m ⊕ Fin n → ℝ) :
    first H.k H.l (rotate H x) ⬝ᵥ first H.k H.l (rotate H y) +
      last H.k H.l (rotate H x) ⬝ᵥ last H.k H.l (rotate H y) = x ⬝ᵥ y := by
  have h : rotate H x ⬝ᵥ rotate H y = x ⬝ᵥ y := by
    rw [rotate, rotate, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, H.orthogonal,
      one_mulVec]
    exact Equiv.sum_comp H.order (fun i => x i * y i)
  rw [← h]
  conv_rhs => rw [dotProduct, Fin.sum_univ_add]
  rfl

def primal (c : V n) (a : V (m + n)) (q : H.Point) : V H.l :=
  point (back H.k H.l (H.U * H.basis)) (H.coeffEquiv q).1 +
    last H.k H.l (rotate H (WindowTheta.shift c W a))

def dualResidual (a : V (m + n)) (q : H.Point) : V H.k :=
  dual (front H.k H.l (H.U * H.basis)) (H.coeffEquiv q).2 -
    first H.k H.l (rotate H (WindowTheta.frequency m n W a))

def energy (c : V n) (a : V (m + n)) (q : H.Point) : ℝ :=
  Enumeration.energy (H.center c a) (H.right ++ Enumeration.dual H.left).reverse [] q

theorem energy_eq (c : V n) (a : V (m + n)) (q : H.Point) :
    energy H c a q = squared (primal H c a q) + squared (dualResidual H a q) :=
  H.energy_eq c a q

theorem sq_nonnegative {r : ℕ} (x : V r) : 0 ≤ squared x :=
  sum_nonneg (s := univ) (fun i _ => mul_self_nonneg (x i))

private theorem sq_sum {r : ℕ} (x y : V r) :
    squared (x + y) ≤ 2 * squared x + 2 * squared y := by
  have h := sq_nonnegative (x - y)
  simp only [squared, dotProduct_sub, sub_dotProduct, add_dotProduct, dotProduct_add] at *
  linarith

private theorem sq_weighted {r : ℕ} (x y : V r) :
    2 * squared (x + y) ≤ 3 * squared x + 6 * squared y := by
  have h := sq_nonnegative (x - (y + y))
  simp only [squared, dotProduct_sub, sub_dotProduct, add_dotProduct, dotProduct_add] at *
  linarith

theorem sq_neg {r : ℕ} (x : V r) : squared (-x) = squared x := by
  rw [squared, neg_dotProduct, dotProduct_neg, neg_neg, squared]

theorem first_add {k l : ℕ} (x y : V (k + l)) :
    first k l (x + y) = first k l x + first k l y := rfl

theorem last_add {k l : ℕ} (x y : V (k + l)) :
    last k l (x + y) = last k l x + last k l y := rfl

end Orthogonal

section Motion

variable {A : Matrix (Fin m) (Fin n) ℝ} {L : Fin (m + n) → ℕ}
  {g : Family b L} (H : Frame.{0} A (castVec (widths g)))

def shiftChange (p : Params (m + n)) := rotate H (translation m n g p)

def frequencyChange (p : Params (m + n)) := rotate H (modulation m n g p)

theorem displacement_split (p : Params (m + n)) :
    squared (first H.k H.l (shiftChange H p)) + squared (last H.k H.l (shiftChange H p)) +
    (squared (first H.k H.l (frequencyChange H p)) +
      squared (last H.k H.l (frequencyChange H p))) = ∑ i, (p i).1 ^ 2 := by
  rw [shiftChange, frequencyChange, squared, squared, squared, squared,
    split_dot, split_dot, displacement_sq]

theorem primal_move (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (p : Params (m + n)) (q : H.Point) :
    primal H c (centers z g p) q =
      primal H c (centers z g 0) q + last H.k H.l (shiftChange H p) := by
  rw [primal, shift_add c z hl, rotate_add, last_add, ← add_assoc]
  rfl

theorem dual_move (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (p : Params (m + n)) (q : H.Point) :
    dualResidual H (centers z g p) q =
      dualResidual H (centers z g 0) q - first H.k H.l (frequencyChange H p) := by
  rw [dualResidual, frequency_add z hl, rotate_add, first_add, ← sub_sub]
  rfl

private theorem sq_previous {r : ℕ} (x y : V r) :
    squared x ≤ 2 * squared (x + y) + 2 * squared y := by
  simpa only [add_neg_cancel_right, sq_neg] using sq_sum (x + y) (-y)

private theorem used_sq (p : Params (m + n)) :
    squared (last H.k H.l (shiftChange H p)) +
      squared (-first H.k H.l (frequencyChange H p)) ≤ ∑ i, (p i).1 ^ 2 := by
  rw [sq_neg, ← displacement_split H p]
  linarith only [sq_nonnegative (first H.k H.l (shiftChange H p)),
    sq_nonnegative (last H.k H.l (frequencyChange H p))]

/-- Control of both the reference norm and the displaced norm by a
single energy budget. Only the two projected changes enter the energy. -/
theorem energy_motion (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (p : Params (m + n)) (q : H.Point) :
    energy H c (centers z g 0) q ≤
      2 * energy H c (centers z g p) q + 2 * ∑ i, (p i).1 ^ 2 ∧
    2 * energy H c (centers z g p) q ≤
      3 * energy H c (centers z g 0) q + 6 * ∑ i, (p i).1 ^ 2 := by
  let x := primal H c (centers z g 0) q
  let y := dualResidual H (centers z g 0) q
  let u := last H.k H.l (shiftChange H p)
  let v := -first H.k H.l (frequencyChange H p)
  have hu : squared u + squared v ≤ ∑ i, (p i).1 ^ 2 := used_sq H p
  have h0 : energy H c (centers z g 0) q = squared x + squared y := energy_eq H _ _ _
  have h1 : energy H c (centers z g p) q = squared (x + u) + squared (y + v) := by
    rw [energy_eq, primal_move H c z hl, dual_move H z hl, sub_eq_add_neg]
  rw [h0, h1]
  exact ⟨by linarith only [sq_previous x u, sq_previous y v, hu],
    by linarith only [sq_weighted x u, sq_weighted y v, hu]⟩

def refRadius (b d : ℕ) := Real.sqrt (4096 * (Precision.bits b d : ℝ))
def tailRadius (b d : ℕ) := Real.sqrt (1024 * (Precision.bits b d : ℝ))

/-- This finite set depends on the corner and frequency but is shared
by all cells and parameters of the current family. -/
def referenceBall (c : V n) (z : Z (m + n)) : Finset H.Point :=
  (H.data c (centers z g 0) id).points (refRadius b (m + n))

theorem mem_referenceBall (c : V n) (z : Z (m + n)) (q : H.Point) :
    q ∈ referenceBall H c z ↔
      energy H c (centers z g 0) q ≤ 4096 * (Precision.bits b (m + n) : ℝ) := by
  have h := Precision.mem_ball (H.center c (centers z g 0)) H.run.order.2
    (refRadius b (m + n)) q
  rw [show refRadius b (m + n) ^ 2 = 4096 * (Precision.bits b (m + n) : ℝ)
    from Real.sq_sqrt (by positivity)] at h
  exact h

theorem outside_referenceBall (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    {p : Params (m + n)} (hp : (∑ i, (p i).1 ^ 2) ≤ 1024 * (Precision.bits b (m + n) : ℝ))
    {q : H.Point} (hq : q ∉ referenceBall H c z) :
    tailRadius b (m + n) ^ 2 < energy H c (centers z g p) q := by
  rw [mem_referenceBall, not_le] at hq
  rw [tailRadius, Real.sq_sqrt (by positivity)]
  linarith only [hq, hp, (energy_motion H c z hl p q).1]

theorem inside_referenceBall (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    {p : Params (m + n)} (hp : (∑ i, (p i).1 ^ 2) ≤ 1024 * (Precision.bits b (m + n) : ℝ))
    {q : H.Point} (hq : q ∈ referenceBall H c z) :
    energy H c (centers z g p) q ≤ 9216 * (Precision.bits b (m + n) : ℝ) := by
  rw [mem_referenceBall] at hq
  linarith only [hq, hp, (energy_motion H c z hl p q).2]

end Motion

/-! ## The tail for a fixed set of coefficients -/

section Tail

private theorem tail_estimate {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : Summable f) (u : ι → ℝ) (hu : Summable u) (hu0 : ∀ i, 0 ≤ u i)
    (ho : ∀ i ∉ s, ‖f i‖ ≤ u i) :
    ‖(∑' i, f i) - ∑ i ∈ s, f i‖ ≤ ∑' i, u i := by
  classical
  let kept (i : ι) := if i ∈ s then f i else 0
  have hzero (i) (hi : i ∉ s) : kept i = 0 := if_neg hi
  have hk : Summable kept := summable_of_ne_finset_zero hzero
  have he : (∑' i, kept i) = ∑ i ∈ s, f i := by
    rw [tsum_eq_sum hzero]
    exact sum_congr rfl fun i hi => if_pos hi
  have hd (i) : ‖f i - kept i‖ ≤ u i := by
    by_cases hi : i ∈ s
    · simpa [kept, hi] using hu0 i
    · simpa [kept, hi] using ho i hi
  have hs := hu.of_nonneg_of_le (fun _ => norm_nonneg _) hd
  rw [← he, ← hf.tsum_sub hk]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hd hu)

variable {A : Matrix (Fin m) (Fin n) ℝ} {L : Fin (m + n) → ℕ}
  {g : Family b L} (H : Frame.{0} A (castVec (widths g)))

/-- A single lattice term after both transformations. -/
def term (c : V n) (a : V (m + n)) (q : H.Point) :=
  H.gaussian c a q * H.phase c a q

theorem term_norm (c : V n) (a : V (m + n)) (q : H.Point) :
    ‖term H c a q‖ = Real.exp (-Real.pi * energy H c a q) := by
  rw [term, norm_mul, H.phase_norm, mul_one, Frame.gaussian, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  rfl

/-- The uniform tail at every parameter with the displacement bound.
All lattice indices are tested at the reference center. -/
theorem shared_tail (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (hd : 2 ≤ m + n) {p : Params (m + n)}
    (hp : (∑ i, (p i).1 ^ 2) ≤ 1024 * (Precision.bits b (m + n) : ℝ)) :
    ‖(∑' q, term H c (centers z g p) q) -
      ∑ q ∈ referenceBall H c z, term H c (centers z g p) q‖ ≤
        Real.exp (-Real.pi * tailRadius b (m + n) ^ 2 / 2) *
          (2 * Real.sqrt (m + n : ℕ)) ^ (m + n) := by
  let u (q : H.Point) := Enumeration.outside (tailRadius b (m + n))
    (energy H c (centers z g p) q)
  obtain ⟨hs, hsum⟩ := H.run.gaussian_tail_le Box.gaussianMass H.dim hd
    (H.center c (centers z g p)) (tailRadius b (m + n))
  refine (tail_estimate _ _ (series_summable H c (centers z g p)).of_norm u hs ?_ ?_).trans hsum
  · intro q
    unfold u Enumeration.outside
    split <;> positivity
  · intro q hq
    change ‖term H c (centers z g p) q‖ ≤ u q
    unfold u Enumeration.outside
    rw [term_norm, if_pos (outside_referenceBall H c z hl hp hq)]

theorem shared_tail_bits (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (hd : 2 ≤ m + n) (hb : m + n ≤ 2 * b) {p : Params (m + n)}
    (hp : (∑ i, (p i).1 ^ 2) ≤ 1024 * (Precision.bits b (m + n) : ℝ)) :
    ‖(∑' q, term H c (centers z g p) q) -
      ∑ q ∈ referenceBall H c z, term H c (centers z g p) q‖ ≤
        eps (1535 * Precision.bits b (m + n)) := by
  let K := Precision.bits b (m + n)
  have hk : 0 < K := (show 0 < b by omega).trans_le (Precision.base_le_bits _ _)
  have hr : tailRadius b (m + n) ^ 2 = 64 * ((16 * K : ℕ) : ℝ) := by
    rw [tailRadius, Real.sq_sqrt (by positivity)]
    push_cast
    unfold K
    ring
  refine (shared_tail H c z hl hd hp).trans ?_
  rw [mul_comm]
  exact (mul_le_mul (Precision.dimension_bound hb) (Precision.radius_decay (by positivity) hr).le
    (Real.exp_pos _).le (by positivity)).trans (Precision.scale_eps_le (by unfold K; omega))

end Tail

/-! ## Uniform control of the two determinant factors -/

section Factors

open DLog.Precision (bits inverseBlock)
variable {A : Matrix (Fin m) (Fin n) ℝ} {L : Fin (m + n) → ℕ}
  {g : Family b L} {B : ℕ}

/-- The dyadic cutoff leaves every width larger than the reciprocal
of the precision used for smoothing. -/
private theorem scale_size (b : ℕ) :
    4 * PairProducts.A (ContinuousWindow.precision b) ≤ 128 * (b + 1) := by
  rw [PairProducts.A, ContinuousWindow.precision_eq]
  let k := Nat.clog 2 (128 * (b + 1))
  have hk : 7 ≤ k := Nat.clog_mono_right 2 (show 128 ≤ 128 * (b + 1) by omega)
  have ht : 2 ^ (k - 1) < 128 * (b + 1) := by
    by_contra! h
    have : k ≤ k - 1 := Nat.clog_le_of_le_pow h
    omega
  rw [show 4 = 2 ^ 2 by decide, ← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (show 2 + (k + 1) / 2 ≤ k - 1 by omega)).trans ht.le

theorem width_bounds (hl : ∀ i, 0 < L i) (g : Family b L) (i : Fin (m + n)) :
    (castVec (widths g) i)⁻¹ ≤ ((128 * (b + 1) : ℕ) : ℝ) ∧
      castVec (widths g) i ≤ L i := by
  rw [width_cast]
  have h := PairInterval.width_bounds (hl i) (axis (g i))
  have h0 := PairInterval.A_pos (ContinuousWindow.precision b)
  refine ⟨?_, h.2⟩
  have he := (div_lt_iff₀ (by positivity : (0 : ℝ) <
    4 * PairProducts.A (ContinuousWindow.precision b))).mp h.1
  rw [inv_le_iff_one_le_mul₀' (PairInterval.width_pos (hl i) _)]
  exact he.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast scale_size b)
    (PairInterval.width_pos (hl i) _).le)

theorem det_le (hl : ∀ i, 0 < L i) (hv : ∏ i, L i ≤ 2 ^ (2 * b)) (g : Family b L) :
    ‖(WindowTheta.det m n (castVec (widths g)) : ℂ)‖ ≤ 2 ^ (2 * bits b (m + n)) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (WindowTheta.det_pos (widths_pos hl g)),
    WindowTheta.det, det_diagonal]
  have hv' : ∏ i, (L i : ℝ) ≤ 2 ^ (2 * b) := by exact_mod_cast hv
  rw [Fin.prod_univ_add] at hv'
  have h1 : 1 ≤ ∏ i : Fin m, (L (Fin.castAdd n i) : ℝ) :=
    one_le_prod fun i _ => Nat.one_le_cast.mpr (hl _)
  have h0 : 0 ≤ ∏ i : Fin n, (L (Fin.natAdd m i) : ℝ) := by positivity
  refine le_trans ?_ ((le_mul_of_one_le_left h0 h1).trans (hv'.trans ?_))
  · exact prod_le_prod (fun i _ => (widths_pos hl g _).le)
      fun i _ => (width_bounds hl g (Fin.natAdd m i)).2
  · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Precision.base_le_bits _ _))

/-- The integer change preserves the lower bound on the volume of the
prefix lattice. The proof uses the inverse of the original block basis. -/
theorem reciprocal_le (hl : ∀ i, 0 < L i) (hd : m + n ≤ 2 * b)
    (hB : 1 ≤ B) (hmax : ∀ i, L i ≤ B) (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b))
    (ha : ∀ i j, |A i j| ≤ 1) (H : Frame.{0} A (castVec (widths g))) :
    ‖(H.volume : ℂ)⁻¹‖ ≤ 2 ^ (4 * bits b (m + n)) := by
  let S := castVec (widths g) ∘ Fin.castAdd n
  let T := castVec (widths g) ∘ Fin.natAdd m
  let G := (inverseBlock S T A).submatrix H.order H.order
  have hg : G * (WindowTheta.basis A (castVec (widths g))).submatrix H.order H.order = 1 := by
    unfold G WindowTheta.basis
    rw [submatrix_mul_equiv]
    change (inverseBlock S T A * Poisson.blockBasis S T A).submatrix H.order H.order = 1
    rw [Precision.inverseBlock_mul (S := S) (T := T) (fun i => widths_pos hl g _)
      (fun i => widths_pos hl g _), submatrix_one_equiv]
  have hc : ∀ i j, |G i j| ≤ ((128 * (b + 1) * B : ℕ) : ℝ) := by
    intro i j
    refine Precision.inverseBlock_le (S := S) (T := T) (by positivity) ha ?_ ?_ (H.order i) (H.order j)
    · intro x
      rw [abs_of_pos (show 0 < S x from widths_pos hl g _)]
      refine (width_bounds hl g (Fin.castAdd n x)).2.trans ?_
      exact_mod_cast (hmax _).trans (Nat.le_mul_of_pos_left B (by positivity : 0 < 128 * (b + 1)))
    · intro y
      rw [abs_of_pos (inv_pos.mpr (show 0 < T y from widths_pos hl g _))]
      exact (width_bounds hl g (Fin.natAdd m y)).1.trans
        (by exact_mod_cast Nat.le_mul_of_pos_right (128 * (b + 1)) hB)
  have hvol : 0 < H.volume := H.triangular.front_pos.det_pos
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hvol]
  refine (Precision.inv_front_le H.M (Precision.realMatrix_det_ne_zero H.unimodular)
    hg (by positivity) hc H.orthogonal H.triangular).trans ?_
  have hdim : H.k + H.l = m + n := by simpa using Fintype.card_congr H.order
  rw [hdim]
  exact_mod_cast Precision.cost_of_prefix hB hd ((Nat.le_add_right _ _).trans_eq hdim) hbudget

end Factors

/-! ## The finite kernel on a retained cell -/

section Finite

variable {A : Matrix (Fin m) (Fin n) ℝ} {L : Fin (m + n) → ℕ}
  {g : Family b L} (H : Frame.{0} A (castVec (widths g)))

/-- Restrict the inner lattice series to the fixed reference ball. -/
def finiteKernel (c : V n) (z : Z (m + n)) (p : Params (m + n)) : ℂ :=
  amplitude g p * ((WindowTheta.det m n (castVec (widths g)) : ℂ) * (H.volume : ℂ)⁻¹ *
    ∑ q ∈ referenceBall H c z, term H c (centers z g p) q)

theorem finiteKernel_error {B : ℕ} (c : V n) (z : Z (m + n)) (hl : ∀ i, 0 < L i)
    (hd : 2 ≤ m + n) (hb : m + n ≤ 2 * b) (hv : ∏ i, L i ≤ 2 ^ (2 * b))
    (hB : 1 ≤ B) (hmax : ∀ i, L i ≤ B) (hbudget : B ^ (m + n) ≤ 2 ^ (4 * b))
    (ha : ∀ i j, |A i j| ≤ 1)
    {p : Params (m + n)} (hp : (∑ i, (p i).1 ^ 2) ≤ 1024 * (Precision.bits b (m + n) : ℝ)) :
    ‖transformed c z g H p - finiteKernel H c z p‖ ≤
      ‖amplitude g p‖ * eps (1529 * Precision.bits b (m + n)) := by
  unfold transformed finiteKernel
  rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hdu := mul_le_mul (det_le hl hv g) (reciprocal_le hl hb hB hmax hbudget ha H)
    (norm_nonneg _) (by positivity)
  rw [← pow_add] at hdu
  exact (mul_le_mul hdu (shared_tail_bits H c z hl hd hb hp) (norm_nonneg _) (by positivity)).trans
    (Precision.scale_eps_le (by omega))

/-- Each orientation has modulus one. -/
theorem orientation_norm {s : ℕ} (v : Choice b s) : ‖orientation v‖ = 1 := by
  rw [orientation, norm_mul, PairInterval.sign_norm, one_mul]
  rcases v with _ | ⟨w, l⟩
  · simp [displacement]
  · cases l <;> simp [displacement, ContinuousWindow.direction]

theorem amplitude_le {L' : Fin d → ℕ} (f : Family b L') (p : Params d) :
    ‖amplitude f p‖ ≤ ContinuousWindow.majorant f p := by
  have hw : 0 ≤ ∏ i, density (f i) (p i) :=
    prod_nonneg fun _ _ => (ContinuousWindow.density_pos _ _).le
  rw [amplitude, norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg hw]
  simp only [orientation_norm, Finset.prod_const_one, one_mul]
  apply prod_le_prod (fun i _ => (ContinuousWindow.density_pos (f i) (p i)).le)
  intro i _
  have h0 : 0 ≤ ContinuousWindow.fineEnergy (f i) (p i) := by
    cases f i <;> simp [ContinuousWindow.fineEnergy]
    positivity
  exact le_mul_of_one_le_left (ContinuousWindow.density_pos _ _).le
    (Real.one_le_exp_iff.mpr (by positivity))

/-- The total absolute mass of a family's signed density is at most one. -/
theorem amplitude_mass {L' : Fin d → ℕ} (f : Family b L') :
    (∫ p, ‖amplitude f p‖ ∂productLaw f) ≤ 1 :=
  (integral_mono (amplitude_integrable f).norm
    (ContinuousWindow.majorant_integrable f) (amplitude_le f)).trans
      (ContinuousWindow.majorant_mass f)

theorem centers_continuous {L' : Fin d → ℕ} (z : Z d) (f : Family b L') :
    Continuous (centers z f) := by
  apply continuous_pi
  intro i
  simp only [centers, movingCenter]
  fun_prop

private theorem shift_continuous (c : V n) : Continuous (H.shift c) := by
  apply continuous_pi
  intro i
  simp only [Frame.shift, Function.comp_apply]
  cases H.order i <;> simp [WindowTheta.shift, Poisson.blockShift, mulVec_diagonal] <;> fun_prop

private theorem frequency_continuous : Continuous H.frequency := by
  apply continuous_pi
  intro i
  simp only [Frame.frequency, Function.comp_apply]
  cases H.order i <;> simp [WindowTheta.frequency, Poisson.blockFrequency, mulVec_diagonal] <;> fun_prop

private theorem first_continuous {X : Type*} [TopologicalSpace X] {k l : ℕ}
    {f : X → V (k + l)} (hf : Continuous f) : Continuous (fun x => first k l (f x)) :=
  continuous_pi fun i => (continuous_apply (Fin.castAdd l i)).comp hf

private theorem last_continuous {X : Type*} [TopologicalSpace X] {k l : ℕ}
    {f : X → V (k + l)} (hf : Continuous f) : Continuous (fun x => last k l (f x)) :=
  continuous_pi fun i => (continuous_apply (Fin.natAdd k i)).comp hf

/-- Each individual term is continuous in the real centers. No choice
of a nearest point or a different frame occurs as the center varies. -/
theorem term_continuous (c : V n) (q : H.Point) :
    Continuous (fun a => term H c a q) := by
  have ht : Continuous (fun a => H.U *ᵥ H.shift c a) :=
    continuous_const.matrix_mulVec (shift_continuous H c)
  have hf : Continuous (fun a => H.U *ᵥ H.frequency a) :=
    continuous_const.matrix_mulVec (frequency_continuous H)
  have hX : Continuous (fun a => point (back H.k H.l (H.U * H.basis)) (H.coeffEquiv q).1 +
      last H.k H.l (H.U *ᵥ H.shift c a)) := continuous_const.add (last_continuous ht)
  have hY : Continuous (fun a => dual (front H.k H.l (H.U * H.basis)) (H.coeffEquiv q).2 -
      first H.k H.l (H.U *ᵥ H.frequency a)) := continuous_const.sub (first_continuous hf)
  have he : Continuous (fun a => energy H c a q) := by
    simp_rw [energy_eq]
    exact (hX.dotProduct hX).add (hY.dotProduct hY)
  have hphase : Continuous (fun a => H.phase c a q) := by
    simp only [Frame.phase_eq, SplitGeometry.splitPhase, Poisson.e, projectedShift]
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (((last_continuous hf).dotProduct hX).add
        (continuous_const.dotProduct (continuous_const.add (first_continuous ht))))))
  have hgauss : Continuous (fun a => H.gaussian c a q) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul he))
  exact hgauss.mul hphase

def weightedTerm (c : V n) (z : Z (m + n)) (q : H.Point) (p : Params (m + n)) : ℂ :=
  amplitude g p * term H c (centers z g p) q

theorem weightedTerm_integrable (c : V n) (z : Z (m + n)) (q : H.Point) :
    Integrable (weightedTerm H c z q) (productLaw g) := by
  have h := (term_continuous H c q).comp (centers_continuous z g)
  apply (amplitude_integrable g).mono
  · exact (amplitude_integrable g).aestronglyMeasurable.mul h.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun p => ?_
  rw [weightedTerm, norm_mul, term_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
      (Precision.energy_nonneg _ _ _ _)))

theorem finiteKernel_eq (c : V n) (z : Z (m + n)) :
    finiteKernel H c z = fun p =>
      (WindowTheta.det m n (castVec (widths g)) : ℂ) * (H.volume : ℂ)⁻¹ *
        ∑ q ∈ referenceBall H c z, weightedTerm H c z q p := by
  funext p
  simp only [finiteKernel, weightedTerm, ← mul_sum]
  ring

theorem finiteKernel_integrable (c : V n) (z : Z (m + n)) :
    Integrable (finiteKernel H c z) (productLaw g) := by
  rw [finiteKernel_eq]
  exact (integrable_finsetSum _ (fun q _ => weightedTerm_integrable H c z q)).const_mul _

/-- Interchange the integrations with the finite sum over the reference
ball. The same equality holds on an individual cell or on their union. -/
theorem finiteKernel_integral (c : V n) (z : Z (m + n)) (S : Set (Params (m + n))) :
    (∫ p in S, finiteKernel H c z p ∂productLaw g) =
      (WindowTheta.det m n (castVec (widths g)) : ℂ) * (H.volume : ℂ)⁻¹ *
        ∑ q ∈ referenceBall H c z, ∫ p in S, weightedTerm H c z q p ∂productLaw g := by
  rw [finiteKernel_eq, integral_const_mul,
    integral_finsetSum _ (fun q _ => (weightedTerm_integrable H c z q).integrableOn)]

end Finite

/-! ## Unwrapped angles and rational coefficients -/

section RawValues

open DLog.RationalFrameSum (ofFrame)

/-- The angle in turns before applying the character. Equality of its
complex exponential alone would only determine it modulo one. -/
def rawAngle {W : V (m + n)} {A : Matrix (Fin m) (Fin n) ℝ} (H : Frame.{0} A W)
    (c : V n) (a : V (m + n)) (q : H.Point) : ℝ :=
  last H.k H.l (rotate H (WindowTheta.frequency m n W a)) ⬝ᵥ primal H c a q +
    dual (front H.k H.l (H.U * H.basis)) (H.coeffEquiv q).2 ⬝ᵥ
      projectedShift (cross H.k H.l (H.U * H.basis))
        (first H.k H.l (rotate H (WindowTheta.shift c W a))) (H.coeffEquiv q).1

private theorem rotate_dot (k l : ℕ) {U : Triangular.Mat (k + l)} (hu : Uᵀ * U = 1)
    (x y : V (k + l)) :
    x ⬝ᵥ y = first k l (U *ᵥ x) ⬝ᵥ first k l (U *ᵥ y) +
      last k l (U *ᵥ x) ⬝ᵥ last k l (U *ᵥ y) := by
  have he : (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hu, one_mulVec]
  rw [← he, dotProduct, Fin.sum_univ_add]
  rfl

private theorem split_angle (k l : ℕ) {F U : Triangular.Mat (k + l)} {B : QMat (k + l)}
    (hu : Uᵀ * U = 1) (hr : Triangular.Positive (U * F)) (hF : F = castMatrix B)
    {c ξ : V (k + l)} {t ν : QV (k + l)} (ht : c = castVec t) (hν : ξ = castVec ν)
    (q : Z l × Z k) :
    last k l (U *ᵥ ξ) ⬝ᵥ (point (back k l (U * F)) q.1 + last k l (U *ᵥ c)) +
    dual (front k l (U * F)) q.2 ⬝ᵥ
      projectedShift (cross k l (U * F)) (first k l (U *ᵥ c)) q.1 =
      (RationalGeometry.angle k l B t ν q : ℝ) := by
  subst F c ξ
  obtain ⟨ht₁, ht₂⟩ := RationalGeometry.rotate_representative k l B U t q.1
  obtain ⟨hw₁, hw₂⟩ := RationalGeometry.rotate_dualPoint k l hu hr q.2
  have hp := RationalGeometry.rotate_project k l hu hr
  have h1 (x y : V (k + l)) : first k l (x - y) = first k l x - first k l y := rfl
  have h2 (x y : V (k + l)) : last k l (x - y) = last k l x - last k l y := rfl
  simp only [RationalGeometry.angle, Rat.cast_add, RationalGeometry.cast_dot, rotate_dot k l hu,
    RationalGeometry.cast_sub, mulVec_sub, h1, h2, (hp _).1, (hp _).2, ht₁, ht₂, hw₁, hw₂,
    sub_self, sub_zero, zero_dotProduct, dotProduct_zero, zero_add, add_zero]

variable {L : Fin (m + n) → ℕ}
  (A : QCols m n) (g : Family b L) (H : Frame.{0} (castMatrix A) (castVec (widths g)))
  (c : QV n) (z : Z (m + n)) {p : Params (m + n)} {s : QV (m + n)}

theorem shift_cast (hs : ∀ i, (p i).1 = (s i : ℝ)) :
    H.shift (castVec c) (centers z g p) = castVec (shiftQ c z g (ofFrame H) s) := by
  rw [centers_eq z g hs]
  exact congrArg (fun x => x ∘ H.order)
    (RationalProducts.cast_shift c (widths g) (centersQ z g s)).symm

theorem frequency_cast (hs : ∀ i, (p i).1 = (s i : ℝ)) :
    H.frequency (centers z g p) = castVec (frequencyQ z g (ofFrame H) s) := by
  rw [centers_eq z g hs]
  exact congrArg (fun x => x ∘ H.order)
    (RationalProducts.cast_frequency m n (widths g) (centersQ z g s)).symm

theorem energy_cast (hs : ∀ i, (p i).1 = (s i : ℝ)) (q : H.Point) :
    energy H (castVec c) (centers z g p) q =
      (RationalGeometry.energy H.k H.l (basisQ A g (ofFrame H))
        (shiftQ c z g (ofFrame H) s) (frequencyQ z g (ofFrame H) s) (H.coeffEquiv q) : ℝ) :=
  (H.energy_eq (castVec c) (centers z g p) q).trans
    (RationalGeometry.splitSq_eq_of_cast H.k H.l H.orthogonal H.triangular
      (basis_eq A g H) (shift_cast A g H c z hs) (frequency_cast A g H z hs) (H.coeffEquiv q))

theorem angle_cast (hs : ∀ i, (p i).1 = (s i : ℝ)) (q : H.Point) :
    rawAngle H (castVec c) (centers z g p) q =
      (RationalGeometry.angle H.k H.l (basisQ A g (ofFrame H))
        (shiftQ c z g (ofFrame H) s) (frequencyQ z g (ofFrame H) s) (H.coeffEquiv q) : ℝ) :=
  split_angle H.k H.l H.orthogonal H.triangular
    (basis_eq A g H) (shift_cast A g H c z hs) (frequency_cast A g H z hs) (H.coeffEquiv q)

/-- Embedding the rational energy and unwrapped angle gives the two
analytic factors at any rational center. -/
theorem rational_leaf (hs : ∀ i, (p i).1 = (s i : ℝ)) (q : H.Point) :
    let F := basisQ A g (ofFrame H)
    let t := shiftQ c z g (ofFrame H) s
    let ν := frequencyQ z g (ofFrame H) s
    let w := H.coeffEquiv q
    H.gaussian (castVec c) (centers z g p) q =
      (Real.exp (-Real.pi * (RationalGeometry.energy H.k H.l F t ν w : ℝ)) : ℂ) ∧
    H.phase (castVec c) (centers z g p) q =
      Complex.exp (2 * Real.pi * Complex.I * (RationalGeometry.angle H.k H.l F t ν w : ℂ)) := by
  dsimp only
  constructor
  · exact congrArg (fun y : ℝ => (Real.exp (-Real.pi * y) : ℂ)) (energy_cast A g H c z hs q)
  · rw [← Complex.ofReal_ratCast]
    exact congrArg Poisson.e (angle_cast A g H c z hs q)

end RawValues

/-! ## Computing the common reference ball over the rationals

The traversal uses the integer basis change and the center at zero
displacement. The orthogonal matrix belongs to the proof. All calls
use squared radius `4096 * λ`, with `λ = Precision.bits b (m + n)`.
-/

section RationalTraversal

open DLog.RationalFrameSum (Change ofFrame)

variable {L : Fin (m + n) → ℕ}

/-- The coefficient, squared lengths, affine projection and phase data
for the fixed center. The two functions on integer lists decode points
in the suffix and reversed dual order of the traversal. -/
def referenceInput (A : QCols m n) (c : QV n) (z : Z (m + n)) (g : Family b L)
    (C : Change m n) : RationalSum.Input :=
  let F := basisQ A g C
  let t := shiftQ c z g C 0
  let ν := frequencyQ z g C 0
  { center := RationalCenters.center C.k C.l F t ν
    sq := RationalCenters.axisSq C.k C.l F
    coefficient := (RationalProducts.det m n (widths g), 0)
    gram := RationalGeometry.gram C.k C.l F
    energy := fun xs => RationalGeometry.energy C.k C.l F t ν (RationalSum.unpack C.k C.l xs)
    angle := fun xs => RationalGeometry.angle C.k C.l F t ν (RationalSum.unpack C.k C.l xs) }

def radiusSquare (b d : ℕ) : ℚ := 4096 * (Precision.bits b d : ℚ)

theorem radiusSquare_eq (b d : ℕ) :
    Real.sqrt (radiusSquare b d : ℝ) = refRadius b d := by
  simp only [radiusSquare, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, refRadius]

variable (A : QCols m n) (c : QV n) (z : Z (m + n)) (g : Family b L)
  (H : Frame.{0} (castMatrix A) (castVec (widths g)))

theorem referenceInput_matches :
    (referenceInput A c z g (ofFrame H)).Matches 1
      (H.data (castVec c) (centers z g 0) id) := by
  let F : QMat (H.k + H.l) := basisQ A g (ofFrame H)
  let t : QV (H.k + H.l) := shiftQ c z g (ofFrame H) 0
  let ν : QV (H.k + H.l) := frequencyQ z g (ofFrame H) 0
  have hF : H.basis = castMatrix F := basis_eq A g H
  have hr : Triangular.Positive (H.U * castMatrix F) := by
    rw [← hF]
    exact H.triangular
  have ht : H.shift (castVec c) (centers z g 0) = castVec t :=
    shift_cast A g H c z (s := 0) (by simp)
  have hν : H.frequency (centers z g 0) = castVec ν :=
    frequency_cast A g H z (s := 0) (by simp)
  refine ⟨RationalCenters.axisSq_pos H.k H.l H.orthogonal hr, ?_, ?_, ?_⟩
  · have he := RationalCenters.axisSq_eq H.k H.l H.orthogonal hr
    rw [← hF] at he
    exact he
  · have he := RationalCenters.center_eq H.k H.l H.orthogonal hr t ν
    rw [SplitGeometry.thetaCenter, ← hF, ← ht, ← hν] at he
    exact he
  · change RationalInput.value (RationalProducts.det m n (widths g), 0) =
      1 * (WindowTheta.det m n (fun i => (widths g i : ℝ)) : ℂ)
    rw [← RationalProducts.cast_det]
    apply Complex.ext <;> simp [RationalInput.value]

/-- Rational traversal data give the exact Gram determinant, energy
and angle at the reference center. -/
theorem reference_leaf (q : H.Point) :
    let I := referenceInput A c z g (ofFrame H)
    let xs := ExactBall.coordinates _ q
    H.volume = Real.sqrt (I.gram : ℝ) ∧
    H.gaussian (castVec c) (centers z g 0) q =
      (Real.exp (-Real.pi * (I.energy xs : ℝ)) : ℂ) ∧
    H.phase (castVec c) (centers z g 0) q =
      Complex.exp (2 * Real.pi * Complex.I * (I.angle xs : ℂ)) := by
  refine ⟨volume_eq A g H, ?_⟩
  have he : RationalSum.unpack H.k H.l (ExactBall.coordinates _ q) = H.coeffEquiv q :=
    RationalSum.unpack_coordinates H.k H.l H.triangular q
  have h := rational_leaf A g H c z (p := 0) (s := 0) (by simp) q
  dsimp only at h
  rw [← he] at h
  exact h

end RationalTraversal

section Traversal

open DLog.RationalFrameSum (Change ofFrame)

variable {L : Fin (m + n) → ℕ}
  (A : QCols m n) (c : QV n) (z : Z (m + n)) (g : Family b L)
  (H : Frame.{0} (castMatrix A) (castVec (widths g)))

private theorem transport_ball {s t : List ℝ} (h : s = t) (center : List ℤ → ℝ)
    (hs : ∀ x ∈ s, 0 < x) (ht : ∀ x ∈ t, 0 < x) (R : ℝ) :
    (Precision.ball center hs R).map (ExactBall.encode s) =
      (Precision.ball center ht R).map (ExactBall.encode t) := by
  subst t
  rfl

/-- All coefficients in the common reference ball, including boundary
points, are obtained by a search using only integers and rationals. -/
theorem referenceBall_eq :
    let I := referenceInput A c z g (ofFrame H)
    ExactBall.rationalBall I.center I.sq (radiusSquare b (m + n)) =
      (referenceBall H (castVec c) z).map
        (ExactBall.encode (H.right ++ Enumeration.dual H.left).reverse) := by
  dsimp only
  have h := referenceInput_matches A c z g H
  have hr : 0 ≤ radiusSquare b (m + n) := by unfold radiusSquare; positivity
  rw [ExactBall.rationalBall_eq _ h.sq_pos hr, h.center_eq, radiusSquare_eq]
  exact transport_ball h.lengths_eq _ _ H.run.order.2 _

/-- The rational search also has exactly the visit count of the
geometric tree. This equality includes nodes with no children. -/
theorem referenceVisits_eq :
    let I := referenceInput A c z g (ofFrame H)
    let s := (H.right ++ Enumeration.dual H.left).reverse
    ExactBall.rationalVisits I.center I.sq (radiusSquare b (m + n)) =
      Enumeration.visits (ExactBall.choices (H.center (castVec c) (centers z g 0))
        s (refRadius b (m + n))) s [] := by
  dsimp only
  have h := referenceInput_matches A c z g H
  have hr : 0 ≤ radiusSquare b (m + n) := by unfold radiusSquare; positivity
  rw [ExactBall.rationalVisits_eq _ h.sq_pos hr, h.center_eq, h.lengths_eq, radiusSquare_eq]
  rfl

variable {M : Type*} [AddCommMonoid M]

/-- Sum a supplied function of integer coefficients in traversal order.
The function may itself perform an integral or a finite approximation. -/
def fold (C : Change m n) (f : List ℤ → M) : M :=
  let I := referenceInput A c z g C
  RationalSum.foldLeaves (ExactBall.rationalChoices I.center I.sq (radiusSquare b (m + n)))
    f I.sq.length []

theorem fold_eq (f : List ℤ → M) :
    fold A c z g (ofFrame H) f =
      ∑ q ∈ referenceBall H (castVec c) z, f (ExactBall.coordinates _ q) := by
  let I := referenceInput A c z g (ofFrame H)
  have h : fold A c z g (ofFrame H) f =
      ∑ xs ∈ ExactBall.rationalBall I.center I.sq (radiusSquare b (m + n)), f xs := by
    simp only [fold, RationalSum.foldLeaves_eq, I, ExactBall.rationalBall, List.reverse_nil,
      List.nil_append]
  rw [h, referenceBall_eq A c z g H, sum_map]
  rfl

end Traversal

section DirectTraversal

variable {L : Fin (d + d) → ℕ} {M : Type*} [AddCommMonoid M]

/-- The direct reduction and the subsequent rational traversal take
no real orthogonal matrix or precomputed basis as input. -/
def directFold (A : QMat d) (c : QV d) (z : Z (d + d)) (g : Family b L)
    (f : List ℤ → M) : M :=
  fold A c z g (Direct.changes d A (widths g)) f

theorem directFold_eq (A : QMat d) (c : QV d) (z : Z (d + d))
    (hl : ∀ i, 0 < L i) (g : Family b L) (f : List ℤ → M) :
    directFold A c z g f = ∑ q ∈ referenceBall (directFrame A hl g) (castVec c) z,
      f (ExactBall.coordinates _ q) := by
  rw [directFold, directFrame_spec A hl g]
  exact fold_eq _ _ _ _ _ _

/-- The mathematical value of a single coefficient list. The integral
is exact here. A numerical routine can be compared with this quantity
locally, before summing over the ball. -/
def leafIntegral (A : QMat d) (c : QV d) (z : Z (d + d))
    (hl : ∀ i, 0 < L i) (g : Family b L) (S : Set (Params (d + d))) (xs : List ℤ) : ℂ :=
  let H := directFrame A hl g
  let q := H.coeffEquiv.symm (RationalSum.unpack H.k H.l xs)
  (WindowTheta.det d d (castVec (widths g)) : ℂ) * (H.volume : ℂ)⁻¹ *
    ∫ p in S, weightedTerm H (castVec c) z q p ∂productLaw g

theorem leafIntegral_eq (A : QMat d) (c : QV d) (z : Z (d + d))
    (hl : ∀ i, 0 < L i) (g : Family b L) (S : Set (Params (d + d)))
    (q : (directFrame A hl g).Point) :
    let H := directFrame A hl g
    leafIntegral A c z hl g S (ExactBall.coordinates _ q) =
      (WindowTheta.det d d (castVec (widths g)) : ℂ) * (H.volume : ℂ)⁻¹ *
        ∫ p in S, weightedTerm H (castVec c) z q p ∂productLaw g := by
  let H := directFrame A hl g
  have he : RationalSum.unpack H.k H.l (ExactBall.coordinates _ q) = H.coeffEquiv q :=
    RationalSum.unpack_coordinates H.k H.l H.triangular q
  simp only [leafIntegral, H] at *
  rw [he, Equiv.symm_apply_apply]

/-- The integral of the finite kernel is exactly the result of the
rational traversal with an exact integral supplied at each leaf. -/
theorem integral_directFold (A : QMat d) (c : QV d) (z : Z (d + d))
    (hl : ∀ i, 0 < L i) (g : Family b L) (S : Set (Params (d + d))) :
    (∫ p in S, finiteKernel (directFrame A hl g) (castVec c) z p ∂productLaw g) =
      directFold A c z g (leafIntegral A c z hl g S) := by
  rw [directFold_eq A c z hl, finiteKernel_integral, mul_sum]
  exact sum_congr rfl fun q _ => (leafIntegral_eq A c z hl g S q).symm

/-- The local errors add with multiplicity over the actual reference
ball, even if the numerical routine returns equal values at distinct points. -/
theorem integral_fold_error (A : QMat d) (c : QV d) (z : Z (d + d))
    (hl : ∀ i, 0 < L i) (g : Family b L) (S : Set (Params (d + d)))
    (f : List ℤ → ℂ) {η : ℝ}
    (hf : ∀ q ∈ referenceBall (directFrame A hl g) (castVec c) z,
      let xs := ExactBall.coordinates _ q
      ‖leafIntegral A c z hl g S xs - f xs‖ ≤ η) :
    ‖(∫ p in S, finiteKernel (directFrame A hl g) (castVec c) z p ∂productLaw g) -
      directFold A c z g f‖ ≤
        ((referenceBall (directFrame A hl g) (castVec c) z).card : ℝ) * η := by
  rw [integral_directFold, directFold_eq A c z hl, directFold_eq A c z hl, ← sum_sub_distrib,
    ← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ hf)

end DirectTraversal

/-! ## A rational example

Both intervals have length 64. At the coarse scale the phase matrix is
`[1/2]`, the linear coefficient is `1/3` and both box origins are zero.
The reduction returns columns `(2,1)` and `(-1,-1)`, with a split after
the first. Both squared lengths after partial Poisson summation are
1024. For the integer list `[a,b]` the energy and angle are

* `1024 * (a² + (b + 2/3)²)`,
* `-b/4 - 1/6 - a*b/2 + a/4`.

Here `λ = 26`, so the independent integer test is `9a² + (3b+2)² ≤ 936`.
The following check records the visit count, number of leaves, sum of
energies and sum of unwrapped angles. It performs the actual reduction
and rational traversal, without evaluating a continuous integral.
-/

def traversalExample : ℕ × ℕ × ℚ × ℚ :=
  let A : QMat 1 := fun _ _ => 1 / 2
  let c : QV 1 := fun _ => 1 / 3
  let g : Family 6 (fun _ : Fin (1 + 1) => 64) := fun _ => none
  let C := Direct.changes 1 A (widths g)
  let I := referenceInput A c 0 g C
  (ExactBall.rationalVisits I.center I.sq (radiusSquare 6 2),
    fold A c 0 g C (fun x => ((1 : ℕ), I.energy x, I.angle x)))

#guard traversalExample == (350, 328, 157831168 / 9, -31 / 6)

end DLog.MovingPoisson

end
