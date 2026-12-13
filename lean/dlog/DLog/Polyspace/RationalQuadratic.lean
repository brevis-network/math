import DLog.Polyspace.LeafCoefficient

/-!
# Exact rational quadratics on the retained grid

The orthogonal coordinates in the analytic split need not be rational. We
recover the symmetric matrix and linear part of each exponent by evaluating
the *unwrapped* energy and phase on a fixed set of rational points. Values
at 0, the signed coordinate vectors and the sums of two coordinate vectors
suffice even for singular, complex quadratic forms. The resulting expression
is valid on all of real coordinate space, so evaluating outside the unit
cube for interpolation poses no problem.

The first part proves the interpolation identity, the second proves that
the actual moving-center exponent is quadratic, and the last part gives
the rational coefficients used by the modular moment routine.
-/

namespace DLog.RationalQuadratic

open Finset Matrix
open DLog.Triangular (V Z first last)
open DLog.SplitGeometry (squared)
open DLog.RationalGeometry (QV QCols castVec castMatrix)
open DLog.Precision (Frame)
open DLog.MovingPoisson
open DLog.IntegralError (GaussianRat realize)
open DLog.CellIntegral (Cube Index param)

variable {b d m n : ℕ}

section Interpolation

/-- A coordinate function of degree at most one. -/
def Aff (f : V d → ℝ) : Prop :=
  ∃ a : V d, ∃ t : ℝ, ∀ x, f x = a ⬝ᵥ x + t

/-- A preliminary quadratic representation. The matrix here need not
be symmetric and its entries need not be rational. -/
def Quad (f : V d → ℝ) : Prop :=
  ∃ A : Matrix (Fin d) (Fin d) ℝ, ∃ u : V d, ∃ t : ℝ,
    ∀ x, f x = x ⬝ᵥ (A *ᵥ x) + u ⬝ᵥ x + t

variable {f g : V d → ℝ}

theorem Aff.const (c : ℝ) : Aff (d := d) (fun _ => c) :=
  ⟨0, c, fun x => by simp⟩

theorem Aff.coord (j : Fin d) : Aff (fun x => x j) :=
  ⟨Pi.single j 1, 0, fun x => by simp⟩

theorem Aff.add (hf : Aff f) (hg : Aff g) : Aff (fun x => f x + g x) := by
  obtain ⟨a,t,ha⟩ := hf
  obtain ⟨b,s,hb⟩ := hg
  exact ⟨a+b,t+s,fun x => by dsimp only; rw [ha, hb, add_dotProduct]; ring⟩

theorem Aff.sub (hf : Aff f) (hg : Aff g) : Aff (fun x => f x - g x) := by
  obtain ⟨a,t,ha⟩ := hf
  obtain ⟨b,s,hb⟩ := hg
  exact ⟨a-b,t-s,fun x => by dsimp only; rw [ha, hb, sub_dotProduct]; ring⟩

theorem Aff.scale (hf : Aff f) (r : ℝ) : Aff (fun x => r * f x) := by
  obtain ⟨a,t,ha⟩ := hf
  exact ⟨r • a,r*t,fun x => by dsimp only; rw [ha, smul_dotProduct, smul_eq_mul]; ring⟩

theorem Aff.sum {ι : Type} (s : Finset ι) (u : ι → V d → ℝ)
    (h : ∀ i, Aff (u i)) : Aff (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Aff.const (d := d) 0)
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (h i).add ih

theorem Aff.mul (hf : Aff f) (hg : Aff g) : Quad (fun x => f x * g x) := by
  obtain ⟨a,t,ha⟩ := hf
  obtain ⟨b,s,hb⟩ := hg
  refine ⟨vecMulVec a b, s • a + t • b, t*s, fun x => ?_⟩
  have hr : vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
    ext i
    simp [mulVec, dotProduct, vecMulVec_apply, ← mul_assoc, mul_sum, mul_comm (∑ j, _)]
  dsimp only; rw [ha, hb, hr, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_comm x a]
  ring

theorem Quad.const (c : ℝ) : Quad (d := d) (fun _ => c) :=
  ⟨0,0,c,fun x => by simp⟩

theorem Quad.add (hf : Quad f) (hg : Quad g) : Quad (fun x => f x + g x) := by
  obtain ⟨A,a,t,ha⟩ := hf
  obtain ⟨B,b,s,hb⟩ := hg
  exact ⟨A+B,a+b,t+s,fun x => by dsimp only; rw [ha,hb,add_mulVec,dotProduct_add,add_dotProduct]; ring⟩

theorem Quad.scale (hf : Quad f) (r : ℝ) : Quad (fun x => r * f x) := by
  obtain ⟨A,a,t,ha⟩ := hf
  exact ⟨r • A,r • a,r*t,fun x => by
    dsimp only; rw [ha,smul_mulVec,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul]; ring⟩

theorem Quad.neg (hf : Quad f) : Quad (fun x => -f x) := by
  simpa only [neg_one_mul] using hf.scale (-1)

theorem Quad.sub (hf : Quad f) (hg : Quad g) : Quad (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Quad.sum {ι : Type} (s : Finset ι) (u : ι → V d → ℝ)
    (h : ∀ i, Quad (u i)) : Quad (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Quad.const (d := d) 0)
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (h i).add ih

theorem Quad.dot {k : ℕ} {u v : V d → V k}
    (hu : ∀ i, Aff (fun x => u x i)) (hv : ∀ i, Aff (fun x => v x i)) :
    Quad (fun x => u x ⬝ᵥ v x) :=
  Quad.sum _ (fun i x => u x i * v x i) (fun i => (hu i).mul (hv i))


/-- Half of the second difference. On the diagonal the last sample
is at twice the coordinate vector. -/
def sampleMatrix {K : Type*} [Field K] (f : (Fin d → K) → K) :
    Matrix (Fin d) (Fin d) K :=
  fun i j => (f (Pi.single i 1 + Pi.single j 1) - f (Pi.single i 1) -
      f (Pi.single j 1) + f 0) / 2

def sampleLinear {K : Type*} [Field K] (f : (Fin d → K) → K) (i : Fin d) : K :=
  (f (Pi.single i 1) - f (-Pi.single i 1)) / 2

theorem sampleMatrix_symm {K : Type*} [Field K] (f : (Fin d → K) → K) :
    (sampleMatrix f).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  dsimp only [sampleMatrix]
  rw [add_comm (Pi.single j 1) (Pi.single i 1)]
  ring

theorem Quad.interpolate (hf : Quad f) (x : V d) :
    x ⬝ᵥ (sampleMatrix f *ᵥ x) + sampleLinear f ⬝ᵥ x + f 0 = f x := by
  obtain ⟨A,u,c,h⟩ := hf
  have hM : sampleMatrix f = (1/2 : ℝ) • (A + Aᵀ) := by
    ext i j
    simp only [sampleMatrix, h, mulVec_add, add_dotProduct, dotProduct_add,
      mulVec_single_one, single_dotProduct, dotProduct_single, one_mul, mul_one,
      zero_dotProduct, dotProduct_zero, Matrix.col_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  have hL : sampleLinear f = u := by
    funext i
    simp only [sampleLinear, h, mulVec_neg, neg_dotProduct, dotProduct_neg,
      dotProduct_single_one]
    ring
  rw [hM, hL, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
    dotProduct_transpose_mulVec, smul_eq_mul, h 0, zero_dotProduct, dotProduct_zero, h x]
  ring


private theorem cast_single (i : Fin d) :
    castVec (Pi.single i 1) = Pi.single i 1 := by
  ext j
  simp [castVec, Pi.single_apply, apply_ite]

private theorem cast_zero : castVec (d := d) 0 = 0 := by
  ext i
  simp [castVec]

/-- Only the values on rational vectors have to be available to the
coefficient algorithm. -/
theorem Quad.rational (hf : Quad f) (F : QV d → ℚ)
    (h : ∀ y, (F y : ℝ) = f (castVec y)) (x : V d) :
    (∑ i, x i * ∑ j, (sampleMatrix (K := ℚ) F i j : ℝ) * x j) +
      (∑ i, (sampleLinear (K := ℚ) F i : ℝ) * x i) + (F 0 : ℝ) = f x := by
  have hh := hf.interpolate x
  simpa only [sampleMatrix, sampleLinear, mulVec, dotProduct, Rat.cast_div,
    Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat, h, RationalGeometry.cast_add, cast_zero,
    RationalGeometry.cast_neg, cast_single] using hh

end Interpolation

section ComplexForm

variable (F : QV d → GaussianRat)

def matOf : Matrix (Fin d) (Fin d) GaussianRat :=
  fun i j => ⟨sampleMatrix (fun y => (F y).re) i j, sampleMatrix (fun y => (F y).im) i j⟩

def linearOf (i : Fin d) : GaussianRat :=
  ⟨sampleLinear (fun y => (F y).re) i, sampleLinear (fun y => (F y).im) i⟩

theorem matOf_symm : (matOf F).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  dsimp only [matOf]
  rw [(sampleMatrix_symm (fun y => (F y).re)).apply i j,
    (sampleMatrix_symm (fun y => (F y).im)).apply i j]

private theorem realize_re (a : GaussianRat) : (realize a).re = (a.re : ℝ) := rfl
private theorem realize_im (a : GaussianRat) : (realize a).im = (a.im : ℝ) := rfl

theorem reconstruct (f : V d → ℂ) (hre : Quad (fun x => (f x).re))
    (him : Quad (fun x => (f x).im)) (h : ∀ y, realize (F y) = f (castVec y)) (x : V d) :
    IntegralError.quadratic realize (matOf F) (linearOf F) (F 0) x = f x := by
  apply Complex.ext
  · have hv := hre.rational (fun y => (F y).re) (fun y => congrArg Complex.re (h y)) x
    simpa only [IntegralError.quadratic, Complex.re_sum, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
      realize_re, matOf, linearOf] using hv
  · have hv := him.rational (fun y => (F y).im) (fun y => congrArg Complex.im (h y)) x
    simpa only [IntegralError.quadratic, Complex.im_sum, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
      zero_add, add_zero, realize_im, matOf, linearOf] using hv

end ComplexForm


section Cells

open DLog.ContinuousWindow (Choice gridWidth)

variable {L : Fin d → ℕ} (g : Family b L) (j : Index d)

def axisQ {l : ℕ} (δ : ℕ) : Choice b l → ℕ × ℕ → ℚ × ℚ → ℚ × ℚ
  | none, _, x => (x.1,0)
  | some _, k, x => (((k.1 : ℚ) - 1 + x.1) * δ, ((k.2 : ℚ) - 1 + x.2) * δ)

def paramQ (x : QV (d + d)) (i : Fin d) : ℚ × ℚ :=
  axisQ (gridWidth b d) (g i) (j i) (x (Fin.castAdd d i), x (Fin.natAdd d i))

theorem param_cast (x : QV (d + d)) (i : Fin d) :
    param g j (castVec x) i = (((paramQ g j x i).1 : ℝ), ((paramQ g j x i).2 : ℝ)) := by
  unfold param paramQ
  cases g i <;> simp [CellIntegral.axisParam, axisQ, castVec]

theorem param_affine (i : Fin d) :
    Aff (fun x => (param g j x i).1) ∧ Aff (fun x => (param g j x i).2) := by
  unfold param
  cases g i with
  | none => exact ⟨Aff.coord _, Aff.const 0⟩
  | some _ =>
    simp only [CellIntegral.axisParam]
    constructor
    · simpa only [mul_comm (gridWidth b d : ℝ)] using
        ((Aff.const ((j i).1 - (1 : ℝ))).add (Aff.coord (Fin.castAdd d i))).scale
          (gridWidth b d)
    · simpa only [mul_comm (gridWidth b d : ℝ)] using
        ((Aff.const ((j i).2 - (1 : ℝ))).add (Aff.coord (Fin.natAdd d i))).scale
          (gridWidth b d)

theorem damping_quad : Quad (fun x => PhaseIncrement.damping g (param g j x)) := by
  unfold PhaseIncrement.damping
  refine Quad.sum univ (fun i x => PhaseIncrement.penalty (g i) (param g j x i))
    (fun i => ?_)
  simp only [PhaseIncrement.penalty]
  by_cases h : (g i).isSome
  · simp only [h, if_true]
    have hg := (param_affine g j i).1.add (param_affine g j i).2
    simpa only [sq, div_eq_inv_mul] using (hg.mul hg).scale 3⁻¹
  · simp only [h]
    exact Quad.const 0

end Cells

/-! ## Degree of the exact exponent -/

section Degree

open DLog.PhaseIncrement (displacedEnergy increment exponent)

variable {A : Matrix (Fin m) (Fin n) ℝ} {L : Fin (m + n) → ℕ}
  {g : Family b L} (H : Frame.{0} A (castVec (widths g))) (j : Index (m+n))

theorem move_affine (i : Fin (m+n)) :
    Aff (fun x => move (g i) (param g j x i)) := by
  simpa only [move,neg_mul] using
    ((param_affine g j i).1.scale (-ContinuousWindow.displacement (g i)))

private theorem coord_rotate {f : Cube (m+n) → Fin m ⊕ Fin n → ℝ}
    (h : ∀ k, Aff (fun x => f x k)) (i : Fin (H.k + H.l)) :
    Aff (fun x => rotate H (f x) i) :=
  Aff.sum univ (fun k x => H.U i k * f x (H.order k))
    (fun k => (h (H.order k)).scale (H.U i k))

theorem shift_affine (i : Fin (H.k + H.l)) :
    Aff (fun x => shiftChange H (param g j x) i) := by
  refine coord_rotate H (f := fun x => translation m n g (param g j x)) (fun k => ?_) i
  cases k with
  | inl k => exact move_affine (g := g) j (Fin.castAdd n k)
  | inr k => exact Aff.const 0

theorem frequency_affine (i : Fin (H.k + H.l)) :
    Aff (fun x => frequencyChange H (param g j x) i) := by
  refine coord_rotate H (f := fun x => modulation m n g (param g j x)) (fun k => ?_) i
  cases k with
  | inl k => exact Aff.const 0
  | inr k => exact move_affine (g := g) j (Fin.natAdd m k)

theorem increment_quad (c : V n) (z : Z (m+n)) (q : H.Point) :
    Quad (fun x => increment H c z q (param g j x)) := by
  let X := primal H c (centers z g 0) q
  let Y := dualResidual H (centers z g 0) q
  let v := fun x => last H.k H.l (frequencyChange H (param g j x))
  let a := fun x => last H.k H.l (shiftChange H (param g j x))
  let u := fun x => first H.k H.l (shiftChange H (param g j x))
  have hv (i) : Aff (fun x => v x i) := frequency_affine H j (Fin.natAdd H.k i)
  have ha (i) : Aff (fun x => a x i) := shift_affine H j (Fin.natAdd H.k i)
  have hu (i) : Aff (fun x => u x i) := shift_affine H j (Fin.castAdd H.l i)
  exact ((Quad.dot (u := v) (v := fun _ => X) hv (fun i => Aff.const (X i))).add
    (Quad.dot (u := fun _ => Y) (v := u) (fun i => Aff.const (Y i)) hu)).add
      (Quad.dot (u := v) (v := a) hv ha)

theorem energy_quad (c : V n) (z : Z (m+n)) (q : H.Point) :
    Quad (fun x => displacedEnergy H c z q (param g j x)) := by
  let X := primal H c (centers z g 0) q
  let Y := dualResidual H (centers z g 0) q
  let a := fun x => X + last H.k H.l (shiftChange H (param g j x))
  let v := fun x => Y - first H.k H.l (frequencyChange H (param g j x))
  have ha (i) : Aff (fun x => a x i) :=
    (Aff.const (X i)).add (shift_affine H j (Fin.natAdd H.k i))
  have hv (i) : Aff (fun x => v x i) :=
    (Aff.const (Y i)).sub (frequency_affine H j (Fin.castAdd H.l i))
  exact (Quad.dot (u := a) (v := a) ha ha).add (Quad.dot (u := v) (v := v) hv hv)

theorem exponent_real_quad (c : V n) (z : Z (m+n)) (q : H.Point) :
    Quad (fun x => (exponent H c z q (param g j x)).re) := by
  simp only [PhaseIncrement.exponent_re]
  exact (energy_quad H j c z q).neg.sub (damping_quad g j)

theorem exponent_imag_quad (c : V n) (z : Z (m+n)) (q : H.Point) :
    Quad (fun x => (exponent H c z q (param g j x)).im) := by
  simp only [PhaseIncrement.exponent_im]
  exact (increment_quad H j c z q).scale 2

end Degree

/-! ## The coefficients on a given cell -/

noncomputable section

variable {L : Fin (m+n) → ℕ} (A : QCols m n) (g : Family b L)
  (H : Frame.{0} (castMatrix A) (castVec (widths g))) (c : QV n)
  (z : Z (m+n)) (q : H.Point) (j : Index (m+n))

/-- The values at rational parameters use the integer lattice coordinates
and rational shift, frequency, Gram and projection data. -/
def sample (x : QV ((m+n)+(m+n))) : GaussianRat :=
  PhaseIncrement.exponentQ A g H c z q
    (fun i => (paramQ g j x i).1) (fun i => (paramQ g j x i).2)

theorem sample_cast (hl : ∀ i, 0 < L i) (x : QV ((m+n)+(m+n))) :
    realize (sample A g H c z q j x) =
      PhaseIncrement.exponent H (castVec c) z q (param g j (castVec x)) :=
  PhaseIncrement.exponent_cast A g H c z q hl
    (fun i => congrArg Prod.fst (param_cast g j x i))
    (fun i => congrArg Prod.snd (param_cast g j x i))

def mat : Matrix (Fin ((m+n)+(m+n))) (Fin ((m+n)+(m+n))) GaussianRat :=
  matOf (sample A g H c z q j)

def linear : Fin ((m+n)+(m+n)) → GaussianRat :=
  linearOf (sample A g H c z q j)

def constant : GaussianRat := sample A g H c z q j 0

theorem symm : (mat A g H c z q j).IsSymm :=
  matOf_symm _

/-- Exactly the polynomial in the unscaled exponent, including the
signed phase increment and the Gaussian density of each fine axis. -/
theorem quadratic_eq (hl : ∀ i, 0 < L i) (x : Cube (m+n)) :
    IntegralError.quadratic realize (mat A g H c z q j) (linear A g H c z q j)
      (constant A g H c z q j) x =
      PhaseIncrement.exponent H (castVec c) z q (param g j x) :=
  reconstruct (sample A g H c z q j)
    (fun y => PhaseIncrement.exponent H (castVec c) z q (param g j y))
    (exponent_real_quad H j (castVec c) z q) (exponent_imag_quad H j (castVec c) z q)
    (sample_cast A g H c z q j hl) x

end

section Leaf

noncomputable section

variable {L : Fin (m+n) → ℕ} (A : QCols m n) (g : Family b L)
  (H : Frame.{0} (castMatrix A) (castVec (widths g))) (c : QV n)
  (z : Z (m+n)) (q : H.Point) (j : Index (m+n))

/-- Pack the polynomial with the separately evaluated constant multiplier
and the degree selected for integration. -/
def leaf (square phase : ℚ) (degree : ℕ) : IntegralError.Leaf :=
  ⟨(m+n)+(m+n), mat A g H c z q j, symm A g H c z q j,
    linear A g H c z q j, constant A g H c z q j, square, phase, degree⟩

theorem leaf_q (hl : ∀ i, 0 < L i) (square phase : ℚ) (degree : ℕ) (x : Cube (m+n)) :
    (leaf A g H c z q j square phase degree).q x =
      PhaseIncrement.exponent H (castVec c) z q (param g j x) :=
  quadratic_eq A g H c z q j hl x

/-- Specialization to the concrete frame selected by the rational basis
algorithm. It holds at every point in the cube and on its boundary. -/
theorem directFrame_q {L' : Fin (d+d) → ℕ} (A' : RationalGeometry.QMat d)
    (hl : ∀ i, 0 < L' i) (g' : Family b L') (c' : QV d) (z' : Z (d+d))
    (q' : (directFrame A' hl g').Point) (j' : Index (d+d))
    (square phase : ℚ) (degree : ℕ) (x : Cube (d+d)) :
    (leaf A' g' (directFrame A' hl g') c' z' q' j' square phase degree).q x =
      PhaseIncrement.exponent (directFrame A' hl g') (castVec c') z' q' (param g' j' x) :=
  leaf_q A' g' _ c' z' q' j' hl square phase degree x

end

end Leaf



/-! ## Validity of the rational data and the exact value they represent -/

noncomputable section

open MeasureTheory
open DLog.Precision (bits)
open DLog.CellIntegral (cells jacobian)
open DLog.ContinuousWindow (gridWidth gridWidth_spec)

/-- The displacement bound is pointwise on the closed cube. In particular
we may use it on lower-dimensional faces of the integration region. -/
theorem parameter_displacement {L : Fin d → ℕ} {g : Family b L} {j : Index d}
    (hd : 0 < d) (hj : j ∈ cells g) {x : Cube d} (hx : x ∈ Set.Icc 0 1) :
    ∑ i, (param g j x i).1 ^ 2 ≤ 1024 * (bits b d : ℝ) := by
  have hδ : 0 < (gridWidth b d : ℝ) := lt_of_lt_of_le zero_lt_one (gridWidth_spec b hd).1
  exact PhaseIncrement.displacement_bound hδ g (CellIntegral.param_mem hd hj hx)
    (CellIntegral.param_coarse j hx)

variable {L : Fin (m+n) → ℕ} (A : QCols m n) (g : Family b L)
  (H : Frame.{0} (castMatrix A) (castVec (widths g))) (c : QV n)
  (z : Z (m+n)) (q : H.Point) (j : Index (m+n))

theorem leaf_valid (hD : 0 < m+n) (hl : ∀ i, 0 < L i)
    (hq : q ∈ referenceBall H (castVec c) z) (hj : j ∈ cells g)
    {square : ℚ} (phase : ℚ) (hpos : 0 < square)
    (hmag : Real.sqrt (square : ℝ) ≤ 2^(10*bits b (m+n))) :
    (leaf A g H c z q j square phase (2^20*bits b (m+n))).Valid (bits b (m+n)) := by
  refine IntegralError.Leaf.valid_uniform hpos hmag ?_ ?_ rfl
  · intro x _
    rw [leaf_q A g H c z q j hl square phase (2^20*bits b (m+n)) x]
    exact PhaseIncrement.re_nonpos _ _ _ _ _
  · intro x hx
    rw [leaf_q A g H c z q j hl square phase (2^20*bits b (m+n)) x]
    exact PhaseIncrement.exponent_bound H (castVec c) z hl hq
      (lt_of_lt_of_le zero_lt_one (gridWidth_spec b hD).1)
      (CellIntegral.param_mem hD hj hx) (parameter_displacement hD hj hx)


/-- One integral with all of its coefficients and the common Taylor degree. -/
def data : IntegralError.Leaf :=
  leaf A g H c z q j (LeafCoefficient.square A g H)
    (LeafCoefficient.phase A g H c z q) (2^20*bits b (m+n))

theorem data_valid {B : ℕ} (hD : 0 < m+n) (hl : ∀ i, 0 < L i)
    (hd : m+n ≤ 2*b) (hv : ∏ i, L i ≤ 2 ^ (2*b))
    (hB : 1 ≤ B) (hmax : ∀ i, L i ≤ B) (hbudget : B ^ (m+n) ≤ 2 ^ (4*b))
    (ha : ∀ i k, |castMatrix A i k| ≤ 1) (hq : q ∈ referenceBall H (castVec c) z)
    (hj : j ∈ cells g) : (data A g H c z q j).Valid (bits b (m+n)) :=
  leaf_valid A g H c z q j hD hl hq hj _ (LeafCoefficient.square_pos A g H hD hl)
    (LeafCoefficient.magnitude A g H hD hl hd hv hB hmax hbudget ha)

/-- The integral value encoded in the leaf includes the change of
variables on the cell and all window signs. -/
theorem data_exact (hl : ∀ i, 0 < L i) :
    (data A g H c z q j).exact =
    ((WindowTheta.det m n (castVec (widths g)) : ℂ) * (H.volume : ℂ)⁻¹) *
      (jacobian g : ℂ) *
      (∫ x in Set.Icc 0 1, weightedTerm H (castVec c) z q (param g j x)) := by
  rw [LeafCoefficient.integral_eq A g H c z hl q j]
  have h : (data A g H c z q j).q =
      (fun x : Cube (m+n) => PhaseIncrement.exponent H (castVec c) z q (param g j x)) :=
    funext (leaf_q A g H c z q j hl _ _ _)
  rw [IntegralError.Leaf.exact, h]
  rfl

end

end DLog.RationalQuadratic
