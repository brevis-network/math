import DLog.LinearShellTasks
import DLog.RationalProducts
import DLog.ExpansionPrecision
import DLog.ProductStream

/-!
# Linear shell samples from a finite family of rational lattices

Only the inner box is expanded. The outer Gaussian has zero center and
reciprocal width equal to the current rational rate. Each product thus
asks for one theta value with rational basis, shift and frequency.
-/

namespace DLog.LinearShellTheta

open Finset LinearShell BallInterpolation
open BallPhase (Task)

def depth (b : ℕ) : ℕ := Nat.clog 2 (b + 1)

abbrev Product (T : Task) (b : ℕ) := Box.ProductIndex T.d (depth b)

variable {T : Task} {b : ℕ}

def widths (T : Task) (r : ℚ) (p : Product T b) : Fin (T.k + T.d) → ℚ :=
  Fin.append (fun _ : Fin T.k => r⁻¹) (RationalProducts.width T.L p)

def centers (T : Task) (b : ℕ) (p : Product T b) : Fin (T.k + T.d) → ℚ :=
  Fin.append (fun _ : Fin T.k => 0) (RationalProducts.center b T.z T.L p)

def basis (T : Task) (r : ℚ) (p : Product T b) :=
  RationalProducts.basis T.A (widths T r p)

def translation (T : Task) (b : ℕ) (r : ℚ) (p : Product T b) :=
  RationalProducts.shift T.c (widths T r p) (centers T b p)

def modulation (T : Task) (b : ℕ) (r : ℚ) (p : Product T b) :=
  RationalProducts.frequency T.k T.d (widths T r p) (centers T b p)

/-- The signed coefficient includes the product of inner widths. -/
def factor (T : Task) (b : ℕ) (p : Product T b) : ℚ :=
  RationalProducts.coeff b p * ∏ j, RationalProducts.width T.L p j

noncomputable section

def component (T : Task) (b : ℕ) (r : ℚ) (p : Product T b) : ℂ :=
  Poisson.theta ((basis T r p).map (Rat.cast : ℚ → ℝ))
    (fun i => (translation T b r p i : ℝ)) (fun i => (modulation T b r p i : ℝ))

theorem widths_cast (T : Task) (r : ℚ) (p : Product T b) :
    (fun i => (widths T r p i : ℝ)) =
      Fin.append (fun _ : Fin T.k => (r : ℝ)⁻¹) (Box.width T.L p) := by
  funext i
  cases i using Fin.addCases with
  | left i => simp [widths]
  | right j =>
    simp only [widths, Fin.append_right]
    exact congrFun (RationalProducts.cast_width T.L p) j

theorem centers_cast (T : Task) (b : ℕ) (p : Product T b) :
    (fun i => (centers T b p i : ℝ)) =
      Fin.append (fun _ : Fin T.k => (0 : ℝ)) (Box.center b T.z T.L p) := by
  funext i
  cases i using Fin.addCases with
  | left i => simp [centers]
  | right j =>
    simp only [centers, Fin.append_right]
    exact congrFun (RationalProducts.cast_center b T.z T.L p) j

theorem factor_cast (T : Task) (b : ℕ) (p : Product T b) :
    (factor T b p : ℂ) = Box.coeff b p * ((∏ j, Box.width T.L p j : ℝ) : ℂ) := by
  rw [factor, Rat.cast_mul, RationalProducts.cast_coeff, ← Complex.ofReal_ratCast,
    Rat.cast_prod, RationalProducts.cast_width]

theorem component_eq (T : Task) (b : ℕ) (r : ℚ) (p : Product T b) :
    component T b r p =
      WindowTheta.value (T.A.map (Rat.cast : ℚ → ℝ)) (fun j => (T.c j : ℝ))
        (Fin.append (fun _ : Fin T.k => (r : ℝ)⁻¹) (Box.width T.L p))
        (Fin.append (fun _ : Fin T.k => 0) (Box.center b T.z T.L p)) := by
  rw [component, basis, translation, modulation, RationalProducts.cast_basis,
    RationalProducts.cast_shift, RationalProducts.cast_frequency, widths_cast, centers_cast]
  rfl

def source (T : Task) (b : ℕ) (i : Index T.N) (p : Product T b) (x : Fin T.k → ℤ) : ℂ :=
  Box.joint T.z T.L (taskPhase T x) b p * (gaussianAt T.N b i x : ℂ)

/-- First Poisson transformation for one product, including absolute
convergence of the outer sum over integer vectors. -/
theorem source_eq (h : Plan T b) (i : Index T.N) (p : Product T b) :
    Summable (source T b i p) ∧
      (∑' x, source T b i p x) =
        ((∏ j, Box.width T.L p j : ℝ) : ℂ) * component T b (rate T.N b i) p := by
  let W := Fin.append (fun _ : Fin T.k => (sigma T.N b i)⁻¹) (Box.width T.L p)
  let a := Fin.append (fun _ : Fin T.k => (0 : ℝ)) (Box.center b T.z T.L p)
  let A := T.A.map (Rat.cast : ℚ → ℝ)
  let c := fun j => (T.c j : ℝ)
  have hW (j) : 0 < W j := by
    cases j using Fin.addCases with
    | left j =>
      simp only [W, Fin.append_left]
      exact inv_pos.mpr ((zero_lt_one.trans_le (start_one b)).trans_le (start_le_sigma b i))
    | right j => simpa only [W, Fin.append_right] using Box.width_pos T.L h.lengths p j
  obtain ⟨hs, _, he⟩ := WindowTheta.block_theta A c W a hW
  have hinner (x : Fin T.k → ℤ) :
      (∑' y, Box.blockTerm W a (WindowTheta.phase A c) (x, y)) = source T b i p x := by
    rw [source, Box.joint, ← tsum_mul_right]
    apply tsum_congr
    intro y
    simp only [Box.blockTerm, Box.gaussian, Function.comp_apply, W, a,
      Fin.append_left, Fin.append_right, gaussianAt, Poisson.sample_eq_product,
      Pi.zero_apply, taskPhase, A, c]
    ring
  have hsum := hs.of_norm.prod
  rw [hs.of_norm.tsum_prod] at he
  simp_rw [hinner] at hsum he
  refine ⟨hsum, he.trans ?_⟩
  rw [component_eq, WindowTheta.det, Matrix.det_diagonal]
  simp only [W, Function.comp_apply, Fin.append_right]
  rfl

/-- Exact series value for a single Gaussian sampling rate. -/
def sample (T : Task) (b : ℕ) (i : Index T.N) : ℂ :=
  ∑' x, windowValue b T.z T.L (taskPhase T) x * (gaussianAt T.N b i x : ℂ)

theorem sample_eq (h : Plan T b) (i : Index T.N) :
    sample T b i = ∑ p ∈ Box.products b (depth b) T.L,
      (factor T b p : ℂ) * component T b (rate T.N b i) p := by
  have he (x : Fin T.k → ℤ) :
      windowValue b T.z T.L (taskPhase T) x * (gaussianAt T.N b i x : ℂ) =
      ∑ p ∈ Box.products b (depth b) T.L, Box.coeff b p * source T b i p x := by
    rw [windowValue, Box.phase_weight_eq b _ T.z T.L h.lengths (taskPhase T x)
      (fun y => (WindowTheta.phase_norm _ _ _).le), sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have hs (p : Product T b) (_ : p ∈ Box.products b (depth b) T.L) :
      Summable (fun x => Box.coeff b p * source T b i p x) := (source_eq h i p).1.mul_left _
  rw [sample, tsum_congr he, Summable.tsum_finsetSum hs]
  refine sum_congr rfl fun p _ => ?_
  rw [tsum_mul_left, (source_eq h i p).2, factor_cast, mul_assoc]


theorem factor_bound (h : Plan T b) {p : Product T b} (hp : p ∈ Box.products b (depth b) T.L) :
    ‖(factor T b p : ℂ)‖ ≤ 2 ^ (2 * b) := by
  have hc : 0 < (IntegerBall.ball T.k T.N).card :=
    card_pos.mpr ⟨0, by simp [IntegerBall.normSq]⟩
  have hv : ∏ j, T.L j ≤ 2 ^ (2 * b) :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      ((Nat.le_mul_of_pos_right _ hc).trans h.volume)
  have hw := Box.width_pos T.L h.lengths p
  rw [factor_cast, norm_mul, Complex.norm_of_nonneg (prod_nonneg fun i _ => (hw i).le)]
  refine (mul_le_of_le_one_left (prod_nonneg fun i _ => (hw i).le)
    (Box.coeff_le_one h.bits p)).trans ?_
  refine (prod_le_prod (s := univ) (fun i _ => (hw i).le)
    (fun i _ => (Box.width_bounds h.bits h.lengths hp i).2)).trans ?_
  exact_mod_cast hv

theorem factor_mass (h : Plan T b) :
    ∑ p ∈ Box.products b (depth b) T.L, ‖(factor T b p : ℂ)‖ ≤
      2 ^ (5 * Precision.bits b T.d) := by
  have hc := (Box.products_card_le h.bits (depth b) T.L h.length_bound).trans
    (Precision.expansion_bound b T.d)
  refine (sum_le_card_nsmul _ _ _ (fun _ hp => factor_bound h hp)).trans ?_
  rw [nsmul_eq_mul]
  have he : ((Box.products b (depth b) T.L).card : ℝ) ≤ 2 ^ (3 * Precision.bits b T.d) :=
    by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2 : ℝ) ^ (2 * b))).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := Precision.base_le_bits b T.d; omega)

end

/-! ## A common denominator for the streamed products -/

/-- The exponent includes the coefficient and all widths contributing to
the determinant. -/
def factorBits (T : Task) (b : ℕ) : ℕ :=
  5 * (64 * b + T.d * Box.basePrecision b) + T.d * (65 * b + 1)

/-- The argument of `round` is an integer on every retained product. -/
def factorNumerator (T : Task) (b : ℕ) (p : Product T b) : ℤ :=
  round (factor T b p * (2 : ℚ) ^ factorBits T b)

theorem factor_dyadic (h : Plan T b) {p : Product T b} (hp : p ∈ Box.products b (depth b) T.L) :
    ∃ (a : ℤ) (e : ℕ), e ≤ factorBits T b ∧ (factor T b p : ℂ) = (a : ℂ) / 2 ^ e := by
  obtain ⟨u, e, hc, he, _⟩ := Box.coeff_dyadic h.bits hp
  choose v r hv hr _ using fun j => Box.width_dyadic h.bits h.length_bound hp j
  have hsum : ∑ j, r j ≤ T.d * (65 * b + 1) := by
    simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_card_nsmul univ r _ (fun i _ => hr i)
  refine ⟨u * ((∏ j, v j : ℕ) : ℤ), e + ∑ j, r j, Nat.add_le_add he hsum, ?_⟩
  rw [factor_cast, hc, Int.cast_mul, Int.cast_natCast]
  simp only [hv, prod_div_distrib, prod_pow_eq_pow_sum, Complex.ofReal_div,
    Complex.ofReal_prod, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Nat.cast_prod, pow_add, div_mul_div_comm]

theorem factorNumerator_eq (h : Plan T b) {p : Product T b} (hp : p ∈ Box.products b (depth b) T.L) :
    (factorNumerator T b p : ℂ) / 2 ^ factorBits T b = (factor T b p : ℂ) := by
  obtain ⟨u, e, he, hu⟩ := factor_dyadic h hp
  have hi : factor T b p * (2 : ℚ) ^ factorBits T b =
      ((u * 2 ^ (factorBits T b - e) : ℤ) : ℚ) := by
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, hu, Rat.cast_intCast, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat]
    conv_lhs => rhs; rw [← Nat.add_sub_of_le he, pow_add]
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]
  have hr : (factorNumerator T b p : ℚ) = factor T b p * 2 ^ factorBits T b := by
    rw [factorNumerator, hi, round_intCast]
  have hrc := congrArg (Rat.cast : ℚ → ℂ) hr
  rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at hrc
  rw [hrc, mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))]


/-! ## Sampling from individual theta approximations -/

/-- A theta evaluator on rational bases. For precision `s`, its integer
outputs have common denominator `2^s`. -/
abbrev Evaluator := ∀ (k d : ℕ),
  Matrix (Fin k ⊕ Fin d) (Fin k ⊕ Fin d) ℚ →
  (Fin k ⊕ Fin d → ℚ) → (Fin k ⊕ Fin d → ℚ) → ℕ → ℤ × ℤ

def work (T : Task) (b t : ℕ) : ℕ := t + 8 * Precision.bits b T.d + 8

def call (E : Evaluator) (T : Task) (b : ℕ) (r : ℚ) (t : ℕ) (p : Product T b) : ℤ × ℤ :=
  E T.k T.d (basis T r p) (translation T b r p) (modulation T b r p) (work T b t)

def numerators (E : Evaluator) (T : Task) (b : ℕ) (r : ℚ) (t : ℕ) : ℤ × ℤ :=
  ProductStream.sum b (depth b) T.L fun p =>
    let a := factorNumerator T b p
    let v := call E T b r t p
    (a * v.1, a * v.2)

def dropBits (T : Task) (b : ℕ) : ℕ := factorBits T b + 8 * Precision.bits b T.d + 4

def sampleOutput (E : Evaluator) (T : Task) (b : ℕ) (r : ℚ) (t : ℕ) : ℤ × ℤ :=
  let v := numerators E T b r t
  (roundedShift v.1 (dropBits T b), roundedShift v.2 (dropBits T b))

def sampler (E : Evaluator) : LinearShell.Sampler :=
  fun T r t => sampleOutput E T (planBits T) r t

private theorem decodePair_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) (t : ℕ) :
    decodePair t (∑ i ∈ s, f i) = ∑ i ∈ s, decodePair t (f i) := by
  apply Complex.ext <;> simp only [decodePair, decode, Complex.re_sum, Complex.im_sum,
    Prod.fst_sum, Prod.snd_sum, Int.cast_sum, sum_div]

private theorem decodePair_mul (a : ℤ) (v : ℤ × ℤ) (s t : ℕ) :
    decodePair (s + t) (a * v.1, a * v.2) =
      ((a : ℂ) / 2 ^ s) * decodePair t v := by
  have he : (a : ℂ) / 2 ^ s = (decode s a : ℂ) := by
    simp [decode]
  rw [he]
  apply Complex.ext <;> simp only [decodePair, decode, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, Int.cast_mul,
    pow_add, div_mul_div_comm]

theorem numerators_eq (E : Evaluator) (h : Plan T b) (r : ℚ) (t : ℕ) :
    decodePair (factorBits T b + work T b t) (numerators E T b r t) =
      ∑ p ∈ Box.products b (depth b) T.L,
        (factor T b p : ℂ) * decodePair (work T b t) (call E T b r t p) := by
  rw [numerators, ProductStream.sum_eq, RationalProducts.products_eq, decodePair_sum]
  refine sum_congr rfl fun p hp => ?_
  dsimp only
  rw [decodePair_mul, factorNumerator_eq h hp]

theorem sample_rounding_error (E : Evaluator) (T : Task) (b : ℕ) (r : ℚ) (t : ℕ) :
    ‖decodePair (t + 4) (sampleOutput E T b r t) -
      decodePair (factorBits T b + work T b t) (numerators E T b r t)‖ ≤ eps (t + 1) := by
  have he : factorBits T b + work T b t = dropBits T b + (t + 4) := by
    unfold work dropBits
    omega
  rw [he]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  refine (add_le_add
    (decode_shift_error (numerators E T b r t).1 (dropBits T b) (t + 4))
    (decode_shift_error (numerators E T b r t).2 (dropBits T b) (t + 4))).trans ?_
  rw [← two_mul]
  simpa only [pow_one] using scale_eps (by omega : 1 + (t + 1) ≤ t + 4)

/-- The error promise is restricted to the actual rational lattices of this
sample. An error of one output unit in each real component suffices. -/
def AccurateAt (E : Evaluator) (T : Task) (b : ℕ) (i : Index T.N) : Prop :=
  ∀ p ∈ Box.products b (depth b) T.L,
    ‖decodePair (work T b (precision T.N b))
        (call E T b (rate T.N b i) (precision T.N b) p) -
      component T b (rate T.N b i) p‖ ≤ 2 * eps (work T b (precision T.N b))

theorem weighted_error {E : Evaluator} (h : Plan T b) {i : Index T.N} (hE : AccurateAt E T b i) :
    ‖decodePair (factorBits T b + work T b (precision T.N b))
        (numerators E T b (rate T.N b i) (precision T.N b)) - sample T b i‖ ≤
      eps (precision T.N b + 1) := by
  rw [numerators_eq E h, sample_eq h, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hlim := mul_le_mul_of_nonneg_right (factor_mass h)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (eps_pos (work T b (precision T.N b))).le)
  refine le_trans ?_ (hlim.trans ?_)
  · rw [sum_mul]
    refine sum_le_sum fun p hp => ?_
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hE p hp) (norm_nonneg _)
  · rw [← mul_assoc, ← pow_succ]
    unfold work
    exact scale_eps (by omega)

theorem sample_error {E : Evaluator} (h : Plan T b) {i : Index T.N} (hE : AccurateAt E T b i) :
    ‖decodePair (sampleBits T.N b) (sampleOutput E T b (rate T.N b i) (precision T.N b)) -
      sample T b i‖ ≤ eps (precision T.N b) := by
  have h₁ := sample_rounding_error E T b (rate T.N b i) (precision T.N b)
  have h₂ := weighted_error h hE
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [eps_succ]
  ring

theorem sampleSpec {E : Evaluator} (h : Plan T b) (hE : ∀ i, AccurateAt E T b i) :
    SampleSpec T b (fun i => sampleOutput E T b (rate T.N b i) (precision T.N b)) :=
  fun i => sample_error h (hE i)

def Accurate (E : Evaluator) : Prop :=
  ∀ T : Task, T.Valid → ∀ i, AccurateAt E T (planBits T) i

theorem sampler_certified {E : Evaluator} (hE : Accurate E) : Certified (sampler E) :=
  fun T h => sampleSpec (plan_of_valid h) (hE T h)

/-- Both the positive frequency evaluation and interpolation are supplied
by integer arithmetic once the rational theta evaluator is given. -/
theorem solve_correct {p d : ℕ} [Fact p.Prime] {g h : (ZMod p)ˣ}
    {E : Evaluator} (hd : 0 < d) (hE : Accurate E) :
    match BallFourier.solve g h d (LinearShell.evaluator (sampler E)) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  LinearShell.solve_correct hd (sampler_certified hE)


/-- The basis passed to a component evaluator has positive rational
determinant for every retained choice of indices. -/
theorem basis_det_pos (h : Plan T b) (i : Index T.N) (p : Product T b) :
    0 < (basis T (rate T.N b i) p).det := by
  apply RationalProducts.basis_det_pos
  intro j
  cases j using Fin.addCases with
  | left j =>
    have hs : 0 < rate T.N b i := by
      have := start_pos b
      unfold rate
      positivity
    simpa only [widths, Fin.append_left] using inv_pos.mpr hs
  | right j => simpa only [widths, Fin.append_right] using RationalProducts.width_pos T.L h.lengths p j

/-- A sufficient, implementation-independent accuracy contract for a
rational theta routine. It can be weakened to `Accurate` for the actual
lattice calls. -/
def ThetaSpec (E : Evaluator) : Prop :=
  ∀ (k d : ℕ) (F : Matrix (Fin k ⊕ Fin d) (Fin k ⊕ Fin d) ℚ)
    (δ ξ : Fin k ⊕ Fin d → ℚ) (s : ℕ), 0 < F.det →
      ‖decodePair s (E k d F δ ξ s) - Poisson.theta (F.map (Rat.cast : ℚ → ℝ))
        (fun i => (δ i : ℝ)) (fun i => (ξ i : ℝ))‖ ≤ 2 * eps s

theorem accurate_of_thetaSpec {E : Evaluator} (hE : ThetaSpec E) : Accurate E := by
  intro T h i p _
  exact hE _ _ (basis T _ p) (translation T _ _ p) (modulation T _ _ p) _
    (basis_det_pos (plan_of_valid h) i p)

theorem solveBall_correct {p : ℕ} [Fact p.Prime] {g h : (ZMod p)ˣ}
    {E : Evaluator} (hE : Accurate E) :
    match BallFourier.solveBall g h (LinearShell.evaluator (sampler E)) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  solve_correct (BallFourier.ball_digits_pos p) hE

theorem solvePair_correct {p : ℕ} [Fact p.Prime] {g h : (ZMod p)ˣ}
    {E : Evaluator} (hE : Accurate E) :
    match BallFourier.solvePair g h (LinearShell.evaluator (sampler E)) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  solve_correct (BallFourier.pair_digits_pos p) hE

end DLog.LinearShellTheta
