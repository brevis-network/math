import Mathlib
import DLog.Gaussian

/-!
# Modulated Gaussian sums and the first Poisson transformation

The Fourier sign convention is `e (-ξ * x)`. The positive sign of the dual
translation phase is therefore essential. All lattice sums below converge
absolutely, including the joint sum in the two blocks of coordinates.
-/

noncomputable section

namespace DLog.Poisson

open Real

/-- The additive character with period one. -/
def e (x : ℝ) : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I * (x : ℂ))

/-- The standard Gaussian, viewed as a complex-valued function. -/
def g (x : ℝ) : ℂ := (exp (-π * x ^ 2) : ℂ)

@[simp] theorem e_zero : e 0 = 1 := by simp [e]

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

@[simp] theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp [e, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

@[simp] theorem norm_g (x : ℝ) : ‖g x‖ = exp (-π * x ^ 2) := by
  rw [g, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]

private theorem scale_G {s : ℝ} (hs : 0 < s) (c x : ℝ) :
    exp (-π * (s * x + c) ^ 2) = Gaussian.G s⁻¹ (-c / s) x := by
  rw [Gaussian.G]
  congr 1
  field_simp
  ring

/-- The real majorant of a modulated Gaussian on an affine grid. -/
theorem summable_g {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Summable (fun z : ℤ => exp (-π * (s * z + c) ^ 2)) := by
  simp_rw [scale_G hs]
  exact Gaussian.G_summable (inv_pos.mpr hs) _

/-- Uniform in the translate, for every positive spacing. -/
theorem mass_g {s : ℝ} (hs : 0 < s) (c : ℝ) :
    (∑' z : ℤ, exp (-π * (s * z + c) ^ 2)) ≤ 1 + s⁻¹ := by
  simp_rw [scale_G hs]
  exact Gaussian.G_mass (inv_pos.mpr hs) _

theorem summable_one {s : ℝ} (hs : 0 < s) (c ν : ℝ) :
    Summable (fun z : ℤ => g (s * z + c) * e (ν * (s * z + c))) := by
  apply Summable.of_norm
  simpa only [norm_mul, norm_g, norm_e, mul_one] using summable_g hs c

theorem summable_dual {s : ℝ} (hs : 0 < s) (c ν : ℝ) :
    Summable (fun w : ℤ => g (w / s - ν) * e (w / s * c)) := by
  apply Summable.of_norm
  simp only [norm_mul, norm_g, norm_e, mul_one, div_eq_inv_mul, sub_eq_add_neg]
  exact summable_g (inv_pos.mpr hs) (-ν)

/-- Poisson summation with arbitrary real shift and modulation.
The spacing is `s`, so the dual spacing and prefactor are both `1/s`. -/
theorem poisson_one {s : ℝ} (hs : 0 < s) (c ν : ℝ) :
    (∑' z : ℤ, g (s * z + c) * e (ν * (s * z + c))) =
      (s : ℂ)⁻¹ * (∑' w : ℤ, g (w / s - ν) * e (w / s * c)) := by
  have ha : 0 < (↑(s ^ 2) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hroot : (↑(s ^ 2) : ℂ) ^ (1 / 2 : ℂ) = s := by
    simpa only [sqrt_eq_rpow, Complex.ofReal_cpow (sq_nonneg s), Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] using
      congrArg Complex.ofReal (sqrt_sq hs.le)
  let b : ℂ := s * (Complex.I * ν - c)
  let C : ℂ := -(π : ℂ) * c ^ 2 + 2 * π * Complex.I * ν * c
  have hleft (z : ℤ) : g (s * z + c) * e (ν * (s * z + c)) =
      Complex.exp C * Complex.exp (-π * (↑(s ^ 2) : ℂ) * z ^ 2 + 2 * π * b * z) := by
    rw [g, e, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold b C
    push_cast
    ring
  have hright (w : ℤ) : g (w / s - ν) * e (w / s * c) =
      Complex.exp C * Complex.exp (-π / (↑(s ^ 2) : ℂ) * (w + Complex.I * b) ^ 2) := by
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hb : Complex.I * b = -s * (ν : ℂ) - Complex.I * s * c := by
      unfold b
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [g, e, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, hb]
    congr 1
    unfold C
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hleft, hright, tsum_mul_left, Complex.tsum_exp_neg_quadratic ha, hroot, one_div]
  ring

/-- In the width convention of the first transformation, the modulation is
applied to the integer sample itself. -/
theorem poisson_width {t : ℝ} (ht : 0 < t) (b v : ℝ) :
    (∑' y : ℤ, g ((y - b) / t) * e (v * y)) =
      (t : ℂ) * (∑' k : ℤ, g (t * (k - v)) * e ((v - k) * b)) := by
  have h := congrArg (fun z : ℂ => z * e (v * b))
    (poisson_one (inv_pos.mpr ht) (-b / t) (t * v))
  have h₁ (y : ℤ) : t⁻¹ * y + -b / t = (y - b) / t := by ring
  have h₂ (y : ℤ) : t * (v * ((y - b) / t)) + v * b = v * y := by field_simp; ring
  have h₃ (k : ℤ) : k / t⁻¹ - t * v = t * (k - v) := by rw [div_inv_eq_mul]; ring
  have h₄ (k : ℤ) : k / t⁻¹ * (-b / t) + v * b = (v - k) * b := by
    rw [div_inv_eq_mul]
    field_simp
    ring
  rw [← tsum_mul_right, mul_assoc, ← tsum_mul_right, Complex.ofReal_inv, inv_inv] at h
  simpa only [mul_assoc, ← e_add, h₁, h₂, h₃, h₄] using h

section Product

variable {d : ℕ}

/-- Absolute convergence and factorization on the full Cartesian product.
The induction starts with the unique point in dimension zero. -/
theorem hasSum_product {𝕜 : Type*} [RCLike 𝕜] (f : Fin d → ℤ → 𝕜)
    (hf : ∀ i, Summable (f i)) :
    HasSum (fun x : Fin d → ℤ => ∏ i, f i (x i)) (∏ i, ∑' z, f i z) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have htail := ih (fun i => f i.succ) (fun i => hf i.succ)
    have h := (hf 0).hasSum.mul htail ((hf 0).norm.mul_norm htail.summable.norm).of_norm
    apply (Fin.consEquiv (n := d) (fun _ => ℤ)).hasSum_iff.mp
    unfold Function.comp
    simpa only [Fin.prod_univ_succ, Fin.consEquiv_apply,
      Fin.cons_zero, Fin.cons_succ] using h

/-- The exponent uses the squared Euclidean length of the vector `u`. -/
def gauss (u : Fin d → ℝ) : ℝ := exp (-π * ∑ i, (u i) ^ 2)

theorem gauss_pos (u : Fin d → ℝ) : 0 < gauss u := exp_pos _

theorem gauss_eq_prod (u : Fin d → ℝ) :
    gauss u = ∏ i, exp (-π * (u i) ^ 2) := by
  rw [gauss, Finset.mul_sum, Real.exp_sum]

theorem product_character (u v : Fin d → ℝ) :
    (∏ i, g (u i) * e (v i)) = (gauss u : ℂ) * e (∑ i, v i) := by
  rw [Finset.prod_mul_distrib, gauss_eq_prod, Complex.ofReal_prod]
  simp only [g, e, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

/-- The Gaussian of widths `T` centered at `b`, restricted to the integer lattice. -/
def sample (T b : Fin d → ℝ) (y : Fin d → ℤ) : ℝ :=
  gauss (fun i => (y i - b i) / T i)

theorem sample_pos (T b : Fin d → ℝ) (y : Fin d → ℤ) : 0 < sample T b y := gauss_pos _

theorem sample_eq_product (T b : Fin d → ℝ) (y : Fin d → ℤ) :
    sample T b y = ∏ i, Gaussian.G (T i) (b i) (y i) := by
  simp only [sample, gauss_eq_prod, Gaussian.G, div_pow, mul_div_assoc]

theorem hasSum_sample {T : Fin d → ℝ} (hT : ∀ i, 0 < T i) (b : Fin d → ℝ) :
    HasSum (sample T b) (∏ i, ∑' z : ℤ, Gaussian.G (T i) (b i) z) := by
  rw [funext (sample_eq_product T b)]
  exact hasSum_product (fun i (z : ℤ) => Gaussian.G (T i) (b i) z)
    (fun i => Gaussian.G_summable (hT i) _)

theorem mass_sample {T : Fin d → ℝ} (hT : ∀ i, 0 < T i) (b : Fin d → ℝ) :
    (∑' y, sample T b y) ≤ ∏ i, (1 + T i) := by
  rw [(hasSum_sample hT b).tsum_eq]
  exact Finset.prod_le_prod (fun _ _ => tsum_nonneg fun _ => (Gaussian.G_pos _ _ _).le)
    (fun i _ => Gaussian.G_mass (hT i) _)

/-- A fixed modulation vector. The determinant factor is the product of widths. -/
theorem poisson_diagonal {T : Fin d → ℝ} (hT : ∀ i, 0 < T i) (b v : Fin d → ℝ) :
    (∑' y : Fin d → ℤ, (sample T b y : ℂ) * e (∑ i, v i * y i)) =
      ((∏ i, T i : ℝ) : ℂ) *
        (∑' k : Fin d → ℤ, (sample T⁻¹ v k : ℂ) * e (∑ i, (v i - k i) * b i)) := by
  let f (i : Fin d) (y : ℤ) := g ((y - b i) / T i) * e (v i * y)
  let h (i : Fin d) (k : ℤ) := g (T i * (k - v i)) * e ((v i - k) * b i)
  have hf (i : Fin d) : Summable (f i) := by
    apply Summable.of_norm
    simpa only [f, norm_mul, norm_e, norm_g, mul_one, Gaussian.G, div_pow, mul_div_assoc]
      using Gaussian.G_summable (hT i) (b i)
  have hh (i : Fin d) : Summable (h i) := by
    apply Summable.of_norm
    simp only [h, norm_mul, norm_e, norm_g, mul_one, sub_eq_add_neg, mul_add, mul_neg]
    exact summable_g (hT i) (-(T i * v i))
  have h₁ (y : Fin d → ℤ) : ∏ i, f i (y i) = (sample T b y : ℂ) * e (∑ i, v i * y i) :=
    product_character (fun i => (y i - b i) / T i) (fun i => v i * y i)
  have h₂ (k : Fin d → ℤ) : ∏ i, h i (k i) =
      (sample T⁻¹ v k : ℂ) * e (∑ i, (v i - k i) * b i) := by
    have he (i : Fin d) : ((k i : ℝ) - v i) / T⁻¹ i = T i * (k i - v i) := by
      rw [Pi.inv_apply, div_inv_eq_mul, mul_comm]
    simp only [sample, he]
    exact product_character (fun i => T i * (k i - v i)) (fun i => (v i - k i) * b i)
  have hp (i : Fin d) : (∑' y, f i y) = (T i : ℂ) * ∑' k, h i k :=
    poisson_width (hT i) (b i) (v i)
  simp_rw [← h₁, ← h₂, (hasSum_product f hf).tsum_eq, (hasSum_product h hh).tsum_eq,
    hp, Finset.prod_mul_distrib, Complex.ofReal_prod]

end Product

section Joint

variable {m d : ℕ}

/-- Joint sum of two Gaussian blocks with arbitrary shift in the second block.
The phase is allowed to depend on both blocks. -/
def term (S : Fin m → ℝ) (T : Fin d → ℝ) (a : Fin m → ℝ)
    (b : (Fin m → ℤ) → Fin d → ℝ) (φ : (Fin m → ℤ) → (Fin d → ℤ) → ℝ)
    (p : (Fin m → ℤ) × (Fin d → ℤ)) : ℂ :=
  (sample S a p.1 : ℂ) * ((sample T (b p.1) p.2 : ℂ) * e (φ p.1 p.2))

theorem norm_term (S : Fin m → ℝ) (T : Fin d → ℝ) (a : Fin m → ℝ)
    (b : (Fin m → ℤ) → Fin d → ℝ) (φ : (Fin m → ℤ) → (Fin d → ℤ) → ℝ)
    (p : (Fin m → ℤ) × (Fin d → ℤ)) :
    ‖term S T a b φ p‖ = sample S a p.1 * sample T (b p.1) p.2 := by
  simp only [term, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sample, abs_of_pos (gauss_pos _)]

/-- Absolute convergence and a uniform bound, independent of centers and phases.
This allows the second center to move with the first lattice point. -/
theorem joint_mass {S : Fin m → ℝ} {T : Fin d → ℝ} (hS : ∀ i, 0 < S i)
    (hT : ∀ i, 0 < T i) (a : Fin m → ℝ) (b : (Fin m → ℤ) → Fin d → ℝ)
    (φ : (Fin m → ℤ) → (Fin d → ℤ) → ℝ) :
    Summable (fun p => ‖term S T a b φ p‖) ∧
      (∑' p, ‖term S T a b φ p‖) ≤ (∏ i, (1 + S i)) * ∏ i, (1 + T i) := by
  simp_rw [norm_term]
  let f := fun x : Fin m → ℤ => sample S a x * ∑' y, sample T (b x) y
  have hf (x : Fin m → ℤ) : f x ≤ sample S a x * ∏ i, (1 + T i) :=
    mul_le_mul_of_nonneg_left (mass_sample hT (b x)) (sample_pos _ _ _).le
  have hmajor := (hasSum_sample hS a).summable.mul_right (∏ i, (1 + T i))
  have hsum : Summable f := hmajor.of_nonneg_of_le
    (fun x => mul_nonneg (sample_pos _ _ _).le (tsum_nonneg fun _ => (sample_pos _ _ _).le)) hf
  have hjoint : Summable (fun p : (Fin m → ℤ) × (Fin d → ℤ) =>
      sample S a p.1 * sample T (b p.1) p.2) := by
    refine (summable_prod_of_nonneg ?_).mpr ?_
    · exact fun _ => mul_nonneg (sample_pos _ _ _).le (sample_pos _ _ _).le
    refine ⟨fun x => (hasSum_sample hT (b x)).summable.mul_left (sample S a x), ?_⟩
    simp_rw [tsum_mul_left]
    exact hsum
  refine ⟨hjoint, ?_⟩
  rw [hjoint.tsum_prod]
  simp_rw [tsum_mul_left]
  refine (hsum.tsum_le_tsum hf hmajor).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (mass_sample hS a)
    (Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (hT i).le)

/-- The summand before transforming the second block. -/
def initial (S : Fin m → ℝ) (T : Fin d → ℝ) (a : Fin m → ℝ) (b : Fin d → ℝ)
    (v : (Fin m → ℤ) → Fin d → ℝ) :=
  term S T a (fun _ => b) (fun x y => ∑ i, v x i * y i)

/-- The summand after transforming the second block, excluding the determinant. -/
def transformed (S : Fin m → ℝ) (T : Fin d → ℝ) (a : Fin m → ℝ) (b : Fin d → ℝ)
    (v : (Fin m → ℤ) → Fin d → ℝ) :=
  term S T⁻¹ a v (fun x k => ∑ i, (v x i - k i) * b i)

theorem initial_apply (S : Fin m → ℝ) (T : Fin d → ℝ) (a : Fin m → ℝ) (b : Fin d → ℝ)
    (v : (Fin m → ℤ) → Fin d → ℝ) (x : Fin m → ℤ) (y : Fin d → ℤ) :
    initial S T a b v (x, y) =
      (exp (-π * (∑ i, ((x i - a i) / S i) ^ 2) -
        π * (∑ i, ((y i - b i) / T i) ^ 2)) : ℂ) * e (∑ i, v x i * y i) := by
  simp only [initial, term, sample, gauss, sub_eq_add_neg, neg_mul, Real.exp_add,
    Complex.ofReal_mul, mul_assoc]

theorem transformed_apply (S : Fin m → ℝ) (T : Fin d → ℝ) (a : Fin m → ℝ) (b : Fin d → ℝ)
    (v : (Fin m → ℤ) → Fin d → ℝ) (x : Fin m → ℤ) (k : Fin d → ℤ) :
    transformed S T a b v (x, k) =
      (exp (-π * (∑ i, ((x i - a i) / S i) ^ 2) -
        π * (∑ i, (T i * (k i - v x i)) ^ 2)) : ℂ) * e (∑ i, (v x i - k i) * b i) := by
  have he (i : Fin d) : ((k i : ℝ) - v x i) / T⁻¹ i = T i * (k i - v x i) := by
    rw [Pi.inv_apply, div_inv_eq_mul, mul_comm]
  simp only [transformed, term, sample, gauss, he]
  simp only [sub_eq_add_neg, neg_mul, Real.exp_add, Complex.ofReal_mul, mul_assoc]

/-- The first Poisson formula, with absolute convergence of both *joint* sums.
The two block dimensions can differ. No growth restriction on `v` is required. -/
theorem first_poisson {S : Fin m → ℝ} {T : Fin d → ℝ} (hS : ∀ i, 0 < S i)
    (hT : ∀ i, 0 < T i) (a : Fin m → ℝ) (b : Fin d → ℝ)
    (v : (Fin m → ℤ) → Fin d → ℝ) :
    Summable (fun p => ‖initial S T a b v p‖) ∧
    Summable (fun p => ‖transformed S T a b v p‖) ∧
      (∑' p, initial S T a b v p) = ((Matrix.diagonal T).det : ℂ) *
        (∑' p, transformed S T a b v p) := by
  have hl : Summable (fun p => ‖initial S T a b v p‖) :=
    (joint_mass hS hT a (fun _ => b) (fun x y => ∑ i, v x i * y i)).1
  have hinv : ∀ i, 0 < T⁻¹ i := fun i => inv_pos.mpr (hT i)
  have hr : Summable (fun p => ‖transformed S T a b v p‖) :=
    (joint_mass hS hinv a v (fun x k => ∑ i, (v x i - k i) * b i)).1
  refine ⟨hl, hr, ?_⟩
  rw [hl.of_norm.tsum_prod, hr.of_norm.tsum_prod, ← tsum_mul_left]
  apply tsum_congr
  intro x
  simp only [initial, transformed, term, tsum_mul_left]
  rw [poisson_diagonal hT b (v x), Matrix.det_diagonal]
  ring

open Matrix

/-- The affine frequency vector of the bilinear phase. -/
def frequency (A : Matrix (Fin m) (Fin d) ℝ) (c : Fin d → ℝ) (x : Fin m → ℤ) : Fin d → ℝ :=
  Aᵀ *ᵥ (fun i => (x i : ℝ)) + c

/-- The Gaussian tensor and bilinear character from the box expansion agree
pointwise with the initial summand. -/
theorem initial_product (S : Fin m → ℝ) (T : Fin d → ℝ) (a : Fin m → ℝ) (b : Fin d → ℝ)
    (A : Matrix (Fin m) (Fin d) ℝ) (c : Fin d → ℝ) (x : Fin m → ℤ) (y : Fin d → ℤ) :
    initial S T a b (frequency A c) (x, y) =
      (((∏ i, Gaussian.G (S i) (a i) (x i)) * ∏ i, Gaussian.G (T i) (b i) (y i) : ℝ) : ℂ) *
        e (((fun i => (x i : ℝ)) ⬝ᵥ A *ᵥ (fun i => (y i : ℝ))) +
          c ⬝ᵥ (fun i => (y i : ℝ))) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, ← add_dotProduct, Complex.ofReal_mul,
    ← sample_eq_product, ← sample_eq_product, mul_assoc]
  rfl

/-- The bilinear instance with the two equal-dimensional blocks of the paper. -/
theorem first_poisson_affine {S T : Fin d → ℝ} (hS : ∀ i, 0 < S i) (hT : ∀ i, 0 < T i)
    (a b : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) :
    Summable (fun p => ‖initial S T a b (frequency A c) p‖) ∧
    Summable (fun p => ‖transformed S T a b (frequency A c) p‖) ∧
      (∑' p, initial S T a b (frequency A c) p) = ((diagonal T).det : ℂ) *
        (∑' p, transformed S T a b (frequency A c) p) :=
  first_poisson hS hT a b (frequency A c)

end Joint

section Lattice

open Matrix

variable {ι : Type*} [Fintype ι]

/-- Integer coordinates indexed by the columns of a real basis matrix. -/
def latticePoint (F : Matrix ι ι ℝ) (δ : ι → ℝ) (z : ι → ℤ) : ι → ℝ :=
  F *ᵥ (fun i => (z i : ℝ)) + δ

theorem latticePoint_injective [DecidableEq ι] {F : Matrix ι ι ℝ} (hF : F.det ≠ 0)
    (δ : ι → ℝ) : Function.Injective (latticePoint F δ) := by
  intro z w h
  have he := mulVec_injective_of_det_ne_zero hF (add_right_cancel h)
  funext i
  exact_mod_cast congrFun he i

/-- Squared Euclidean length and linear phase, both written using dot products. -/
def thetaTerm (ξ w : ι → ℝ) : ℂ := (exp (-π * (w ⬝ᵥ w)) : ℂ) * e (ξ ⬝ᵥ w)

/-- The shifted lattice is the actual range of the affine map on integer vectors.
The sum is therefore over lattice points, without counting multiplicities. -/
def theta (F : Matrix ι ι ℝ) (δ ξ : ι → ℝ) : ℂ :=
  ∑' w : Set.range (latticePoint F δ), thetaTerm ξ w.val

theorem theta_reindex [DecidableEq ι] {F : Matrix ι ι ℝ} (hF : F.det ≠ 0)
    (δ ξ : ι → ℝ) (hs : Summable (fun z => ‖thetaTerm ξ (latticePoint F δ z)‖)) :
    Summable (fun w : Set.range (latticePoint F δ) => ‖thetaTerm ξ w.val‖) ∧
    (∑' z, thetaTerm ξ (latticePoint F δ z)) = theta F δ ξ := by
  let E := Equiv.ofInjective _ (latticePoint_injective hF δ)
  exact ⟨E.summable_iff.mp hs, E.tsum_eq (fun w => thetaTerm ξ w.val)⟩

end Lattice

section Block

open Matrix

variable {m d : ℕ}

/-- The block lower triangular basis of the transformed lattice. -/
def blockBasis (S : Fin m → ℝ) (T : Fin d → ℝ) (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) ℝ :=
  fromBlocks (diagonal S⁻¹) 0 (-(diagonal T * Aᵀ)) (diagonal T)

def blockShift (S : Fin m → ℝ) (T : Fin d → ℝ) (a : Fin m → ℝ) (c : Fin d → ℝ) :
    Fin m ⊕ Fin d → ℝ :=
  Sum.elim (-(diagonal S⁻¹ *ᵥ a)) (-(diagonal T *ᵥ c))

def blockFrequency (m : ℕ) (T b : Fin d → ℝ) : Fin m ⊕ Fin d → ℝ :=
  Sum.elim 0 (-(diagonal T⁻¹ *ᵥ b))

theorem blockBasis_det_pos {S : Fin m → ℝ} {T : Fin d → ℝ}
    (hS : ∀ i, 0 < S i) (hT : ∀ i, 0 < T i) (A : Matrix (Fin m) (Fin d) ℝ) :
    0 < (blockBasis S T A).det := by
  rw [blockBasis, det_fromBlocks_zero₁₂, det_diagonal, det_diagonal]
  exact mul_pos (Finset.prod_pos fun i _ => inv_pos.mpr (hS i))
    (Finset.prod_pos fun i _ => hT i)

/-- The two orthogonal blocks of the shifted lattice point. -/
theorem block_point (S : Fin m → ℝ) (T : Fin d → ℝ) (a : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin d) ℝ) (c : Fin d → ℝ) (x : Fin m → ℤ) (k : Fin d → ℤ) :
    latticePoint (blockBasis S T A) (blockShift S T a c) (Sum.elim x k) =
      Sum.elim (fun i => (x i - a i) / S i) (fun i => T i * (k i - frequency A c x i)) := by
  rw [latticePoint, blockBasis, blockShift, fromBlocks_mulVec, zero_mulVec, add_zero,
    neg_mulVec, ← mulVec_mulVec]
  funext i
  cases i with
  | inl i =>
    simp only [Pi.add_apply, Sum.elim_inl, Pi.neg_apply, mulVec_diagonal, Pi.inv_apply,
      Function.comp_apply]
    ring
  | inr i =>
    simp only [Pi.add_apply, Sum.elim_inr, Pi.neg_apply, mulVec_diagonal, frequency]
    change -(T i * (Aᵀ *ᵥ (fun j => (x j : ℝ))) i) + T i * k i + -(T i * c i) = _
    ring

/-- The linear phase on the shifted lattice is exactly the translated
Fourier phase, including the minus sign in the frequency vector. -/
theorem block_thetaTerm (S : Fin m → ℝ) {T : Fin d → ℝ} (hT : ∀ i, 0 < T i)
    (a : Fin m → ℝ) (b : Fin d → ℝ) (A : Matrix (Fin m) (Fin d) ℝ) (c : Fin d → ℝ)
    (x : Fin m → ℤ) (k : Fin d → ℤ) :
    thetaTerm (blockFrequency m T b)
        (latticePoint (blockBasis S T A) (blockShift S T a c) (Sum.elim x k)) =
      transformed S T a b (frequency A c) (x, k) := by
  let u := fun i => ((x i : ℝ) - a i) / S i
  let w := fun i => T i * ((k i : ℝ) - frequency A c x i)
  have hq : (Sum.elim u w) ⬝ᵥ (Sum.elim u w) = (∑ i, u i ^ 2) + ∑ i, w i ^ 2 := by
    simp [dotProduct, Fintype.sum_sum_type, sq]
  have hφ : (blockFrequency m T b) ⬝ᵥ (Sum.elim u w) =
      ∑ i, (frequency A c x i - k i) * b i := by
    simp only [dotProduct, Fintype.sum_sum_type, blockFrequency, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Pi.neg_apply,
      mulVec_diagonal, Pi.inv_apply]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w]
    have hi := (hT i).ne'
    field_simp
    ring
  rw [thetaTerm, block_point, hq, hφ, transformed_apply]
  rw [mul_add, neg_mul π (∑ i, w i ^ 2), ← sub_eq_add_neg]

/-- First Poisson summation in its lattice form.
Both sums converge absolutely, including the sum indexed by the shifted lattice. -/
theorem first_poisson_theta {S : Fin m → ℝ} {T : Fin d → ℝ}
    (hS : ∀ i, 0 < S i) (hT : ∀ i, 0 < T i)
    (a : Fin m → ℝ) (b : Fin d → ℝ) (A : Matrix (Fin m) (Fin d) ℝ) (c : Fin d → ℝ) :
    Summable (fun p => ‖initial S T a b (frequency A c) p‖) ∧
    Summable (fun w : Set.range (latticePoint (blockBasis S T A) (blockShift S T a c)) =>
      ‖thetaTerm (blockFrequency m T b) w.val‖) ∧
    (∑' p, initial S T a b (frequency A c) p) =
      ((diagonal T).det : ℂ) * theta (blockBasis S T A) (blockShift S T a c)
        (blockFrequency m T b) := by
  obtain ⟨hl, hr, heq⟩ := first_poisson hS hT a b (frequency A c)
  let E := (Equiv.sumArrowEquivProdArrow (Fin m) (Fin d) ℤ).symm
  let f := fun z => thetaTerm (blockFrequency m T b)
    (latticePoint (blockBasis S T A) (blockShift S T a c) z)
  have hf (p : (Fin m → ℤ) × (Fin d → ℤ)) : f (E p) = transformed S T a b (frequency A c) p :=
    block_thetaTerm S hT a b A c p.1 p.2
  have hs : Summable (fun z => ‖f z‖) := by
    apply E.summable_iff.mp
    unfold Function.comp
    simp_rw [hf]
    exact hr
  obtain ⟨ht, hsum⟩ := theta_reindex (blockBasis_det_pos hS hT A).ne'
    (blockShift S T a c) (blockFrequency m T b) hs
  refine ⟨hl, ht, ?_⟩
  rw [heq, ← hsum, ← E.tsum_eq f, tsum_congr hf]

end Block

end DLog.Poisson
