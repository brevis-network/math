import DLog.BallWindowCore
import DLog.RationalProducts
import DLog.Precision

/-!
# Integer-ball samples as finite sums of lattice theta values

The first block contributes the power of the interpolation node. Only
the second block uses the signed sparse Gaussian expansion. All nodes
use precisely the same retained products and scalar weights.
-/

namespace DLog.BallTheta

open Finset Matrix
open BallPhase (Task)
open BallInterpolation (Index node series)
open IntegerBall (normSq)
open ShellCount (shell)
open Real

section Shells

variable {k N : ℕ}

/-- A full absolutely convergent series can be grouped by the squared
integer norm, including the zero shell. -/
private theorem shell_hasSum (f : (Fin k → ℤ) → ℂ) (u : ℝ)
    (hs : Summable (fun x => f x * (u : ℂ) ^ normSq x)) :
    HasSum (fun s => (∑ x ∈ shell k s, f x) * (u : ℂ) ^ s)
      (∑' x, f x * (u : ℂ) ^ normSq x) := by
  have hg := hs.hasSum.tsum_fiberwise normSq
  convert! hg using 1
  funext s
  rw [_root_.tsum_subtype _ (fun x => f x * (u : ℂ) ^ normSq x), tsum_eq_sum (s := shell k s), sum_mul]
  · refine sum_congr rfl fun x hx => ?_
    have he := ShellCount.mem_shell.mp hx
    rw [Set.indicator_of_mem (show x ∈ normSq ⁻¹' {s} from he)]
    simp only [he]
  · intro x hx
    exact Set.indicator_of_notMem (show x ∉ normSq ⁻¹' {s} from
      fun he => hx (ShellCount.mem_shell.mpr he)) (fun y => f y * (u : ℂ) ^ normSq y)

/-- The `k` new axes have zero center and reciprocal width `L + j`. -/
private theorem gaussian_node (L : ℕ) (j : Index N) (x : Fin k → ℤ) :
    Box.gaussian (fun _ => ((L : ℝ) + j.val)⁻¹) 0 x = node N L j ^ normSq x := by
  simp only [Box.gaussian, Gaussian.G, Pi.zero_apply, sub_zero, inv_pow, div_inv_eq_mul,
    ← Real.exp_sum, node, ← Real.exp_nat_mul, IntegerBall.normSq_cast]
  rw [sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

private theorem node_dyadic (L t : ℕ) (j : Index N) :
    let w : ℚ := ((L : ℚ) + j.val) ^ 2
    |node N L j - (BallInterpolation.dyadic (t + 1) (Exponentials.gaussian w (t + 1)) : ℝ)| ≤
      (1 / 2 : ℝ) ^ t := by
  intro w
  have hw : 0 ≤ w := sq_nonneg _
  have he : |(Exponentials.gaussian w (t + 1) : ℝ) - node N L j| ≤ (1 / 2 : ℝ) ^ (t + 1) := by
    simpa only [w, node, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast] using
      Exponentials.gaussian_error hw (t + 1)
  rw [abs_sub_comm]
  refine (abs_sub_le _ (Exponentials.gaussian w (t + 1) : ℝ) _).trans ?_
  refine (add_le_add (BallInterpolation.dyadic_error _ _).le he).trans ?_
  rw [pow_succ]
  linarith

end Shells

open BallWindow (Good cutoff shift work phase slice sample)

abbrev Product (T : Task) := Box.ProductIndex T.d (cutoff T)

variable (T : Task)

/-- A single, executable set of products shared across all samples. -/
def products : Finset (Product T) := RationalProducts.products T.b (cutoff T) T.L

/-- The precision requested for each lattice theta value. -/
def guardBits : ℕ := work T + 8 * Precision.bits T.b T.d + 8

/-- The dyadic interpolation nodes are computed independently of the
lattice data used at the corresponding exact nodes. -/
def nodeApprox (j : Index T.N) : ℚ :=
  BallInterpolation.dyadic (work T + 1)
    (Exponentials.gaussian (((shift T : ℚ) + j.val) ^ 2) (work T + 1))

theorem node_error (j : Index T.N) :
    |node T.N (shift T) j - (nodeApprox T j : ℝ)| ≤ (1 / 2 : ℝ) ^ work T :=
  node_dyadic (shift T) (work T) j

/-- The outer block depends on the sample, the inner block on the
fixed product of the filter window. -/
def widths (j : Index T.N) (p : Product T) : Fin (T.k + T.d) → ℚ :=
  Fin.append (fun _ : Fin T.k => ((shift T : ℚ) + j.val)⁻¹)
    (RationalProducts.width T.L p)

def centers (p : Product T) : Fin (T.k + T.d) → ℚ :=
  Fin.append (0 : Fin T.k → ℚ) (RationalProducts.center T.b T.z T.L p)

/-- The determinant factor uses only the filter widths. -/
def scale (p : Product T) : ℚ :=
  RationalProducts.coeff T.b p * ∏ i, RationalProducts.width T.L p i

theorem widths_pos (hl : ∀ i, 0 < T.L i) (j : Index T.N) (p : Product T)
    (i : Fin (T.k + T.d)) : 0 < widths T j p i := by
  cases i using Fin.addCases with
  | left i =>
    rw [widths, Fin.append_left]
    have := BallWindow.shift_pos T
    positivity
  | right i =>
    rw [widths, Fin.append_right]
    exact RationalProducts.width_pos T.L hl p i

noncomputable section Analysis

def realWidth (j : Index T.N) (p : Product T) (i : Fin (T.k + T.d)) : ℝ :=
  widths T j p i

def realCenter (p : Product T) (i : Fin (T.k + T.d)) : ℝ := centers T p i

theorem realWidth_left (j : Index T.N) (p : Product T) :
    realWidth T j p ∘ Fin.castAdd T.d =
      fun _ : Fin T.k => ((shift T : ℝ) + j.val)⁻¹ := by
  ext i
  simp [realWidth, widths]

theorem realWidth_right (j : Index T.N) (p : Product T) :
    realWidth T j p ∘ Fin.natAdd T.k = Box.width T.L p := by
  rw [← RationalProducts.cast_width]
  ext i
  simp only [Function.comp_apply, realWidth, widths, Fin.append_right]

theorem realCenter_left (p : Product T) :
    realCenter T p ∘ Fin.castAdd T.d = (0 : Fin T.k → ℝ) := by
  ext i
  simp [realCenter, centers]

theorem realCenter_right (p : Product T) :
    realCenter T p ∘ Fin.natAdd T.k = Box.center T.b T.z T.L p := by
  rw [← RationalProducts.cast_center]
  ext i
  simp only [Function.comp_apply, realCenter, centers, Fin.append_right]

theorem scale_eq (j : Index T.N) (p : Product T) :
    (scale T p : ℂ) = Box.coeff T.b p *
      (WindowTheta.det T.k T.d (realWidth T j p) : ℂ) := by
  have hd : (∏ i, RationalProducts.width T.L p i) =
      RationalProducts.det T.k T.d (widths T j p) := by
    simp only [RationalProducts.det, widths, Fin.append_right]
  rw [scale, hd, Rat.cast_mul, RationalProducts.cast_coeff, ← Complex.ofReal_ratCast,
    RationalProducts.cast_det]
  rfl

/-- The lattice theta value in the original block coordinates. -/
def theta (j : Index T.N) (p : Product T) : ℂ :=
  WindowTheta.value (T.A.map (Rat.cast : ℚ → ℝ)) (fun i => (T.c i : ℝ))
    (realWidth T j p) (realCenter T p)

private def block (j : Index T.N) (p : Product T) :=
  Box.blockTerm (realWidth T j p) (realCenter T p)
    (WindowTheta.phase (T.A.map (Rat.cast : ℚ → ℝ)) (fun i => (T.c i : ℝ)))

private theorem block_slice (j : Index T.N) (p : Product T) (x : Fin T.k → ℤ) :
    (∑' y, block T j p (x, y)) =
      Box.joint T.z T.L (phase T x) T.b p * (node T.N (shift T) j : ℂ) ^ normSq x := by
  rw [Box.joint, ← tsum_mul_right]
  apply tsum_congr
  intro y
  rw [block, Box.blockTerm, realWidth_left, realWidth_right, realCenter_left,
    realCenter_right, gaussian_node, Complex.ofReal_pow]
  unfold BallWindow.phase
  ring

private theorem block_hasSum (hl : ∀ i, 0 < T.L i) (j : Index T.N) (p : Product T) :
    HasSum (fun x => Box.coeff T.b p *
      (Box.joint T.z T.L (phase T x) T.b p * (node T.N (shift T) j : ℂ) ^ normSq x))
      ((scale T p : ℂ) * theta T j p) := by
  have hW (i) : 0 < realWidth T j p i := Rat.cast_pos.mpr (widths_pos T hl j p i)
  obtain ⟨hs, _, he⟩ := WindowTheta.block_theta (T.A.map (Rat.cast : ℚ → ℝ))
    (fun i => (T.c i : ℝ)) (realWidth T j p) (realCenter T p) hW
  change Summable (fun v => ‖block T j p v‖) at hs
  change (∑' v, block T j p v) = _ * theta T j p at he
  rw [hs.of_norm.tsum_prod] at he
  have h := hs.of_norm.prod.hasSum.mul_left (Box.coeff T.b p)
  rw [he, ← mul_assoc, ← scale_eq] at h
  simpa only [block_slice T j p] using h


/-- Grouping by shells and expanding the fixed filter window commute
with the absolutely convergent Gaussian sums. -/
theorem sample_hasSum (hl : ∀ i, 0 < T.L i) (j : Index T.N) :
    HasSum (fun s => BallWindow.coeff T s * (node T.N (shift T) j : ℂ) ^ s)
      (∑ p ∈ products T, (scale T p : ℂ) * theta T j p) := by
  let u := node T.N (shift T) j
  let f := fun (p : Product T) (x : Fin T.k → ℤ) =>
    Box.coeff T.b p * (Box.joint T.z T.L (phase T x) T.b p * (u : ℂ) ^ normSq x)
  have hf (p : Product T) (_ : p ∈ products T) :
      HasSum (f p) ((scale T p : ℂ) * theta T j p) := block_hasSum T hl j p
  have hs : HasSum (fun x => slice T x * (u : ℂ) ^ normSq x)
      (∑ p ∈ products T, (scale T p : ℂ) * theta T j p) := by
    refine (hasSum_sum (a := fun p => (scale T p : ℂ) * theta T j p) hf).congr_fun ?_
    intro x
    rw [BallWindow.slice, BallWindow.window, Box.phase_weight_eq T.b (cutoff T) T.z T.L hl
      (phase T x) (fun y => (BallWindow.phase_norm T x y).le), products,
      RationalProducts.products_eq, sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have h := shell_hasSum (slice T) u hs.summable
  rw [hs.tsum_eq] at h
  exact h

/-- In particular, the shell power series converges absolutely at every
node used here. -/
theorem sample_summable (hl : ∀ i, 0 < T.L i) (j : Index T.N) :
    Summable (fun s => ‖BallWindow.coeff T s * (node T.N (shift T) j : ℂ) ^ s‖) :=
  (sample_hasSum T hl j).summable.norm

theorem sample_eq (hl : ∀ i, 0 < T.L i) (j : Index T.N) :
    sample T j = ∑ p ∈ products T, (scale T p : ℂ) * theta T j p :=
  (sample_hasSum T hl j).tsum_eq

/-- The series at a true interpolation node is a finite signed sum of
actual lattice theta values, each multiplied by the determinant of the
filter width matrix. -/
theorem series_eq_theta (hl : ∀ i, 0 < T.L i) (j : Index T.N) :
    series (BallWindow.coeff T) (node T.N (shift T) j) =
      ∑ p ∈ Box.products T.b (cutoff T) T.L, Box.coeff T.b p *
        ((WindowTheta.det T.k T.d (realWidth T j p) : ℂ) *
          WindowTheta.value (T.A.map (Rat.cast : ℚ → ℝ)) (fun i => (T.c i : ℝ))
            (realWidth T j p) (realCenter T p)) := by
  change sample T j = _
  rw [sample_eq T hl, products, RationalProducts.products_eq]
  refine sum_congr rfl fun p _ => ?_
  rw [scale_eq T j, mul_assoc]
  rfl

end Analysis

/-- Rational data for one theta evaluation. The ordered coordinates are
the outer variables followed by the filter variables. -/
def basis (j : Index T.N) (p : Product T) :
    Matrix (Fin (T.k + T.d)) (Fin (T.k + T.d)) ℚ :=
  RationalProducts.orderedBasis T.A (widths T j p) finSumFinEquiv.symm

def translation (j : Index T.N) (p : Product T) : Fin (T.k + T.d) → ℚ :=
  RationalProducts.shift T.c (widths T j p) (centers T p) ∘ finSumFinEquiv.symm

def frequency (j : Index T.N) (p : Product T) : Fin (T.k + T.d) → ℚ :=
  RationalProducts.frequency T.k T.d (widths T j p) (centers T p) ∘ finSumFinEquiv.symm

theorem basis_det_pos (hl : ∀ i, 0 < T.L i) (j : Index T.N) (p : Product T) :
    0 < (basis T j p).det :=
  RationalProducts.orderedBasis_det_pos T.A (widths_pos T hl j p) finSumFinEquiv.symm

/-- The analytic sum associated to rational lattice data. -/
noncomputable def lattice {D : ℕ} (F : Matrix (Fin D) (Fin D) ℚ)
    (c ξ : Fin D → ℚ) : ℂ :=
  Poisson.theta (F.map (Rat.cast : ℚ → ℝ)) (fun i => (c i : ℝ)) (fun i => (ξ i : ℝ))

theorem theta_eq_lattice (hl : ∀ i, 0 < T.L i) (j : Index T.N) (p : Product T) :
    theta T j p = lattice (basis T j p) (translation T j p) (frequency T j p) :=
  RationalProducts.value_eq_ordered T.A T.c (widths T j p) (centers T p)
    (widths_pos T hl j p) finSumFinEquiv.symm

theorem sample_eq_lattice (hl : ∀ i, 0 < T.L i) (j : Index T.N) :
    sample T j = ∑ p ∈ products T, (scale T p : ℂ) *
      lattice (basis T j p) (translation T j p) (frequency T j p) := by
  rw [sample_eq T hl]
  exact sum_congr rfl fun p _ => congrArg (_ * ·) (theta_eq_lattice T hl j p)

section Accuracy

open Precision (bits eps)
open BallInterpolation (value)

variable {T : Task}

/-- Only the filter widths enter the determinant. Their product is at
most the volume of the original filter box. -/
theorem determinant_le (h : Good T) (j : Index T.N) {p : Product T} (hp : p ∈ products T) :
    ‖(WindowTheta.det T.k T.d (realWidth T j p) : ℂ)‖ ≤ (2 : ℝ) ^ T.b := by
  have hW : ∀ i, 0 < realWidth T j p i := fun i => Rat.cast_pos.mpr (widths_pos T h.lengths j p i)
  rw [Complex.norm_real, Real.norm_of_nonneg (WindowTheta.det_pos hW).le,
    WindowTheta.det, det_diagonal, realWidth_right]
  rw [products, RationalProducts.products_eq] at hp
  refine (prod_le_prod (g := fun i => (T.L i : ℝ))
    (fun i _ => (Box.width_pos T.L h.lengths p i).le)
    (fun i _ => (Box.width_bounds h.bits4 h.lengths hp i).2)).trans ?_
  exact_mod_cast h.volume

/-- Total absolute multiplier, including the determinant. -/
theorem scale_mass_le (h : Good T) :
    ∑ p ∈ products T, ‖(scale T p : ℂ)‖ ≤ (2 : ℝ) ^ (3 * bits T.b T.d + T.b) := by
  have hc : ∑ p ∈ products T, ‖Box.coeff T.b p‖ ≤ (2 : ℝ) ^ (3 * bits T.b T.d) := by
    rw [products, RationalProducts.products_eq]
    refine (Box.coeff_mass_le h.bits4 (cutoff T) T.L h.maxLength).trans ?_
    exact_mod_cast Precision.expansion_bound T.b T.d
  rw [pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [scale_eq T 0, norm_mul]
  exact mul_le_mul_of_nonneg_left (determinant_le h 0 hp) (norm_nonneg _)

/-- Uniform absolute error at the requested precision is sufficient
for the full signed sum, before the common final rounding. -/
theorem weighted_error (h : Good T) (j : Index T.N) {v : Product T → ℂ}
    (hv : ∀ p ∈ products T,
      ‖v p - lattice (basis T j p) (translation T j p) (frequency T j p)‖ ≤
        (1 / 2 : ℝ) ^ guardBits T) :
    ‖(∑ p ∈ products T, (scale T p : ℂ) * v p) - sample T j‖ ≤ eps (work T + 4) := by
  rw [sample_eq_lattice T h.lengths j, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ (∑ p ∈ products T, ‖(scale T p : ℂ)‖) * eps (guardBits T) := by
      rw [sum_mul]
      refine sum_le_sum fun p hp => ?_
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hv p hp) (norm_nonneg _)
    _ ≤ (2 : ℝ) ^ (3 * bits T.b T.d + T.b) * eps (guardBits T) :=
      mul_le_mul_of_nonneg_right (scale_mass_le h) (Precision.eps_pos _).le
    _ ≤ eps (work T + 4) := by
      apply Precision.scale_eps_le
      have := Precision.base_le_bits T.b T.d
      unfold guardBits
      omega

/-- One theta query specifies the dimension, rational basis, translation,
frequency and required absolute precision in bits. -/
abbrev Oracle := (D : ℕ) → Matrix (Fin D) (Fin D) ℚ → (Fin D → ℚ) →
  (Fin D → ℚ) → ℕ → ℚ × ℚ

def query (O : Oracle) (T : Task) (j : Index T.N) (p : Product T) : ℚ × ℚ :=
  O (T.k + T.d) (basis T j p) (translation T j p) (frequency T j p) (guardBits T)

/-- Only actual calls made by this task need to be accurate. -/
def Accurate (O : Oracle) (T : Task) : Prop :=
  ∀ j : Index T.N, ∀ p ∈ products T,
    ‖value (query O T j p) - lattice (basis T j p) (translation T j p) (frequency T j p)‖ ≤
      (1 / 2 : ℝ) ^ guardBits T

/-- A general lattice evaluator needs to handle only nonsingular bases. -/
def Correct (O : Oracle) : Prop :=
  ∀ (D : ℕ) (F : Matrix (Fin D) (Fin D) ℚ), F.det ≠ 0 →
    ∀ (c ξ : Fin D → ℚ) (t : ℕ),
      ‖value (O D F c ξ t) - lattice F c ξ‖ ≤ (1 / 2 : ℝ) ^ t

theorem Correct.accurate {O : Oracle} (ho : Correct O) (h : Good T) : Accurate O T :=
  fun j p _ => ho _ _ (basis_det_pos T h.lengths j p).ne' _ _ _

/-- Accumulate both rational components in a single finite sum. -/
def raw (O : Oracle) (T : Task) (j : Index T.N) : ℚ × ℚ :=
  ∑ p ∈ products T,
    let q := scale T p
    let z := query O T j p
    (q * z.1, q * z.2)

theorem value_raw (O : Oracle) (T : Task) (j : Index T.N) :
    value (raw O T j) = ∑ p ∈ products T, (scale T p : ℂ) * value (query O T j p) := by
  apply Complex.ext <;>
    simp [raw, value, Prod.fst_sum, Prod.snd_sum, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im]

/-- Round each component once after the exact rational accumulation. -/
def roundPair (t : ℕ) (z : ℚ × ℚ) : ℚ × ℚ :=
  (BallInterpolation.dyadic (t + 4) z.1, BallInterpolation.dyadic (t + 4) z.2)

def eval (O : Oracle) (T : Task) (j : Index T.N) : ℚ × ℚ :=
  roundPair (work T) (raw O T j)

theorem roundPair_error (t : ℕ) (z : ℚ × ℚ) :
    ‖value (roundPair t z) - value z‖ ≤ eps (t + 3) := by
  have h := add_le_add (BallInterpolation.dyadic_error (t + 4) z.1).le
    (BallInterpolation.dyadic_error (t + 4) z.2).le
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (h.trans ?_)
  rw [← two_mul]
  simpa only [eps, pow_one] using
    (Precision.scale_eps_le (by omega : 1 + (t + 3) ≤ t + 4))

/-- The sampling hypothesis for shell interpolation now follows from
the individual lattice calls at `work + 8 * bits + 8` bits. -/
theorem eval_error (h : Good T) {O : Oracle} (ho : Accurate O T) (j : Index T.N) :
    ‖value (eval O T j) - sample T j‖ ≤ (1 / 2 : ℝ) ^ work T := by
  have hraw : ‖value (raw O T j) - sample T j‖ ≤ eps (work T + 4) := by
    rw [value_raw]
    exact weighted_error h j (ho j)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (value (raw O T j)) _).trans ?_
  refine (add_le_add (roundPair_error (work T) (raw O T j)) hraw).trans ?_
  refine (add_le_add (Precision.eps_anti (by omega : work T + 1 ≤ work T + 3))
    (Precision.eps_anti (by omega : work T + 1 ≤ work T + 4))).trans ?_
  rw [← two_mul]
  simpa only [eps, pow_one] using
    (Precision.scale_eps_le (by omega : 1 + work T ≤ work T + 1))

end Accuracy
end DLog.BallTheta
