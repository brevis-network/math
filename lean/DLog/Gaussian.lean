import Mathlib
import DLog.Elementary

/-!
# Periodized Gaussians and their dyadic refinement

All sums over the lattice are ordinary absolutely convergent series. The frequency
side of the shifted Poisson identity is obtained from Mathlib's transformation law
for the complex Gaussian with a linear term.
-/

namespace DLog.Gaussian

/-- Approximate the untruncated coefficient at working precision `t`, using
only the integer square `K = A²` of the scale. -/
def maskApprox (K : ℕ) (u : ℤ) (t : ℕ) : ℚ :=
  2 * Constants.invSqrtApprox (3 * K) t *
    Exponentials.gaussian ((u : ℚ) ^ 2 / (3 * K)) t

/-- Round a rational number to an integer numerator on the common grid. -/
def gridNumerator (m : ℕ) (q : ℚ) : ℤ :=
  round ((2 : ℚ) ^ (4 * m) * q)

/-- Computable finite dyadic approximation, with six guard bits. -/
def roundedRat (m K : ℕ) (u : ℤ) : ℚ :=
  if u.natAbs ≤ K then
    (gridNumerator m (maskApprox K u (4 * m + 6)) : ℚ) / 2 ^ (4 * m)
  else 0

/-- Finite sum over one parity class. -/
def branchRat (m K : ℕ) (r : ℤ) : ℚ :=
  ∑ j ∈ Finset.range (2 * K + 1), roundedRat m K (2 * ((j : ℤ) - K) + r)

/-- Executable corrected mask. Branch sums are needed only for indices 0 and 1. -/
def bRat (m K : ℕ) (u : ℤ) : ℚ :=
  roundedRat m K u + (if u = 0 then 1 - branchRat m K 0 else 0) +
    (if u = 1 then 1 - branchRat m K 1 else 0)

end DLog.Gaussian

noncomputable section

namespace DLog.Gaussian

open Real

/-- The Gaussian of width `s` and center `y`, evaluated at `x`. -/
def G (s y x : ℝ) : ℝ := exp (-π * (x - y) ^ 2 / s ^ 2)

theorem G_pos (s y x : ℝ) : 0 < G s y x := exp_pos _

/-- Normalized sum of integer samples. -/
def period (H t : ℝ) : ℝ := 1 / H * ∑' u : ℤ, G H t u

/-- Fourier coefficient after translating the Gaussian by `t`. -/
def frequency (H t : ℝ) (j : ℤ) : ℂ :=
  Complex.exp (-π * (↑(H ^ 2) : ℂ) * (j : ℂ) ^ 2 + 2 * π * (Complex.I * t) * j)

theorem poisson {H : ℝ} (hH : 0 < H) (t : ℝ) :
    (period H t : ℂ) = ∑' j : ℤ, frequency H t j := by
  have ha : 0 < (↑(H ^ 2) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have hroot : (↑(H ^ 2) : ℂ) ^ (1 / 2 : ℂ) = H := by
    simpa only [sqrt_eq_rpow, Complex.ofReal_cpow (sq_nonneg H), Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] using
      congrArg Complex.ofReal (sqrt_sq hH.le)
  unfold frequency period G
  rw [Complex.tsum_exp_neg_quadratic ha, hroot, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro j
  rw [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_intCast,
    ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
  congr 1
  ring

theorem norm_frequency (H t : ℝ) (j : ℤ) :
    ‖frequency H t j‖ = exp (-π * H ^ 2 * (j : ℝ) ^ 2) := by
  rw [frequency, Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

/-- Positive-frequency contribution with the zero frequency omitted. -/
def tail (a : ℝ) (n : ℕ) : ℝ := exp (-a * ((n : ℝ) + 1) ^ 2)

theorem tail_le (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    tail a n ≤ exp (-a) * exp (-a) ^ n := by
  rw [tail, ← exp_nat_mul, ← exp_add, exp_le_exp]
  nlinarith [mul_nonneg ha (sq_nonneg (n : ℝ)), mul_nonneg ha (Nat.cast_nonneg (α := ℝ) n)]

theorem tail_summable {a : ℝ} (ha : 0 < a) : Summable (tail a) :=
  ((summable_geometric_of_lt_one (exp_pos (-a)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).mul_left (exp (-a))).of_nonneg_of_le
    (fun _ => (exp_pos _).le) (tail_le a ha.le)

theorem tail_bound {a : ℝ} (ha : 1 ≤ a) :
    (∑' n : ℕ, tail a n) ≤ 2 * exp (-a) := by
  have ha' : 0 < a := by linarith
  have hq : exp (-a) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hq' : exp (-a) ≤ 1 / 2 := by
    rw [exp_neg, ← one_div, one_div_le_one_div (exp_pos _) (by norm_num)]
    linarith [exp_le_exp.mpr ha, exp_one_gt_d9]
  have hs := (summable_geometric_of_lt_one (exp_pos (-a)).le hq).mul_left (exp (-a))
  refine ((tail_summable ha').tsum_le_tsum (tail_le a ha'.le) hs).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le hq, ← div_eq_mul_inv,
    div_le_iff₀ (by linarith : 0 < 1 - exp (-a))]
  nlinarith [mul_le_mul_of_nonneg_left hq' (exp_pos (-a)).le]

theorem period_error_le_tail {H : ℝ} (hH : 0 < H) (t : ℝ) :
    |period H t - 1| ≤ 2 * ∑' n : ℕ, tail (π * H ^ 2) n := by
  have hs := tail_summable (show 0 < π * H ^ 2 by positivity)
  have hp : (fun n : ℕ => ‖frequency H t (n + 1)‖) = tail (π * H ^ 2) := by
    funext n
    simp only [norm_frequency, tail, Int.cast_add, Int.cast_one,
      Int.cast_natCast, neg_mul]
  have hn : (fun n : ℕ => ‖frequency H t (-(n + 1))‖) = tail (π * H ^ 2) := by
    funext n
    simp only [norm_frequency, tail, Int.cast_neg, neg_sq, Int.cast_add, Int.cast_one,
      Int.cast_natCast, neg_mul]
  have hsp := hp.symm ▸ hs
  have hsn := hn.symm ▸ hs
  have hz : frequency H t 0 = 1 := by simp [frequency]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_one,
    poisson hH, tsum_of_add_one_of_neg_add_one hsp.of_norm hsn.of_norm, hz,
    add_right_comm, add_sub_cancel_right, two_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_tsum_le_tsum_norm hsp).trans_eq (congrArg tsum hp))
    ((norm_tsum_le_tsum_norm hsn).trans_eq (congrArg tsum hn))

/-- Equation (1), uniformly in the shift. -/
theorem period_error {H : ℝ} (hH : 1 ≤ H) (t : ℝ) :
    |period H t - 1| ≤ 4 * exp (-π * H ^ 2) := by
  have h : 1 ≤ π * H ^ 2 := one_le_mul_of_one_le_of_one_le
    (by linarith [pi_gt_three]) (one_le_pow₀ hH)
  have hp := period_error_le_tail (by linarith : 0 < H) t
  rw [neg_mul]
  linarith [tail_bound h]

/-- Accuracy target at precision `m`. -/
def eta (m : ℕ) : ℝ := ((2 : ℝ) ^ (3 * m))⁻¹

theorem exp_neg_le_two_pow_inv {a : ℝ} {k : ℕ} (h : (k : ℝ) ≤ a) :
    exp (-a) ≤ ((2 : ℝ) ^ k)⁻¹ := by
  rw [exp_neg]
  apply (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
  have he : 2 ≤ exp 1 := by linarith [exp_one_gt_d9]
  refine (pow_le_pow_left₀ (by norm_num) he k).trans ?_
  rw [← exp_nat_mul, mul_one]
  exact exp_le_exp.mpr h

theorem gaussian_precision {m : ℕ} {a : ℝ} (h : 2 + 3 * (m : ℝ) ≤ a) :
    4 * exp (-a) ≤ eta m := by
  have hp : ((2 + 3 * m : ℕ) : ℝ) ≤ a := by push_cast; exact h
  refine (mul_le_mul_of_nonneg_left (exp_neg_le_two_pow_inv hp) (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  rw [eta, pow_add, mul_inv]
  norm_num
  exact le_of_eq (by ring)

/-- Effective width on each parity class. -/
def width (A : ℝ) := √3 * A / 2

theorem width_sq (A : ℝ) : width A ^ 2 = 3 * A ^ 2 / 4 := by
  rw [width, div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem width_pos {A : ℝ} (hA : 0 < A) : 0 < width A := by
  unfold width
  positivity

theorem period_width_error {m : ℕ} {A : ℝ} (hm : 1 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) (t : ℝ) : |period (width A) t - 1| ≤ eta m := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hH : 1 ≤ width A := by
    nlinarith [width_sq A, width_pos hA]
  refine (period_error hH t).trans ?_
  rw [neg_mul]
  apply gaussian_precision
  nlinarith [width_sq A, mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg (width A))]

/-- Infinite refinement mask. -/
def c (A : ℝ) (u : ℤ) : ℝ :=
  2 / (√3 * A) * exp (-π * (u : ℝ) ^ 2 / (3 * A ^ 2))

theorem c_pos {A : ℝ} (hA : 0 < A) (u : ℤ) : 0 < c A u := by
  unfold c
  positivity

theorem complete_square {A : ℝ} (hA : 0 < A) (t u : ℝ) :
    u ^ 2 / (3 * A ^ 2) + (t - u / A) ^ 2 =
      t ^ 2 / 4 + 4 / (3 * A ^ 2) * (u - 3 * A * t / 4) ^ 2 := by
  field_simp
  ring

/-- Pointwise factorization making the full lattice sum in (4) a periodization. -/
theorem refinement_term {A s : ℝ} (hA : 0 < A) (hs : 0 < s) (x y : ℝ) (u : ℤ) :
    c A u * G s (y + u * (s / A)) x =
      (1 / width A * G (width A) (3 * A * ((x - y) / s) / 4) u) * G (2 * s) y x := by
  have hw : 1 / width A = 2 / (√3 * A) := by rw [width]; ring
  rw [hw, c, G, G, G, width_sq, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
  congr 2
  have ht : (x - (y + (u : ℝ) * (s / A))) ^ 2 / s ^ 2 =
      ((x - y) / s - u / A) ^ 2 := by
    field_simp
    ring
  calc
    _ = -π * ((u : ℝ) ^ 2 / (3 * A ^ 2) + ((x - y) / s - u / A) ^ 2) := by
      rw [← ht]
      ring
    _ = _ := by
      rw [complete_square hA]
      ring

theorem refinement_identity {A s : ℝ} (hA : 0 < A) (hs : 0 < s) (x y : ℝ) :
    (∑' u : ℤ, c A u * G s (y + u * (s / A)) x) =
      period (width A) (3 * A * ((x - y) / s) / 4) * G (2 * s) y x := by
  simp_rw [refinement_term hA hs, tsum_mul_right, tsum_mul_left, period]

/-- Equation (4), with no restriction on the location of either point. -/
theorem refinement_error {m : ℕ} {A s : ℝ} (hm : 1 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) (hs : 0 < s) (x y : ℝ) :
    |(∑' u : ℤ, c A u * G s (y + u * (s / A)) x) - G (2 * s) y x| ≤
      eta m * G (2 * s) y x := by
  rw [refinement_identity hA hs, ← sub_one_mul, abs_mul, abs_of_pos (G_pos _ _ _)]
  exact mul_le_mul_of_nonneg_right (period_width_error hm hA hAm _) (G_pos _ _ _).le

/-- Both parity classes, and translations of either class. -/
theorem parity_identity (A : ℝ) (r : ℤ) :
    (∑' j : ℤ, c A (2 * j + r)) = period (width A) (-(r : ℝ) / 2) := by
  have hw : 1 / width A = 2 / (√3 * A) := by rw [width]; ring
  rw [period, hw, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [c, G, width_sq]
  push_cast
  congr 2
  ring

/-- Equation (5). -/
theorem parity_error {m : ℕ} {A : ℝ} (hm : 1 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) (r : ℤ) :
    |(∑' j : ℤ, c A (2 * j + r)) - 1| ≤ eta m := by
  rw [parity_identity]
  exact period_width_error hm hA hAm _

section Mass

theorem gaussian_antitone {a : ℝ} (ha : 0 < a) :
    AntitoneOn (fun x : ℝ => exp (-a * x ^ 2)) (Set.Ici 0) := by
  intro x hx y _ hxy
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2)
    (neg_nonpos.mpr ha.le))

theorem gaussian_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => exp (-a * (n : ℝ) ^ 2)) := by
  have h := (gaussian_antitone ha).summable_of_integrableOn_Ioi_zero
    (integrable_exp_neg_mul_sq ha).integrableOn (fun _ _ => (exp_pos _).le)
  apply Summable.of_nat_of_neg <;> simpa only [Int.cast_neg, neg_sq, Int.cast_natCast] using h

theorem G_summable {s : ℝ} (hs : 0 < s) (y : ℝ) :
    Summable (fun u : ℤ => G s y u) := by
  have h := (gaussian_summable (show 0 < π / (2 * s ^ 2) by positivity)).mul_left
    (exp (π * y ^ 2 / s ^ 2))
  refine h.of_nonneg_of_le (fun i => (G_pos _ _ _).le) ?_
  intro i
  rw [G, ← exp_add, exp_le_exp]
  field_simp
  nlinarith [mul_nonneg pi_pos.le (sq_nonneg ((i : ℝ) - 2 * y))]

theorem c_summable {A : ℝ} (hA : 0 < A) : Summable (c A) := by
  refine ((gaussian_summable (show 0 < π / (3 * A ^ 2) by positivity)).mul_left
    (2 / (√3 * A))).congr ?_
  intro u
  rw [c]
  congr 2
  ring

theorem G_le_one (s y x : ℝ) : G s y x ≤ 1 := by
  rw [G, exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (sq_nonneg _)) (sq_nonneg _)

theorem refinement_summable {A : ℝ} (hA : 0 < A) (s x y : ℝ) :
    Summable (fun u : ℤ => c A u * G s (y + u * (s / A)) x) :=
  (c_summable hA).of_nonneg_of_le (fun u => mul_nonneg (c_pos hA u).le (G_pos _ _ _).le)
    (fun u => mul_le_of_le_one_right (c_pos hA u).le (G_le_one _ _ _))

theorem tail_integral {a : ℝ} (ha : 0 < a) :
    (∑' n : ℕ, tail a n) ≤ √(π / a) / 2 := by
  have h := (gaussian_antitone ha).tsum_add_one_le_integral
    (integrable_exp_neg_mul_sq ha).integrableOn (fun _ _ => (exp_pos _).le)
  simpa only [Nat.cast_add, Nat.cast_one, integral_gaussian_Ioi, tail] using h

/-- Uniform mass bound for every positive width, including widths below one.
Use the integral test on the frequency side, where the shift has disappeared. -/
theorem G_mass {s : ℝ} (hs : 0 < s) (y : ℝ) :
    (∑' u : ℤ, G s y u) ≤ 1 + s := by
  have ht := tail_integral (show 0 < π * s ^ 2 by positivity)
  rw [show π / (π * s ^ 2) = (s ^ 2)⁻¹ by field_simp [pi_pos.ne'],
    sqrt_inv, sqrt_sq hs.le] at ht
  have h : period s y - 1 ≤ s⁻¹ :=
    (le_abs_self _).trans ((period_error_le_tail hs y).trans (by linarith))
  rw [period, one_div, inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ hs] at h
  simpa only [add_mul, inv_mul_cancel₀ hs.ne', one_mul] using h

end Mass

section Stability

theorem abs_sum_le {ι : Type*} {f : ι → ℝ} (hf : Summable f) :
    |∑' i, f i| ≤ ∑' i, |f i| := by
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf.norm

/-- Nonnegative majorant used to justify changing the order of summation. -/
def majorant (s : ℝ) (z : ℤ → ℝ) (f : ℤ → ℝ) (u x : ℤ) : ℝ := |f u| * G s (z u) x

theorem majorant_summable {s : ℝ} (hs : 0 < s) (z : ℤ → ℝ) {f : ℤ → ℝ}
    (hf : Summable f) : Summable (Function.uncurry (majorant s z f)) := by
  apply (summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _) (G_pos _ _ _).le)).mpr
  refine ⟨fun u => (G_summable hs (z u)).mul_left |f u|, ?_⟩
  refine (hf.abs.mul_right (1 + s)).of_nonneg_of_le (fun _ => tsum_nonneg
    (fun _ => mul_nonneg (abs_nonneg _) (G_pos _ _ _).le)) ?_
  intro u
  simp only [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (G_mass hs _) (abs_nonneg _)

theorem majorant_bound {s : ℝ} (hs : 0 < s) (z : ℤ → ℝ) {f : ℤ → ℝ}
    (hf : Summable f) :
    (∑' x : ℤ, ∑' u : ℤ, majorant s z f u x) ≤ (∑' u : ℤ, |f u|) * (1 + s) := by
  have h := majorant_summable hs z hf
  rw [h.tsum_comm, ← tsum_mul_right]
  refine h.prod.tsum_le_tsum ?_ (hf.abs.mul_right _)
  intro u
  simp only [Function.uncurry_apply_pair, majorant, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (G_mass hs _) (abs_nonneg _)

theorem weighted_summable (s : ℝ) (z : ℤ → ℝ) {f : ℤ → ℝ} (hf : Summable f) (x : ℝ) :
    Summable (fun u : ℤ => f u * G s (z u) x) := by
  apply Summable.of_norm
  refine hf.abs.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro u
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G_pos _ _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (G_le_one _ _ _)

theorem eta_pos (m : ℕ) : 0 < eta m := by unfold eta; positivity

/-- Equation (7) for any summable mask with the error in (6). The first
conclusion records absolute convergence of the error series. -/
theorem refinement_l1 {m : ℕ} {A s : ℝ} (hm : 1 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) (hs : 0 < s) (y : ℝ) {b : ℤ → ℝ}
    (hb : Summable b) (hbc : (∑' u : ℤ, |b u - c A u|) ≤ 5 * eta m) :
    let err := fun x : ℤ => |G (2 * s) y x - ∑' u : ℤ, b u * G s (y + u * (s / A)) x|
    Summable err ∧ (∑' x, err x) ≤ 7 * eta m * (1 + s) := by
  let z (u : ℤ) := y + u * (s / A)
  let err := fun x : ℤ => |G (2 * s) y x - ∑' u : ℤ, b u * G s (z u) x|
  let f (u : ℤ) := b u - c A u
  have hf : Summable f := hb.sub (c_summable hA)
  have ht : 0 < 2 * s := by positivity
  have hG := (G_summable ht y).mul_left (eta m)
  have hM : Summable (fun x => ∑' u, majorant s z f u x) :=
    (majorant_summable hs z hf).prod_symm.prod
  have hle (x : ℤ) : err x ≤ eta m * G (2 * s) y x + ∑' u, majorant s z f u x := by
    have he : (∑' u : ℤ, b u * G s (z u) x) =
        (∑' u : ℤ, c A u * G s (z u) x) + ∑' u : ℤ, f u * G s (z u) x := by
      rw [← (weighted_summable s z (c_summable hA) x).tsum_add (weighted_summable s z hf x)]
      apply tsum_congr
      intro u
      rw [← add_mul, show c A u + f u = b u by unfold f; ring]
    unfold err
    rw [he, abs_sub_comm, add_sub_right_comm]
    refine (abs_add_le _ _).trans (add_le_add (refinement_error hm hA hAm hs x y) ?_)
    simpa only [majorant, abs_mul, abs_of_pos (G_pos _ _ _)] using
      abs_sum_le (weighted_summable s z hf x)
  have he : Summable err := (hG.add hM).of_nonneg_of_le (fun _ => abs_nonneg _) hle
  refine ⟨he, (he.tsum_le_tsum hle (hG.add hM)).trans ?_⟩
  rw [hG.tsum_add hM, tsum_mul_left]
  refine (add_le_add (mul_le_mul_of_nonneg_left (G_mass ht y) (eta_pos m).le)
    (majorant_bound hs z hf)).trans ?_
  have hb' : (∑' u, |f u|) * (1 + s) ≤ 5 * eta m * (1 + s) :=
    mul_le_mul_of_nonneg_right hbc (by positivity)
  nlinarith [eta_pos m]

end Stability

section Correction

/-- The sum over a residue class modulo two. -/
def branch (d : ℤ → ℝ) (r : ℤ) : ℝ := ∑' j : ℤ, d (2 * j + r)

theorem branch_injective (r : ℤ) : Function.Injective (fun j : ℤ => 2 * j + r) := by
  intro j k h
  dsimp at h
  omega

theorem branch_summable {d : ℤ → ℝ} (hd : Summable d) (r : ℤ) :
    Summable (fun j : ℤ => d (2 * j + r)) := hd.comp_injective (branch_injective r)

theorem branch_error {d f : ℤ → ℝ} (hd : Summable d) (hf : Summable f) (r : ℤ) :
    |branch d r - branch f r| ≤ ∑' u : ℤ, |d u - f u| := by
  have h := (branch_summable hd r).sub (branch_summable hf r)
  rw [branch, branch, ← (branch_summable hd r).tsum_sub (branch_summable hf r)]
  exact (abs_sum_le h).trans (h.abs.tsum_le_tsum_of_inj _ (branch_injective r)
    (fun _ _ => abs_nonneg _) (fun _ => le_rfl) (hd.sub hf).abs)

/-- A point mass at a designated index. -/
def spike (r : ℤ) (w : ℝ) (u : ℤ) := if u = r then w else 0

theorem spike_summable (r : ℤ) (w : ℝ) : Summable (spike r w) := by
  refine summable_of_ne_finset_zero (s := {r}) ?_
  intro u hu
  simp [spike, show u ≠ r by simpa using hu]

theorem spike_sum (r : ℤ) (w : ℝ) : (∑' u, spike r w u) = w := by
  simp [spike]

theorem spike_mass (r : ℤ) (w : ℝ) : (∑' u, |spike r w u|) = |w| := by
  simp [spike, apply_ite (abs : ℝ → ℝ)]

/-- Change only the coefficients at the origin and its right neighbor. -/
def correct (d : ℤ → ℝ) (u : ℤ) : ℝ :=
  d u + spike 0 (1 - branch d 0) u + spike 1 (1 - branch d 1) u

theorem correct_summable {d : ℤ → ℝ} (hd : Summable d) : Summable (correct d) :=
  (hd.add (spike_summable 0 _)).add (spike_summable 1 _)

theorem correct_parity {d : ℤ → ℝ} (hd : Summable d) {r : ℤ} (hr : r = 0 ∨ r = 1) :
    branch (correct d) r = 1 := by
  have h (j : ℤ) : correct d (2 * j + r) = d (2 * j + r) + spike 0 (1 - branch d r) j := by
    by_cases hj : j = 0
    · rcases hr with rfl | rfl <;> simp [correct, spike, hj]
    · simp [correct, spike, hj, show 2 * j + r ≠ 0 by omega, show 2 * j + r ≠ 1 by omega]
  unfold branch
  simp_rw [h]
  rw [(branch_summable hd r).tsum_add (spike_summable 0 _), spike_sum]
  unfold branch
  ring

theorem correction_size {m : ℕ} {A : ℝ} (hm : 1 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) {d : ℤ → ℝ} (hd : Summable d)
    (he : (∑' u : ℤ, |d u - c A u|) ≤ eta m) (r : ℤ) :
    |1 - branch d r| ≤ 2 * eta m := by
  rw [abs_sub_comm, two_mul]
  exact (abs_sub_le _ (branch (c A) r) _).trans (add_le_add
    ((branch_error hd (c_summable hA) r).trans he) (parity_error hm hA hAm r))

theorem mass_add_le {d f : ℤ → ℝ} (hd : Summable d) (hf : Summable f) :
    (∑' u : ℤ, |d u + f u|) ≤ (∑' u : ℤ, |d u|) + ∑' u : ℤ, |f u| := by
  rw [← hd.abs.tsum_add hf.abs]
  exact (hd.add hf).abs.tsum_le_tsum (fun _ => abs_add_le _ _) (hd.abs.add hf.abs)

theorem correct_error {m : ℕ} {A : ℝ} (hm : 1 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) {d : ℤ → ℝ} (hd : Summable d)
    (he : (∑' u : ℤ, |d u - c A u|) ≤ eta m) :
    (∑' u : ℤ, |correct d u - c A u|) ≤ 5 * eta m := by
  have h0 := spike_summable 0 (1 - branch d 0)
  have h1 := spike_summable 1 (1 - branch d 1)
  have h := hd.sub (c_summable hA)
  have hh (u : ℤ) : correct d u - c A u = d u - c A u + spike 0 (1 - branch d 0) u +
      spike 1 (1 - branch d 1) u := by unfold correct; ring
  simp_rw [hh]
  refine (mass_add_le (h.add h0) h1).trans ((add_le_add_left (mass_add_le h h0) _).trans ?_)
  rw [spike_mass, spike_mass]
  linarith [correction_size hm hA hAm hd he 0, correction_size hm hA hAm hd he 1]

theorem c_mass {m : ℕ} {A : ℝ} (hm : 1 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) : (∑' u : ℤ, c A u) ≤ 2 + 2 * eta m := by
  have h : (∑' u : ℤ, c A u) = 2 * period (width (2 * A)) 0 := by
    rw [period, ← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro u
    rw [c, G, width_sq, sub_zero, show 3 * (2 * A) ^ 2 / 4 = 3 * A ^ 2 by ring, ← mul_assoc]
    rw [width]
    ring
  have h' := period_width_error hm (show 0 < 2 * A by positivity) (by nlinarith) 0
  rw [h]
  linarith [(le_abs_self _).trans h']

theorem correct_mass {m : ℕ} {A : ℝ} (hm : 1 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) {d : ℤ → ℝ} (hd : Summable d)
    (he : (∑' u : ℤ, |d u - c A u|) ≤ eta m) :
    (∑' u : ℤ, |correct d u|) ≤ 2 + 7 * eta m := by
  have hc := c_summable hA
  have hb := correct_summable hd
  have h := mass_add_le (hb.sub hc) hc
  simp only [sub_add_cancel, abs_of_pos (c_pos hA _)] at h
  linarith [correct_error hm hA hAm hd he, c_mass hm hA hAm]

theorem eta_small {m : ℕ} (hm : 1 ≤ m) : 2 + 7 * eta m ≤ 3 := by
  have h : (2 : ℝ) ^ 3 ≤ 2 ^ (3 * m) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h' : eta m ≤ ((2 : ℝ) ^ 3)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr h
  linarith

end Correction

section Truncation

/-- Unit in the last place for the uncorrected mask. -/
def delta (m : ℕ) : ℝ := ((2 : ℝ) ^ (4 * m))⁻¹

theorem delta_pos (m : ℕ) : 0 < delta m := by unfold delta; positivity

/-- The discarded part of a mask of radius `K`. -/
def outside (K : ℕ) (f : ℤ → ℝ) (u : ℤ) :=
  if u.natAbs ≤ K then 0 else f u

theorem outside_summable (K : ℕ) {f : ℤ → ℝ} (hf : Summable f) :
    Summable (outside K f) := by
  apply Summable.of_norm
  refine hf.norm.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro u
  unfold outside
  split <;> simp

/-- Both discarded tails of an even mask are equal. -/
theorem outside_sum (K : ℕ) {f : ℤ → ℝ} (hf : Summable f) (he : ∀ u, f (-u) = f u) :
    (∑' u : ℤ, outside K f u) = 2 * ∑' n : ℕ, f (n + K + 1) := by
  have hs := outside_summable K hf
  have hp := (summable_int_iff_summable_nat_and_neg.mp hs).1
  have hn := (summable_int_iff_summable_nat_and_neg.mp hs).2
  have he' (j : ℕ) : outside K f (-j) = outside K f j := by simp [outside, he]
  have hz : outside K f 0 = 0 := by simp [outside]
  rw [Summable.tsum_of_nat_of_neg hp hn, hz, sub_zero]
  simp_rw [he']
  rw [← two_mul, ← hp.sum_add_tsum_nat_add (K + 1)]
  have h0 : ∑ i ∈ Finset.range (K + 1), outside K f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_range] at hi
    simp [outside, show i ≤ K by omega]
  rw [h0, zero_add]
  congr 1
  apply tsum_congr
  intro i
  rw [outside, if_neg (by omega)]
  push_cast
  rw [add_assoc]

theorem c_prefactor_le_one {m : ℕ} {A : ℝ} (hm : 1 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) : 2 / (√3 * A) ≤ 1 := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have h : 1 ≤ width A := by nlinarith [width_sq A, width_pos hA]
  rw [div_le_iff₀ (by positivity : 0 < √3 * A)]
  unfold width at h
  linarith

/-- At distance `n+1` beyond the cutoff, the linear term in the square gives
at least two further bits of decay per step. -/
theorem c_tail_term {m K : ℕ} {A : ℝ} (hm : 1 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) (hK : (K : ℝ) = A ^ 2) (n : ℕ) :
    c A (n + K + 1) ≤ delta m * (1 / 4) * (1 / 4) ^ n := by
  have h : ((4 * m + 2 + 2 * n : ℕ) : ℝ) ≤
      π * ((n : ℝ) + K + 1) ^ 2 / (3 * A ^ 2) := by
    push_cast
    rw [hK]
    calc
      _ ≤ ((n : ℝ) + A ^ 2 + 1) ^ 2 / A ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hAm (sq_nonneg A), sq_nonneg ((n : ℝ) + 1)]
      _ ≤ _ := by
        field_simp
        exact pi_gt_three.le
  rw [c]
  push_cast
  rw [neg_mul, neg_div]
  refine (mul_le_of_le_one_left (exp_pos _).le (c_prefactor_le_one hm hA hAm)).trans
    ((exp_neg_le_two_pow_inv h).trans ?_)
  rw [delta, pow_add, pow_add, pow_mul (2 : ℝ) 2, mul_inv, mul_inv, ← inv_pow]
  norm_num
  rw [one_div, inv_pow]

/-- The complete discarded tail is bounded without an improper-integral
estimate. This uses a geometric ratio of one quarter. -/
theorem c_tail_bound {m K : ℕ} {A : ℝ} (hm : 1 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) (hK : (K : ℝ) = A ^ 2) :
    (∑' u : ℤ, outside K (c A) u) ≤ delta m := by
  have hc := c_summable hA
  rw [outside_sum K hc (fun u => by simp only [c, Int.cast_neg, neg_sq])]
  have hq : Summable (fun n : ℕ => ((1 : ℝ) / 4) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ht : Summable (fun n : ℕ => c A (n + K + 1)) :=
    hc.comp_injective (i := fun n : ℕ => (n : ℤ) + K + 1) (by intro i j hij; dsimp at hij; omega)
  refine (mul_le_mul_of_nonneg_left (ht.tsum_le_tsum (c_tail_term hm hA hAm hK)
    (hq.mul_left _)) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  linarith [delta_pos m]

end Truncation

section Finite

/-- A mask supported on the integer interval from `-K` to `K`. -/
def Supported (K : ℕ) (f : ℤ → ℝ) : Prop := ∀ u, K < u.natAbs → f u = 0

theorem Supported.off {K : ℕ} {f : ℤ → ℝ} (hf : Supported K f) (u : ℤ)
    (hu : u ∉ Finset.Icc (-(K : ℤ)) K) : f u = 0 := by
  simp only [Finset.mem_Icc] at hu
  exact hf u (by omega)

theorem Supported.summable {K : ℕ} {f : ℤ → ℝ} (hf : Supported K f) : Summable f :=
  summable_of_ne_finset_zero hf.off

theorem Supported.sum {K : ℕ} {f : ℤ → ℝ} (hf : Supported K f) :
    (∑' u : ℤ, f u) = ∑ u ∈ Finset.Icc (-(K : ℤ)) K, f u := tsum_eq_sum hf.off

theorem Supported.correct {K : ℕ} {d : ℤ → ℝ} (hd : Supported K d) (hK : 1 ≤ K) :
    Supported K (correct d) := by
  intro u hu
  simp [Gaussian.correct, spike, hd u hu, show u ≠ 0 by omega, show u ≠ 1 by omega]

theorem Supported.branch {K : ℕ} {d : ℤ → ℝ} (hd : Supported K d)
    {r : ℤ} (hr : r = 0 ∨ r = 1) : Supported K (fun j => d (2 * j + r)) := by
  intro j hj
  exact hd _ (by omega)

theorem size_budget {m K : ℕ} (hm : 10 ≤ m) (hK : K ≤ 16 * m) :
    2 * K + 2 ≤ 2 ^ m := by
  have h : 32 * m + 2 ≤ 2 ^ m := by
    clear hK
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ]
      omega
  omega

theorem rounding_budget {m K : ℕ} (hm : 10 ≤ m) (hK : K ≤ 16 * m) :
    (2 * (K : ℝ) + 2) * delta m ≤ eta m := by
  have h : 2 * (K : ℝ) + 2 ≤ 2 ^ m := by exact_mod_cast size_budget hm hK
  refine (mul_le_mul_of_nonneg_right h (delta_pos m).le).trans ?_
  rw [eta, delta, show 4 * m = m + 3 * m by omega, pow_add, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Any pointwise approximation at the specified precision suffices. -/
theorem mask_error {m K : ℕ} {A : ℝ} (hm : 10 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) (hK : (K : ℝ) = A ^ 2) (hKm : K ≤ 16 * m)
    {d : ℤ → ℝ} (hd : Supported K d) (he : ∀ u : ℤ, u.natAbs ≤ K → |d u - c A u| ≤ delta m) :
    (∑' u : ℤ, |d u - c A u|) ≤ eta m := by
  let D (u : ℤ) := if u.natAbs ≤ K then delta m else 0
  have hD : Supported K D := fun u hu => if_neg (not_le.mpr hu)
  have hs := outside_summable K (c_summable hA)
  have hle (u : ℤ) : |d u - c A u| ≤ D u + outside K (c A) u := by
    by_cases hu : u.natAbs ≤ K
    · simpa [D, outside, hu] using he u hu
    · simp [D, outside, hu, hd u (lt_of_not_ge hu), abs_of_pos (c_pos hA u)]
  refine ((hd.summable.sub (c_summable hA)).abs.tsum_le_tsum hle
    (hD.summable.add hs)).trans ?_
  rw [hD.summable.tsum_add hs, hD.sum]
  have hsum : (∑ u ∈ Finset.Icc (-(K : ℤ)) K, D u) = (2 * (K : ℝ) + 1) * delta m := by
    rw [Finset.sum_congr rfl (g := fun _ : ℤ => delta m) (by
      intro u hu
      simp only [Finset.mem_Icc] at hu
      exact if_pos (by omega)), Finset.sum_const, nsmul_eq_mul, Int.card_Icc,
      show ((K : ℤ) + 1 - -K).toNat = 2 * K + 1 by omega]
    push_cast
    rfl
  rw [hsum]
  linarith [c_tail_bound (by omega : 1 ≤ m) hA hAm hK, rounding_budget hm hKm]

private theorem product_error {r g R G e : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (he : e ≤ 1)
    (hR : |R - r| ≤ e) (hG : |G - g| ≤ e) :
    |2 * R * G - 2 * r * g| ≤ 6 * e := by
  have h : |R| ≤ 2 := by
    rw [abs_le] at hR ⊢
    constructor <;> linarith
  rw [show 2 * R * G - 2 * r * g = 2 * R * (G - g) + 2 * (R - r) * g by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [mul_le_mul h hG (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    mul_le_mul hR hg' hg ((abs_nonneg _).trans hR)]

theorem maskApprox_error {K : ℕ} {A : ℝ} (hA : 0 < A) (hK : (K : ℝ) = A ^ 2)
    (u : ℤ) (t : ℕ) : |(maskApprox K u t : ℝ) - c A u| ≤ 6 * (1 / 2 : ℝ) ^ t := by
  have hK' : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
    intro h
    rw [h, Nat.cast_zero] at hK
    nlinarith)
  have hp : (0 : ℚ) < 3 * K := by positivity
  have hq : (1 : ℝ) ≤ (↑((3 : ℚ) * K : ℚ) : ℝ) := by
    push_cast
    linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK']
  have hw : (0 : ℚ) ≤ (u : ℚ) ^ 2 / (3 * K) := by positivity
  have hg : exp (-π * (↑((u : ℚ) ^ 2 / (3 * K) : ℚ) : ℝ)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr pi_pos.le) (Rat.cast_nonneg.mpr hw))
  have hh := product_error (by positivity)
    (inv_le_one_of_one_le₀ (one_le_sqrt.mpr hq)) (exp_nonneg _) hg
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := t))
    (Constants.invSqrtApprox_error hp t) (Exponentials.gaussian_error hw t)
  rw [maskApprox, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat]
  have hc : c A u = 2 * (√(↑((3 : ℚ) * K : ℚ) : ℝ))⁻¹ *
      exp (-π * (↑((u : ℚ) ^ 2 / (3 * K) : ℚ) : ℝ)) := by
    rw [c]
    push_cast
    rw [hK, sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), sqrt_sq hA.le, div_eq_mul_inv,
      mul_div_assoc]
  rw [hc]
  exact hh

theorem gridNumerator_error (m : ℕ) (q : ℚ) :
    |(gridNumerator m q : ℝ) / 2 ^ (4 * m) - (q : ℝ)| ≤ delta m / 2 := by
  have h := (Rat.cast_le (K := ℝ)).mpr (abs_sub_round ((2 : ℚ) ^ (4 * m) * q))
  change (↑|(2 : ℚ) ^ (4 * m) * q - (gridNumerator m q : ℚ)| : ℝ) ≤ _ at h
  push_cast at h
  have hp : (0 : ℝ) < 2 ^ (4 * m) := by positivity
  rw [abs_sub_comm, sub_div' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp,
    delta, div_mul_eq_mul_div, inv_mul_cancel₀ hp.ne', mul_comm (q : ℝ)]
  exact h

/-- The scale argument is retained in the real-valued interface.
All arithmetic for the coefficients themselves uses `m`, `K` and `u`. -/
def rounded (m K : ℕ) (_A : ℝ) (u : ℤ) : ℝ := (roundedRat m K u : ℝ)

theorem rounded_supported (m K : ℕ) (A : ℝ) : Supported K (rounded m K A) := by
  intro u hu
  simp [rounded, roundedRat, not_le.mpr hu]

theorem rounded_error {m K : ℕ} {A : ℝ} (hA : 0 < A) (hK : (K : ℝ) = A ^ 2)
    (u : ℤ) (hu : u.natAbs ≤ K) : |rounded m K A u - c A u| ≤ delta m := by
  rw [rounded, roundedRat, if_pos hu, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
    Rat.cast_ofNat]
  refine (abs_sub_le _ (maskApprox K u (4 * m + 6) : ℝ) _).trans
    ((add_le_add (gridNumerator_error m _) (maskApprox_error hA hK u _)).trans ?_)
  have h : (1 / 2 : ℝ) ^ (4 * m + 6) = delta m / 64 := by
    rw [pow_add, div_pow, one_pow, one_div, delta]
    ring
  rw [h]
  linarith [delta_pos m]

theorem rounded_l1 {m K : ℕ} {A : ℝ} (hm : 10 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) (hK : (K : ℝ) = A ^ 2) (hKm : K ≤ 16 * m) :
    (∑' u : ℤ, |rounded m K A u - c A u|) ≤ eta m :=
  mask_error hm hA hAm hK hKm (rounded_supported m K A) (rounded_error hA hK)

end Finite

section Dyadic

/-- A dyadic grid with denominator `2^(4m)`. -/
def OnGrid (m : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, x = (z : ℝ) / 2 ^ (4 * m)

theorem OnGrid.zero (m : ℕ) : OnGrid m 0 := ⟨0, by simp⟩

theorem OnGrid.one (m : ℕ) : OnGrid m 1 :=
  ⟨2 ^ (4 * m), by push_cast; rw [div_self (by positivity)]⟩

theorem OnGrid.add {m : ℕ} {x y : ℝ} (hx : OnGrid m x) (hy : OnGrid m y) :
    OnGrid m (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by rw [Int.cast_add, add_div]⟩

theorem OnGrid.sub {m : ℕ} {x y : ℝ} (hx : OnGrid m x) (hy : OnGrid m y) :
    OnGrid m (x - y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, by rw [Int.cast_sub, sub_div]⟩

theorem OnGrid.finset {m : ℕ} {f : ℤ → ℝ} (hf : ∀ u, OnGrid m (f u)) (s : Finset ℤ) :
    OnGrid m (∑ u ∈ s, f u) := by
  induction s using Finset.induction_on with
  | empty => simpa using OnGrid.zero m
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a).add ih

theorem OnGrid.branch {m K : ℕ} {d : ℤ → ℝ} (hd : Supported K d)
    (hg : ∀ u, OnGrid m (d u)) {r : ℤ} (hr : r = 0 ∨ r = 1) :
    OnGrid m (branch d r) := by
  rw [Gaussian.branch, (hd.branch hr).sum]
  exact OnGrid.finset (fun j => hg (2 * j + r)) _

theorem OnGrid.spike {m : ℕ} {w : ℝ} (hw : OnGrid m w) (r u : ℤ) :
    OnGrid m (spike r w u) := by
  unfold Gaussian.spike
  split
  · exact hw
  · exact OnGrid.zero m

theorem OnGrid.correct {m K : ℕ} {d : ℤ → ℝ} (hd : Supported K d)
    (hg : ∀ u, OnGrid m (d u)) (u : ℤ) : OnGrid m (correct d u) := by
  exact ((hg u).add (((OnGrid.one m).sub (OnGrid.branch hd hg (.inl rfl))).spike 0 u)).add
    (((OnGrid.one m).sub (OnGrid.branch hd hg (.inr rfl))).spike 1 u)

theorem rounded_grid (m K : ℕ) (A : ℝ) (u : ℤ) : OnGrid m (rounded m K A u) := by
  unfold rounded roundedRat
  split
  · rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
    exact ⟨_, rfl⟩
  · rw [Rat.cast_zero]
    exact OnGrid.zero m

/-- Finite, exactly normalized dyadic mask. -/
def b (m K : ℕ) (A : ℝ) := correct (rounded m K A)

theorem branchRat_eq (m K : ℕ) (A : ℝ) {r : ℤ} (hr : r = 0 ∨ r = 1) :
    (branchRat m K r : ℝ) = branch (rounded m K A) r := by
  rw [branch, ((rounded_supported m K A).branch hr).sum, branchRat, Rat.cast_sum]
  refine Finset.sum_bij (fun j _ => (j : ℤ) - K) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
    omega
  · intro i _ j _ h
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    exact ⟨(i + K).toNat, Finset.mem_range.mpr (by omega), by omega⟩

/-- The rational implementation computes the mathematically normalized
coefficient exactly, without a real-valued rounding operation. -/
theorem bRat_eq (m K : ℕ) (A : ℝ) (u : ℤ) : (bRat m K u : ℝ) = b m K A u := by
  simp only [bRat, b, correct, spike, Rat.cast_add, apply_ite (Rat.cast : ℚ → ℝ),
    Rat.cast_sub, Rat.cast_one, Rat.cast_zero, branchRat_eq m K A (Or.inl rfl),
    branchRat_eq m K A (Or.inr rfl)]
  rfl

theorem b_grid (m K : ℕ) (A : ℝ) (u : ℤ) : OnGrid m (b m K A u) :=
  OnGrid.correct (rounded_supported m K A) (rounded_grid m K A) u

theorem b_supported {K : ℕ} (hK : 1 ≤ K) (m : ℕ) (A : ℝ) : Supported K (b m K A) :=
  (rounded_supported m K A).correct hK

theorem b_parity (m K : ℕ) (A : ℝ) {r : ℤ} (hr : r = 0 ∨ r = 1) :
    (∑' j : ℤ, b m K A (2 * j + r)) = 1 :=
  correct_parity (rounded_supported m K A).summable hr

theorem b_error {m K : ℕ} {A : ℝ} (hm : 10 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) (hK : (K : ℝ) = A ^ 2) (hKm : K ≤ 16 * m) :
    (∑' u : ℤ, |b m K A u - c A u|) ≤ 5 * eta m :=
  correct_error (by omega) hA hAm (rounded_supported m K A).summable
    (rounded_l1 hm hA hAm hK hKm)

theorem b_mass {m K : ℕ} {A : ℝ} (hm : 10 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) (hK : (K : ℝ) = A ^ 2) (hKm : K ≤ 16 * m) :
    (∑' u : ℤ, |b m K A u|) ≤ 3 :=
  (correct_mass (by omega) hA hAm (rounded_supported m K A).summable
    (rounded_l1 hm hA hAm hK hKm)).trans (eta_small (by omega))

theorem b_numerator {m K : ℕ} {A : ℝ} (hm : 10 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) (hK : (K : ℝ) = A ^ 2) (hKm : K ≤ 16 * m) (u : ℤ) :
    ∃ z : ℤ, b m K A u = (z : ℝ) / 2 ^ (4 * m) ∧ |z| ≤ 3 * 2 ^ (4 * m) := by
  obtain ⟨z, hz⟩ := b_grid m K A u
  have hb : Summable (b m K A) := correct_summable (rounded_supported m K A).summable
  have hle := (hb.abs.le_tsum u (fun _ _ => abs_nonneg _)).trans (b_mass hm hA hAm hK hKm)
  refine ⟨z, hz, ?_⟩
  rw [hz, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (4 * m)),
    div_le_iff₀ (by positivity)] at hle
  exact_mod_cast hle

/-- Equation (6) for the explicit mask, including finite support, both parity
equalities and an integer numerator bound at the common dyadic denominator. -/
theorem finite_mask {m K : ℕ} {A : ℝ} (hm : 10 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) (hK : (K : ℝ) = A ^ 2) (hKm : K ≤ 16 * m) :
    Supported K (b m K A) ∧
    (∀ r : ℤ, r = 0 ∨ r = 1 → (∑' j : ℤ, b m K A (2 * j + r)) = 1) ∧
    (∑' u : ℤ, |b m K A u - c A u|) ≤ 5 * eta m ∧
    (∑' u : ℤ, |b m K A u|) ≤ 3 ∧
    ∀ u : ℤ, ∃ z : ℤ, b m K A u = (z : ℝ) / 2 ^ (4 * m) ∧ |z| ≤ 3 * 2 ^ (4 * m) := by
  have hK' : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
    intro h
    rw [h, Nat.cast_zero] at hK
    nlinarith)
  exact ⟨b_supported hK' m A, fun _ => b_parity m K A, b_error hm hA hAm hK hKm,
    b_mass hm hA hAm hK hKm, b_numerator hm hA hAm hK hKm⟩

/-- Equation (7), now with a finite inner sum and no mask hypothesis. -/
theorem finite_refinement_l1 {m K : ℕ} {A s : ℝ} (hm : 10 ≤ m) (hA : 0 < A)
    (hAm : 4 * (m : ℝ) ≤ A ^ 2) (hK : (K : ℝ) = A ^ 2) (hKm : K ≤ 16 * m)
    (hs : 0 < s) (y : ℝ) :
    let err := fun x : ℤ => |G (2 * s) y x -
      ∑ u ∈ Finset.Icc (-(K : ℤ)) K, b m K A u * G s (y + u * (s / A)) x|
    Summable err ∧ (∑' x, err x) ≤ 7 * eta m * (1 + s) := by
  have hb := (finite_mask hm hA hAm hK hKm).1
  have h := refinement_l1 (by omega) hA hAm hs y hb.summable (b_error hm hA hAm hK hKm)
  have he (x : ℤ) : Supported K (fun u => b m K A u * G s (y + u * (s / A)) x) := by
    intro u hu
    simp only [hb u hu, zero_mul]
  simp_rw [(he _).sum] at h
  exact h

end Dyadic

end DLog.Gaussian
