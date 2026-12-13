import Mathlib

/-!
# Error bounds for the truncated Gaussian computation

Write `ℓ` for the integer precision parameter λ. The estimates distinguish
the initial window error, the weighted lattice tail, and the error from
approximating and rounding the scalar factors. Complex dyadics are rounded
down in each component, including for negative values.
-/

namespace DLog.Precision

open Finset Real

noncomputable section

variable {b D ℓ : ℕ} {R : ℝ} {ι : Type*}

/-- A tolerance of one unit at binary precision `n`. -/
def eps (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem eps_anti {i j : ℕ} (h : i ≤ j) : eps j ≤ eps i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem eps_strict {i j : ℕ} (h : i < j) : eps j < eps i :=
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h

theorem eps_le_one (n : ℕ) : eps n ≤ 1 := by
  simpa [eps] using eps_anti (Nat.zero_le n)

theorem scale_eps {i j k : ℕ} (h : j = i + k) :
    (2 : ℝ) ^ i * eps j = eps k := by
  unfold eps
  rw [h, pow_add, ← mul_assoc, ← mul_pow]
  norm_num

theorem scale_eps_le {i j k : ℕ} (h : i + k ≤ j) :
    (2 : ℝ) ^ i * eps j ≤ eps k :=
  (mul_le_mul_of_nonneg_left (eps_anti h) (by positivity : 0 ≤ (2 : ℝ) ^ i)).trans_eq
    (scale_eps rfl)

/-- The numerical precision from the dyadic grid size. -/
def bits (b D : ℕ) := b + D * Nat.clog 2 (128 * (b + 1))

theorem base_le_bits (b D : ℕ) : b ≤ bits b D := Nat.le_add_right _ _

theorem dimension_le_of {k : ℕ} (hm : 2 * (D + 1) ≤ 2 ^ k) (hl : D * k ≤ ℓ) :
    (2 * √D) ^ D ≤ (2 : ℝ) ^ ℓ := by
  have hs : √D ≤ (D : ℝ) + 1 := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg (D : ℝ)]⟩
  have hu : 2 * √D ≤ (2 : ℝ) ^ k := by
    refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    exact_mod_cast hm
  refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) (sqrt_nonneg _)) hu D).trans ?_
  rw [← pow_mul, Nat.mul_comm k D]
  exact pow_le_pow_right₀ (by norm_num) hl

theorem dimension_bound (hD : D ≤ 2 * b) :
    (2 * √D) ^ D ≤ (2 : ℝ) ^ bits b D :=
  dimension_le_of (k := Nat.clog 2 (128 * (b + 1)))
    (le_trans (by omega : 2 * (D + 1) ≤ 128 * (b + 1)) (Nat.le_pow_clog (by decide) _))
    (Nat.le_add_left _ _)

/-- Convert the polynomial per-coordinate count and absolute weight budget
to the exponential form used by the precision estimates. -/
theorem expansion_bound (b D : ℕ) :
    (128 * (b + 1)) ^ (3 * D) ≤ (2 : ℕ) ^ (3 * bits b D) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (128 * (b + 1))
  refine (Nat.pow_le_pow_left h (3 * D)).trans ?_
  rw [← pow_mul, Nat.mul_comm _ (3 * D), Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3 (Nat.le_add_left _ _))

section Nodes

/-- The chosen precision is at most the square of `m = 128 (b + 1)`. -/
theorem bits_le_sq (hD : D ≤ 2 * b) : bits b D ≤ (128 * (b + 1)) ^ 2 := by
  let m := 128 * (b + 1)
  have hk : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hd : D + 1 ≤ m := by unfold m; omega
  have hb : b ≤ m := by unfold m; omega
  calc
    _ ≤ m + D * m := Nat.add_le_add hb (Nat.mul_le_mul_left _ hk)
    _ = (D + 1) * m := by ring
    _ ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hd

theorem exp_pi_le : exp π ≤ 81 := by
  have h := exp_nat_mul 1 4
  rw [mul_one, Nat.cast_ofNat] at h
  calc
    _ ≤ exp 4 := exp_le_exp.mpr pi_lt_four.le
    _ = exp 1 ^ 4 := h
    _ ≤ 3 ^ 4 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
    _ = 81 := by norm_num

theorem width_le_sq {m : ℕ} (hm : 16 ≤ m) (hD : 1 ≤ D) (hd : D + 1 ≤ m)
    (hl : ℓ ≤ m ^ 2) (hR : R ^ 2 = 64 * (ℓ : ℝ)) :
    2 * max (√D) (R / √D) ≤ (m : ℝ) ^ 2 := by
  have hm' : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hd' : (D : ℝ) + 1 ≤ m := by exact_mod_cast hd
  have hl' : (ℓ : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hl
  have hs : 1 ≤ √D := one_le_sqrt.mpr (by exact_mod_cast hD)
  have hr : R ≤ 8 * (m : ℝ) := by nlinarith
  have hu : max (√D) (R / √D) ≤ 8 * (m : ℝ) := by
    refine max_le (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      ((div_le_iff₀ (zero_lt_one.trans_le hs)).mpr ?_)
    · nlinarith
    · exact hr.trans (le_mul_of_one_le_right (by positivity) hs)
  nlinarith

theorem nodes_le_of {k : ℕ} {θ : ℝ} (hD : 1 ≤ D) (hl : D * k ≤ ℓ)
    (hd : (D : ℝ) + 1 ≤ 2 ^ k) (he : exp π ≤ 2 ^ k)
    (ht : 0 ≤ θ) (hw : 2 * θ ≤ ((2 : ℝ) ^ k) ^ 2) :
    ((D : ℝ) + 1) * exp (π * D) * (2 * θ) ^ D ≤ 2 ^ (4 * ℓ) := by
  rw [mul_comm π _, exp_nat_mul]
  have hx := pow_le_pow_left₀ (exp_pos _).le he D
  have hy := pow_le_pow_left₀ (by positivity) hw D
  refine (mul_le_mul (mul_le_mul hd hx (by positivity) (by positivity))
    hy (by positivity) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith [Nat.mul_le_mul_right k hD]

/-- The complete enumeration tree fits in `2^(4ℓ)` nodes with the paper's
precision and radius. The same bound applies to any subset of its leaves. -/
theorem nodes_le (hD : 1 ≤ D) (hd : D ≤ 2 * b) (hR : R ^ 2 = 64 * (bits b D : ℝ)) :
    ((D : ℝ) + 1) * exp (π * D) * (2 * max (√D) (R / √D)) ^ D ≤
      2 ^ (4 * bits b D) := by
  let m := 128 * (b + 1)
  let k := Nat.clog 2 m
  have hm : m ≤ 2 ^ k := Nat.le_pow_clog (by decide) _
  have hm' : (m : ℝ) ≤ 2 ^ k := by exact_mod_cast hm
  have hdim : D + 1 ≤ m := by unfold m; omega
  refine nodes_le_of (k := k) hD (Nat.le_add_left _ _) ?_ ?_
    ((sqrt_nonneg _).trans (le_max_left _ _)) ?_
  · exact_mod_cast hdim.trans hm
  · have h₀ : 81 ≤ m := by unfold m; omega
    exact exp_pi_le.trans (by exact_mod_cast h₀.trans hm)
  · exact (width_le_sq (by unfold m; omega : 16 ≤ m) hD hdim (bits_le_sq hd) hR).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' 2)

end Nodes

/-- At squared radius `64ℓ`, π > 3 and exp(1) > 2 give strict decay. -/
theorem radius_decay (hℓ : 0 < ℓ) (hR : R ^ 2 = 64 * (ℓ : ℝ)) :
    exp (-π * R ^ 2 / 2) < eps (96 * ℓ) := by
  have hp : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  calc
    _ < exp (-((96 * ℓ : ℕ) : ℝ)) := by
      rw [exp_lt_exp, hR]
      push_cast
      nlinarith [mul_lt_mul_of_pos_right pi_gt_three hp]
    _ ≤ _ := by
      rw [exp_neg, eps, one_div, inv_pow, inv_le_inv₀ (exp_pos _) (by positivity)]
      have he := exp_nat_mul 1 (96 * ℓ)
      rw [mul_one] at he
      rw [he]
      exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _

/-- The tail budget uses the total absolute weight, the determinant bound,
the reciprocal covolume bound, and the dimension penalty exactly once. -/
theorem tail_budget (hℓ : 0 < ℓ) (hR : R ^ 2 = 64 * (ℓ : ℝ))
    (hd : (2 * √D) ^ D ≤ (2 : ℝ) ^ ℓ) :
    (2 : ℝ) ^ (3 * ℓ) * (2 ^ (2 * ℓ) * 2 ^ (4 * ℓ) *
      (exp (-π * R ^ 2 / 2) * (2 * √D) ^ D)) < eps (86 * ℓ) := by
  have he := mul_lt_mul_of_pos_right (radius_decay hℓ hR) (by positivity : 0 < (2 : ℝ) ^ ℓ)
  have hu := (mul_le_mul_of_nonneg_left hd (exp_pos (-π * R ^ 2 / 2)).le).trans_lt he
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left hu (by positivity : 0 < (2 : ℝ) ^ (2 * ℓ) * 2 ^ (4 * ℓ)))
    (by positivity : 0 < (2 : ℝ) ^ (3 * ℓ))) ?_
  rw [mul_comm (eps _) _, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add]
  exact scale_eps (by omega)

/-- The full and retained lattice sums can be complex. Each component can
carry an arbitrary phase, provided its lattice tail has the displayed bound. -/
theorem weighted_tail_lt (hℓ : 0 < ℓ) (hR : R ^ 2 = 64 * (ℓ : ℝ))
    (hd : (2 * √D) ^ D ≤ (2 : ℝ) ^ ℓ)
    (s : Finset ι) (w d u full kept : ι → ℂ)
    (hw : ∑ i ∈ s, ‖w i‖ ≤ 2 ^ (3 * ℓ))
    (hdet : ∀ i ∈ s, ‖d i‖ ≤ 2 ^ (2 * ℓ))
    (hu : ∀ i ∈ s, ‖u i‖ ≤ 2 ^ (4 * ℓ))
    (ht : ∀ i ∈ s, ‖full i - kept i‖ ≤ exp (-π * R ^ 2 / 2) * (2 * √D) ^ D) :
    ‖(∑ i ∈ s, w i * d i * u i * full i) -
      ∑ i ∈ s, w i * d i * u i * kept i‖ < eps (86 * ℓ) := by
  rw [← sum_sub_distrib]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans ?_) (tail_budget hℓ hR hd)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub, norm_mul, norm_mul, norm_mul, mul_assoc (‖w i‖), mul_assoc (‖w i‖)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul (hdet i hi) (hu i hi) (norm_nonneg _) (by positivity))
      (ht i hi) (norm_nonneg _) (by positivity)) (norm_nonneg _)

section Dyadic

/-- Integer numerator of the downward approximation with denominator `2 ^ n`. -/
def numerator (n : ℕ) (x : ℝ) : ℤ := ⌊x * 2 ^ n⌋

/-- Recover a complex dyadic from its signed integer components. -/
def decode (n : ℕ) (a b : ℤ) : ℂ :=
  (((a : ℝ) / 2 ^ n : ℝ) : ℂ) + (((b : ℝ) / 2 ^ n : ℝ) : ℂ) * Complex.I

def rounded (n : ℕ) (z : ℂ) : ℂ := decode n (numerator n z.re) (numerator n z.im)

theorem numerator_error (n : ℕ) (x : ℝ) :
    |x - (numerator n x : ℝ) / 2 ^ n| < eps n := by
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  unfold numerator
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (Int.floor_le _))),
    eps, one_div_pow, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp, add_comm]
  exact Int.lt_floor_add_one _

theorem rounded_error (n : ℕ) (z : ℂ) :
    ‖z - rounded n z‖ < 2 * eps n := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [two_mul]
  simpa only [rounded, decode, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, zero_add, add_zero] using
    add_lt_add (numerator_error n z.re) (numerator_error n z.im)

/-- With a common binary precision the final sum needs only two integer sums. -/
theorem rounded_sum (n : ℕ) (s : Finset ι) (z : ι → ℂ) :
    (∑ i ∈ s, rounded n (z i)) =
      decode n (∑ i ∈ s, numerator n (z i).re) (∑ i ∈ s, numerator n (z i).im) := by
  simp only [rounded, decode, sum_add_distrib, Int.cast_sum, sum_div, Complex.ofReal_sum,
    sum_mul]

end Dyadic

section Scalar

/-- A first-order product difference with a bound for one approximate factor. -/
theorem mul_error {x x' y y' : ℂ} {A B e f : ℝ}
    (hx : ‖x‖ ≤ A) (hy' : ‖y'‖ ≤ B) (he : ‖x - x'‖ ≤ e) (hf : ‖y - y'‖ ≤ f) :
    ‖x * y - x' * y'‖ ≤ A * f + e * B := by
  rw [show x * y - x' * y' = x * (y - y') + (x - x') * y' by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul hx hf (norm_nonneg _) ((norm_nonneg _).trans hx))
    (mul_le_mul he hy' (norm_nonneg _) ((norm_nonneg _).trans he))

theorem approx_unit_le_two {x x' : ℂ} {δ : ℝ}
    (hx : ‖x‖ ≤ 1) (he : ‖x - x'‖ ≤ δ) (hδ : δ ≤ 1) : ‖x'‖ ≤ 2 := by
  have h := norm_sub_le_norm_sub_add_norm_sub x' x 0
  rw [sub_zero, sub_zero, norm_sub_rev x' x] at h
  linarith

/-- The reciprocal covolume can be large. Only the Gaussian and the phase
are bounded in modulus by one. -/
theorem triple_error {u g p u' g' p' : ℂ} {U δ : ℝ}
    (hU : 1 ≤ U) (hδ : δ ≤ 1)
    (hu : ‖u‖ ≤ U) (hg : ‖g‖ ≤ 1) (hp : ‖p‖ ≤ 1)
    (eu : ‖u - u'‖ ≤ δ) (eg : ‖g - g'‖ ≤ δ) (ep : ‖p - p'‖ ≤ δ) :
    ‖u * g * p - u' * g' * p'‖ ≤ 7 * U * δ := by
  have hg' := approx_unit_le_two hg eg hδ
  have hp' := approx_unit_le_two hp ep hδ
  have hug : ‖u * g‖ ≤ U := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans hu
  refine (mul_error hug hp' (mul_error hu hg' eu eg) ep).trans ?_
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans eu
  linarith [mul_le_mul_of_nonneg_right hU hδ₀]

/-- The three factor errors, before the final dyadic rounding. -/
theorem product_error (ℓ : ℕ) {a u g p u' g' p' : ℂ}
    (ha : ‖a‖ ≤ 2 ^ (5 * ℓ)) (hu : ‖u‖ ≤ 2 ^ (4 * ℓ))
    (hg : ‖g‖ ≤ 1) (hp : ‖p‖ ≤ 1)
    (eu : ‖u - u'‖ ≤ eps (128 * ℓ)) (eg : ‖g - g'‖ ≤ eps (128 * ℓ))
    (ep : ‖p - p'‖ ≤ eps (128 * ℓ)) :
    ‖a * u * g * p - a * u' * g' * p'‖ ≤ 7 * eps (119 * ℓ) := by
  have h := triple_error (one_le_pow₀ (by norm_num)) (eps_le_one _) hu hg hp eu eg ep
  rw [show a * u * g * p - a * u' * g' * p' =
    a * (u * g * p - u' * g' * p') by ring, norm_mul]
  refine (mul_le_mul ha h (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_assoc 7, mul_left_comm _ 7, ← mul_assoc _ _ (eps _), ← pow_add]
  exact congrArg (fun z => 7 * z) (scale_eps (by omega))

/-- One extra bit of slack allows a strict sum estimate, including empty sums. -/
theorem scalar_error_le (hℓ : 0 < ℓ) {a u g p u' g' p' : ℂ}
    (ha : ‖a‖ ≤ 2 ^ (5 * ℓ)) (hu : ‖u‖ ≤ 2 ^ (4 * ℓ))
    (hg : ‖g‖ ≤ 1) (hp : ‖p‖ ≤ 1)
    (eu : ‖u - u'‖ ≤ eps (128 * ℓ)) (eg : ‖g - g'‖ ≤ eps (128 * ℓ))
    (ep : ‖p - p'‖ ≤ eps (128 * ℓ)) :
    ‖a * u * g * p - rounded (110 * ℓ) (a * u' * g' * p')‖ ≤ eps (101 * ℓ) := by
  have h := product_error ℓ ha hu hg hp eu eg ep
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a * u' * g' * p') _).trans
    ((add_le_add h (rounded_error _ _).le).trans ?_)
  have he : eps (119 * ℓ) ≤ eps (110 * ℓ) := eps_anti (by omega)
  refine le_trans ?_ (scale_eps_le (i := 4) (j := 110 * ℓ) (by omega))
  norm_num
  linarith [eps_pos (110 * ℓ)]

theorem scalar_error_lt (hℓ : 0 < ℓ) {a u g p u' g' p' : ℂ}
    (ha : ‖a‖ ≤ 2 ^ (5 * ℓ)) (hu : ‖u‖ ≤ 2 ^ (4 * ℓ))
    (hg : ‖g‖ ≤ 1) (hp : ‖p‖ ≤ 1)
    (eu : ‖u - u'‖ ≤ eps (128 * ℓ)) (eg : ‖g - g'‖ ≤ eps (128 * ℓ))
    (ep : ‖p - p'‖ ≤ eps (128 * ℓ)) :
    ‖a * u * g * p - rounded (110 * ℓ) (a * u' * g' * p')‖ < eps (100 * ℓ) :=
  (scalar_error_le hℓ ha hu hg hp eu eg ep).trans_lt (eps_strict (by omega))

/-- A finite sum of complex errors controlled with an explicit binary budget. -/
theorem sum_error_le {n k m : ℕ} (s : Finset ι) (f g : ι → ℂ)
    (hc : s.card ≤ 2 ^ k) (he : ∀ i ∈ s, ‖f i - g i‖ ≤ eps n) (h : n = k + m) :
    ‖(∑ i ∈ s, f i) - ∑ i ∈ s, g i‖ ≤ eps m := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum he).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have hc' : (s.card : ℝ) ≤ 2 ^ k := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_right hc' (eps_pos n).le).trans_eq (scale_eps h)

theorem scalar_sum_lt (hℓ : 0 < ℓ) (s : Finset ι) (f g : ι → ℂ)
    (hc : s.card ≤ 2 ^ (7 * ℓ)) (he : ∀ i ∈ s, ‖f i - g i‖ ≤ eps (101 * ℓ)) :
    ‖(∑ i ∈ s, f i) - ∑ i ∈ s, g i‖ < eps (93 * ℓ) :=
  (sum_error_le (m := 94 * ℓ) s f g hc he (by omega)).trans_lt (eps_strict (by omega))

end Scalar

/-- Window, truncation, and numerical error budgets together. -/
theorem budgets_lt (hb : 0 < b) (hbl : b ≤ ℓ) :
    eps (26 * b) + eps (86 * ℓ) + eps (93 * ℓ) < eps (20 * b) := by
  have h₁ : eps (86 * ℓ) ≤ eps (26 * b) := eps_anti (by omega)
  have h₂ : eps (93 * ℓ) ≤ eps (26 * b) := eps_anti (by omega)
  refine lt_of_lt_of_le ?_ (scale_eps_le (i := 2) (j := 26 * b) (by omega))
  norm_num
  linarith [eps_pos (26 * b)]

theorem total_error_lt (hb : 0 < b) (hbl : b ≤ ℓ) {S W T Q : ℂ}
    (hw : ‖S - W‖ ≤ eps (26 * b)) (ht : ‖W - T‖ ≤ eps (86 * ℓ))
    (hq : ‖T - Q‖ ≤ eps (93 * ℓ)) :
    ‖Q - S‖ < eps (20 * b) := by
  rw [norm_sub_rev]
  exact (norm_sub_le_norm_sub_add_norm_sub S T Q).trans_lt
    ((add_le_add ((norm_sub_le_norm_sub_add_norm_sub S W T).trans
      (add_le_add hw ht)) hq).trans_lt (budgets_lt hb hbl))

/-- The outer index chooses a Gaussian product. Its finite inner index set
contains the retained lattice points. The full lattice sum omits all three
outside multipliers (weight, determinant, and reciprocal covolume). -/
structure Expansion (ι : Type*) (κ : ι → Type*) where
  products : Finset ι
  points : ∀ i, Finset (κ i)
  weight : ι → ℂ
  det : ι → ℂ
  recip : ι → ℂ
  full : ι → ℂ
  gauss : ∀ i, κ i → ℂ
  phase : ∀ i, κ i → ℂ
  recipApprox : ι → ℂ
  gaussApprox : ∀ i, κ i → ℂ
  phaseApprox : ∀ i, κ i → ℂ

namespace Expansion

variable {κ : ι → Type*} (E : Expansion ι κ)

def window : ℂ := ∑ i ∈ E.products, E.weight i * E.det i * E.recip i * E.full i

def kept (i : ι) : ℂ := ∑ j ∈ E.points i, E.gauss i j * E.phase i j

def truncated : ℂ :=
  ∑ i ∈ E.products, E.weight i * E.det i * E.recip i * E.kept i

def indices : Finset (Sigma κ) := E.products.sigma E.points

def exactTerm (x : Sigma κ) : ℂ :=
  E.weight x.1 * E.det x.1 * E.recip x.1 * E.gauss x.1 x.2 * E.phase x.1 x.2

def approxTerm (x : Sigma κ) : ℂ :=
  E.weight x.1 * E.det x.1 * E.recipApprox x.1 * E.gaussApprox x.1 x.2 * E.phaseApprox x.1 x.2

/-- Evaluate using two integer accumulators at the same denominator. -/
def output (ℓ : ℕ) : ℂ :=
  decode (110 * ℓ)
    (∑ x ∈ E.indices, numerator (110 * ℓ) (E.approxTerm x).re)
    (∑ x ∈ E.indices, numerator (110 * ℓ) (E.approxTerm x).im)

theorem truncated_eq_sum : E.truncated = ∑ x ∈ E.indices, E.exactTerm x := by
  rw [indices, sum_sigma]
  simp only [truncated, kept, exactTerm, mul_sum, mul_assoc]

theorem output_eq_sum (ℓ : ℕ) :
    E.output ℓ = ∑ x ∈ E.indices, rounded (110 * ℓ) (E.approxTerm x) :=
  (rounded_sum _ _ _).symm

/-- Local hypotheses only. The bounds on the total number of terms, the
combined scalar coefficient and both aggregate errors are derived below. -/
structure Estimates (D ℓ : ℕ) (R : ℝ) : Prop where
  products_le : E.products.card ≤ 2 ^ (3 * ℓ)
  points_le : ∀ i ∈ E.products, (E.points i).card ≤ 2 ^ (4 * ℓ)
  weights_le : ∑ i ∈ E.products, ‖E.weight i‖ ≤ 2 ^ (3 * ℓ)
  det_le : ∀ i ∈ E.products, ‖E.det i‖ ≤ 2 ^ (2 * ℓ)
  recip_le : ∀ i ∈ E.products, ‖E.recip i‖ ≤ 2 ^ (4 * ℓ)
  tail_le : ∀ i ∈ E.products, ‖E.full i - E.kept i‖ ≤ exp (-π * R ^ 2 / 2) * (2 * √D) ^ D
  gauss_le : ∀ i ∈ E.products, ∀ j ∈ E.points i, ‖E.gauss i j‖ ≤ 1
  phase_le : ∀ i ∈ E.products, ∀ j ∈ E.points i, ‖E.phase i j‖ ≤ 1
  recip_error : ∀ i ∈ E.products, ‖E.recip i - E.recipApprox i‖ ≤ eps (128 * ℓ)
  gauss_error : ∀ i ∈ E.products, ∀ j ∈ E.points i,
    ‖E.gauss i j - E.gaussApprox i j‖ ≤ eps (128 * ℓ)
  phase_error : ∀ i ∈ E.products, ∀ j ∈ E.points i,
    ‖E.phase i j - E.phaseApprox i j‖ ≤ eps (128 * ℓ)

namespace Estimates

variable {E} (h : E.Estimates D ℓ R)

include h

theorem count_le : E.indices.card ≤ 2 ^ (7 * ℓ) := by
  rw [indices, card_sigma]
  refine (sum_le_sum h.points_le).trans ?_
  rw [sum_const, smul_eq_mul]
  refine (Nat.mul_le_mul_right _ h.products_le).trans_eq ?_
  rw [← pow_add, show 3 * ℓ + 4 * ℓ = 7 * ℓ by omega]

theorem coeff_le {i : ι} (hi : i ∈ E.products) :
    ‖E.weight i * E.det i‖ ≤ 2 ^ (5 * ℓ) := by
  have hw := (single_le_sum (f := fun i => ‖E.weight i‖) (fun _ _ => norm_nonneg _) hi).trans
    h.weights_le
  rw [norm_mul]
  refine (mul_le_mul hw (h.det_le i hi) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← pow_add, show 3 * ℓ + 2 * ℓ = 5 * ℓ by omega]

theorem tail_lt (hℓ : 0 < ℓ) (hR : R ^ 2 = 64 * (ℓ : ℝ))
    (hd : (2 * √D) ^ D ≤ (2 : ℝ) ^ ℓ) :
    ‖E.window - E.truncated‖ < eps (86 * ℓ) :=
  weighted_tail_lt hℓ hR hd E.products E.weight E.det E.recip E.full E.kept
    h.weights_le h.det_le h.recip_le h.tail_le

theorem rounding_lt (hℓ : 0 < ℓ) : ‖E.truncated - E.output ℓ‖ < eps (93 * ℓ) := by
  rw [truncated_eq_sum, output_eq_sum]
  refine scalar_sum_lt hℓ _ _ _ h.count_le (fun x hx => ?_)
  obtain ⟨hi, hj⟩ := mem_sigma.mp hx
  exact scalar_error_le hℓ (h.coeff_le hi) (h.recip_le _ hi)
    (h.gauss_le _ hi _ hj) (h.phase_le _ hi _ hj) (h.recip_error _ hi)
    (h.gauss_error _ hi _ hj) (h.phase_error _ hi _ hj)

/-- Complete precision estimate once the expanded window represents the
initial approximation to the target sum. -/
theorem output_error_lt (hb : 0 < b) (hbl : b ≤ ℓ) (hR : R ^ 2 = 64 * (ℓ : ℝ))
    (hd : (2 * √D) ^ D ≤ (2 : ℝ) ^ ℓ) {S : ℂ} (hw : ‖S - E.window‖ ≤ eps (26 * b)) :
    ‖E.output ℓ - S‖ < eps (20 * b) :=
  total_error_lt hb hbl hw (h.tail_lt (hb.trans_le hbl) hR hd).le
    (h.rounding_lt (hb.trans_le hbl)).le

end Estimates

end Expansion

end

end DLog.Precision
