import ECIdentity.Fourier
import Mathlib.Algebra.BigOperators.Intervals

open Finset

/-!
# Weighted Fourier selection and the flat window

The natural number E denotes a nonnegative degree. For each residue there
is at most one admissible j because K < T. In the present convention the
Fourier factors are powers of a primitive root and its inverse.

The finite sum estimates extend to absolutely convergent series using
the envelope exp(-πU/128). The geometry of the regions, the construction
of the reflection, and the cost of evaluating Gaussian sums are separate
questions. The final theorem `approximation` assumes approximate values
for each damped series and exact arithmetic for the linear combination.

Checked with Lean 4.30.0-rc2 using
`lean -DwarningAsError=true formal/ECIdentity/Window.lean`
with the compiled Fourier module on LEAN_PATH. All 60 public theorem
audits report only `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace ECIdentity.Window

noncomputable section

variable {K T H E j m : ℕ} {ζ : ℂ} {D x u : ℝ}

/-- A single congruence test without damping. -/
def shell (T : ℕ) (ζ : ℂ) (H E : ℕ) : ℂ :=
  (∑ v ∈ range T, ((ζ ^ H)⁻¹) ^ v * (ζ ^ E) ^ v) / (T : ℂ)

theorem shell_eq (hζ : IsPrimitiveRoot ζ T) (hH : H < T) (E : ℕ) :
    shell T ζ H E = if E % T = H then 1 else 0 := by
  have hT : 0 < T := by omega
  have hmod : ζ ^ (E % T) = ζ ^ E := hζ.eq_orderOf.symm ▸ pow_mod_orderOf ζ E
  unfold shell
  rw [← hmod, Fourier.orthogonality hζ (Nat.mod_lt E hT) hH]
  split_ifs
  · exact div_self (Nat.cast_ne_zero.mpr hT.ne')
  · exact zero_div _

theorem norm_shell (hζ : IsPrimitiveRoot ζ T) (hH : H < T) (E : ℕ) :
    ‖shell T ζ H E‖ ≤ 1 := by
  rw [shell_eq hζ hH]
  split_ifs <;> simp

/-- Direct double sum, including the radial factors before averaging. -/
def weighted (T K : ℕ) (ζ : ℂ) (D : ℝ) (E : ℕ) : ℂ :=
  (∑ v ∈ range T, ∑ j ∈ range (K + 1),
    (D : ℂ) ^ j * ((ζ ^ j)⁻¹) ^ v * (((D : ℂ) ^ E)⁻¹ * (ζ ^ E) ^ v)) / (T : ℂ)

/-- The signed integer degree may be negative off the support.
Truncating the degree to a natural number is legitimate after
multiplication by the full signed coefficient z. -/
theorem support_reduction (T K : ℕ) (ζ : ℂ) (D : ℝ) (E : ℤ) (z : ℂ)
    (hs : z ≠ 0 → 0 ≤ E) :
    ((∑ v ∈ range T, ∑ j ∈ range (K + 1),
      (D : ℂ) ^ j * ((ζ ^ j)⁻¹) ^ v * ((D : ℂ) ^ (-E) * (ζ ^ E) ^ v)) / (T : ℂ)) * z =
      weighted T K ζ D E.toNat * z := by
  by_cases hz : z = 0
  · rw [hz, mul_zero, mul_zero]
  · have hpow (a : ℂ) : a ^ E.toNat = a ^ E := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (hs hz)]
    simp_rw [weighted, hpow, zpow_neg]

theorem weighted_split (T K : ℕ) (ζ : ℂ) (D : ℝ) (E : ℕ) :
    weighted T K ζ D E =
      ∑ j ∈ range (K + 1), (D : ℂ) ^ j * ((D : ℂ) ^ E)⁻¹ * shell T ζ j E := by
  unfold weighted shell
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← div_eq_mul_inv, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  ring

/-- Nonzero terms have j = E % T and the residual exponent is a multiple of T. -/
theorem weighted_eq (hζ : IsPrimitiveRoot ζ T) (hK : K < T) (hD : 0 < D) (E : ℕ) :
    weighted T K ζ D E =
      if E % T ≤ K then (((D ^ (E - E % T))⁻¹ : ℝ) : ℂ) else 0 := by
  rw [weighted_split]
  by_cases h : E % T ≤ K
  · rw [if_pos h, sum_eq_single_of_mem (E % T) (mem_range.mpr (by omega))]
    · rw [shell_eq hζ (by omega), if_pos rfl, mul_one,
        pow_sub₀ D hD.ne' (Nat.mod_le E T), mul_inv_rev, inv_inv,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_pow]
    · intro j hj hne
      have hj' := mem_range.mp hj
      rw [shell_eq hζ (by omega), if_neg (Ne.symm hne), mul_zero]
  · rw [if_neg h]
    refine sum_eq_zero fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [shell_eq hζ (by omega), if_neg (by omega), mul_zero]

theorem weighted_first_period (hζ : IsPrimitiveRoot ζ T) (hK : K < T)
    (hD : 0 < D) (hE : E < T) :
    weighted T K ζ D E = if E ≤ K then 1 else 0 := by
  simp [weighted_eq hζ hK hD E, Nat.mod_eq_of_lt hE]

theorem weighted_hit (hζ : IsPrimitiveRoot ζ T) (hK : K < T)
    (hD : 0 < D) (hE : E ≤ K) : weighted T K ζ D E = 1 := by
  rw [weighted_first_period hζ hK hD (hE.trans_lt hK), if_pos hE]

theorem weighted_miss (hζ : IsPrimitiveRoot ζ T) (hK : K < T)
    (hD : 0 < D) (hE : K < E) (hT : E < T) : weighted T K ζ D E = 0 := by
  rw [weighted_first_period hζ hK hD hT, if_neg hE.not_ge]

theorem residual_multiple (T E : ℕ) : E - E % T = T * (E / T) := by
  have := Nat.mod_add_div E T
  omega

theorem norm_weighted (hζ : IsPrimitiveRoot ζ T) (hK : K < T) (hD : 1 ≤ D) (E : ℕ) :
    ‖weighted T K ζ D E‖ ≤ 1 := by
  have hpos : 0 < D := by linarith
  rw [weighted_eq hζ hK hpos]
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hD)
  · simp

/-- Each higher-period alias is bounded by the first possible damping factor. -/
theorem alias_bound (hζ : IsPrimitiveRoot ζ T) (hK : K < T) (hD : 1 ≤ D) (hE : T ≤ E) :
    ‖weighted T K ζ D E‖ ≤ (D ^ T)⁻¹ := by
  have hpos : 0 < D := by linarith
  rw [weighted_eq hζ hK hpos]
  split_ifs
  · have hdiv : 1 ≤ E / T := Nat.div_pos hE (by omega)
    have hmul : T ≤ T * (E / T) := by simpa using Nat.mul_le_mul_left T hdiv
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), residual_multiple]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hD hmul)
  · rw [norm_zero]
    positivity

theorem weighted_error (hζ : IsPrimitiveRoot ζ T) (hK : K < T) (hD : 1 ≤ D) (E : ℕ) :
    ‖weighted T K ζ D E - (if E ≤ K then 1 else 0)‖ ≤ (D ^ T)⁻¹ := by
  have hpos : 0 < D := by linarith
  rcases lt_or_ge E T with hE | hE
  · rw [weighted_first_period hζ hK hpos hE, sub_self, norm_zero]
    positivity
  · rw [if_neg (by omega), sub_zero]
    exact alias_bound hζ hK hD hE

/-- The binomial polynomial is defined for all real arguments. -/
def flat (m : ℕ) (x : ℝ) : ℝ := 1 - (1 - x) ^ m

def coefficient (m j : ℕ) : ℝ := (-1 : ℝ) ^ (j + 1) * m.choose j

private theorem split_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    (∑ j ∈ range (m + 1), f j) = f 0 + ∑ j ∈ Icc 1 m, f j := by
  have he : range (m + 1) = insert 0 (Icc 1 m) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [he, sum_insert (by simp)]

theorem flat_expansion (m : ℕ) (x : ℝ) :
    flat m x = ∑ j ∈ Icc 1 m, coefficient m j * x ^ j := by
  have hp := add_pow (-x) 1 m
  rw [split_zero, show -x + 1 = 1 - x by ring] at hp
  simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one] at hp
  rw [flat, hp, show ∀ y : ℝ, 1 - (1 + y) = -y by intro y; ring, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [coefficient, pow_succ, neg_eq_neg_one_mul x, mul_pow]
  ring

theorem coefficient_mass (m : ℕ) :
    (∑ j ∈ Icc 1 m, |coefficient m j|) = (2 : ℝ) ^ m - 1 := by
  have h : (∑ j ∈ range (m + 1), (m.choose j : ℝ)) = (2 : ℝ) ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  rw [split_zero, Nat.choose_zero_right, Nat.cast_one] at h
  simp only [coefficient, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, Nat.abs_cast]
  linarith

theorem flat_unit (m : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ flat m x ∧ flat m x ≤ 1 := by
  unfold flat
  have h0 : 0 ≤ 1 - x := sub_nonneg.mpr hx'
  exact ⟨sub_nonneg.mpr (pow_le_one₀ h0 (by linarith)), sub_le_self _ (pow_nonneg h0 m)⟩

theorem flat_upper (m : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    flat m x ≤ m * x := by
  induction m with
  | zero => simp [flat]
  | succ m ih =>
    have hp : (1 - x) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [show flat (m + 1) x = flat m x + x * (1 - x) ^ m by
      unfold flat
      rw [pow_succ]
      ring, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ih (mul_le_of_le_one_right hx hp)

theorem flat_inner (m : ℕ) (hx : x ≤ 1) (hgap : 1 - x ≤ 1 / 4) :
    |1 - flat m x| ≤ (1 / 4 : ℝ) ^ m := by
  have h0 : 0 ≤ 1 - x := sub_nonneg.mpr hx
  rw [flat, sub_sub_cancel, abs_of_nonneg (pow_nonneg h0 m)]
  exact pow_le_pow_left₀ h0 hgap m

/-- The mass estimate uses half the exponent of the first window term. -/
def gauss (u : ℝ) : ℝ := Real.exp (-Real.pi * u / 64)

def window (m : ℕ) (u : ℝ) : ℝ := flat m (Real.exp (-Real.pi * u / 32))

theorem window_expansion (m : ℕ) (u : ℝ) :
    window m u = ∑ j ∈ Icc 1 m, coefficient m j * Real.exp (-Real.pi * j * u / 32) := by
  rw [window, flat_expansion]
  refine sum_congr rfl fun j _ => ?_
  rw [← Real.exp_nat_mul]
  congr 2
  ring

theorem gauss_pos (u : ℝ) : 0 < gauss u := Real.exp_pos _

theorem gauss_anti {a b : ℝ} (h : a ≤ b) : gauss b ≤ gauss a := by
  apply Real.exp_le_exp.mpr
  nlinarith [Real.pi_pos]

private theorem unit_input (hu : 0 ≤ u) : Real.exp (-Real.pi * u / 32) ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  nlinarith [Real.pi_pos]

theorem window_inner (m : ℕ) (hu : 0 ≤ u) (h2 : u ≤ 2) :
    |1 - window m u| ≤ (1 / 4 : ℝ) ^ m := by
  apply flat_inner m (unit_input hu)
  have hprod := mul_le_mul Real.pi_le_four h2 hu (by norm_num)
  linarith [Real.add_one_le_exp (-Real.pi * u / 32)]

theorem window_nonneg (m : ℕ) (hu : 0 ≤ u) : 0 ≤ window m u :=
  (flat_unit m (Real.exp_pos _).le (unit_input hu)).1

theorem window_tail {L : ℝ} (m : ℕ) (hu : 0 ≤ u) (hL : L ≤ u) :
    window m u ≤ (m : ℝ) * gauss L * gauss u := by
  have he : Real.exp (-Real.pi * u / 32) = gauss u * gauss u := by
    unfold gauss
    rw [← Real.exp_add]
    congr 1
    ring
  apply (flat_upper m (Real.exp_pos _).le (unit_input hu)).trans
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gauss_anti hL)
    (by positivity)) (gauss_pos u).le

theorem window_mass (m : ℕ) (hu : 0 ≤ u) : window m u ≤ (m : ℝ) * gauss u := by
  have hz : gauss 0 = 1 := by simp [gauss]
  simpa only [hz, mul_one] using window_tail m hu hu

section Product

variable {S A : ℕ} {ξ z : ℂ}

/-- The undamped target on the prescribed shell, before windowing. -/
def exactTerm (H K A E : ℕ) (z : ℂ) : ℂ :=
  if A = H ∧ E ≤ K then z else 0

/-- Product of the two Fourier filters, applied to a signed complex phase. -/
def filtered (S T H K : ℕ) (ξ ζ : ℂ) (D : ℝ) (A E : ℕ) (z : ℂ) : ℂ :=
  shell S ξ H A * weighted T K ζ D E * z

theorem norm_exactTerm (H K A E : ℕ) (hz : ‖z‖ ≤ 1) :
    ‖exactTerm H K A E z‖ ≤ 1 := by
  unfold exactTerm
  split_ifs
  · exact hz
  · simp

theorem norm_filtered (hξ : IsPrimitiveRoot ξ S) (hζ : IsPrimitiveRoot ζ T)
    (hH : H < S) (hK : K < T) (hD : 1 ≤ D) (A E : ℕ) (hz : ‖z‖ ≤ 1) :
    ‖filtered S T H K ξ ζ D A E z‖ ≤ 1 := by
  rw [filtered, norm_mul, norm_mul]
  exact (mul_le_of_le_one_right (by positivity) hz).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_weighted hζ hK hD E)).trans
      (norm_shell hξ hH A))

/-- Only the shell statistic A needs a cutoff. E is unbounded. -/
theorem filter_error (hξ : IsPrimitiveRoot ξ S) (hζ : IsPrimitiveRoot ζ T)
    (hH : H < S) (hK : K < T) (hD : 1 ≤ D) (hA : A < S) (E : ℕ) (hz : ‖z‖ ≤ 1) :
    ‖filtered S T H K ξ ζ D A E z - exactTerm H K A E z‖ ≤ (D ^ T)⁻¹ := by
  have hpos : 0 < D := by linarith
  rw [filtered, exactTerm, shell_eq hξ hH, Nat.mod_eq_of_lt hA]
  by_cases ha : A = H
  · simp only [if_pos ha, one_mul, and_iff_right ha]
    rw [
      show (if E ≤ K then z else 0) = (if E ≤ K then 1 else (0 : ℂ)) * z by
        split_ifs <;> simp, ← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans (weighted_error hζ hK hD E)
  · rw [if_neg ha, zero_mul, zero_mul, if_neg (by simp [ha]), sub_zero, norm_zero]
    positivity

end Product

section Finite

variable {ι : Type*} {s : Finset ι} {U : ι → ℝ} {f g : ι → ℂ} {L δ : ℝ}

/-- Complex cancellation on a finite reflection-stable set. Fixed points
are allowed when their contribution vanishes. -/
theorem reflection_cancel (r : ι → ι) (hr : ∀ i ∈ s, r i ∈ s)
    (hr₂ : ∀ i ∈ s, r (r i) = i) (hU : ∀ i ∈ s, U (r i) = U i)
    (hf : ∀ i ∈ s, f (r i) = -f i) (w : ℝ → ℂ) :
    (∑ i ∈ s, w (U i) * f i) = 0 := by
  have hneg : (∑ i ∈ s, w (U i) * f i) = ∑ i ∈ s, -(w (U i) * f i) := by
    refine sum_bij' (fun i _ => r i) (fun i _ => r i) hr hr hr₂ hr₂ ?_
    intro i hi
    rw [hU i hi, hf i hi, mul_neg, neg_neg]
  rw [sum_neg_distrib] at hneg
  apply (mul_eq_zero.mp _).resolve_left (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp hneg

/-- The annulus contributes an exact weighted term at this stage.
It disappears after reflection. -/
theorem point_error {a b : ℂ} (m : ℕ) (hL : 2 < L) (hu : 0 ≤ u)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hδ : 0 ≤ δ) (happrox : u < L → ‖b - a‖ ≤ δ) :
    ‖(window m u : ℂ) * b - ((if u ≤ 2 then a else 0) +
      (if 2 < u ∧ u < L then (window m u : ℂ) * a else 0))‖ ≤
       (if u ≤ 2 then (1 / 4 : ℝ) ^ m else 0) +
         (m : ℝ) * (δ + gauss L) * gauss u := by
  have hw := window_nonneg m hu
  have hn : ‖(window m u : ℂ)‖ = window m u := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  have hmain (h : u < L) :
      ‖(window m u : ℂ) * b - (window m u : ℂ) * a‖ ≤
        (m : ℝ) * (δ + gauss L) * gauss u := by
    rw [← mul_sub, norm_mul, hn]
    calc
      _ ≤ ((m : ℝ) * gauss u) * (δ + gauss L) :=
        mul_le_mul (window_mass m hu) ((happrox h).trans
          (le_add_of_nonneg_right (gauss_pos L).le)) (norm_nonneg _)
            (mul_nonneg (by positivity) (gauss_pos u).le)
      _ = _ := by ring
  by_cases hi : u ≤ 2
  · rw [if_pos hi, if_neg (by exact fun h => hi.not_gt h.1), add_zero, if_pos hi]
    have hsmall : ‖(window m u : ℂ) * a - a‖ ≤ (1 / 4 : ℝ) ^ m := by
      rw [norm_sub_rev, show a - (window m u : ℂ) * a = ((1 - window m u : ℝ) : ℂ) * a by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul],
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans (window_inner m hu hi)
    rw [show (window m u : ℂ) * b - a =
        ((window m u : ℂ) * a - a) +
          ((window m u : ℂ) * b - (window m u : ℂ) * a) by ring]
    exact (norm_add_le _ _).trans (add_le_add hsmall (hmain (hi.trans_lt hL)))
  · rw [if_neg hi, if_neg hi, zero_add, zero_add]
    by_cases h : u < L
    · rw [if_pos ⟨lt_of_not_ge hi, h⟩]
      exact hmain h
    · rw [if_neg (by exact fun hc => h hc.2), sub_zero, norm_mul, hn]
      apply (mul_le_of_le_one_right hw hb).trans
      apply (window_tail m hu (le_of_not_gt h)).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ) (by positivity)) (gauss_pos u).le

def inner (s : Finset ι) (U : ι → ℝ) : Finset ι := s.filter fun i => U i ≤ 2

def annulus (s : Finset ι) (U : ι → ℝ) (L : ℝ) : Finset ι :=
  s.filter fun i => 2 < U i ∧ U i < L

/-- Explicit reflection hypotheses for the middle region. -/
structure Pairs (s : Finset ι) (U : ι → ℝ) (f : ι → ℂ) (r : ι → ι) : Prop where
  closed : ∀ i ∈ s, r i ∈ s
  involutive : ∀ i ∈ s, r (r i) = i
  radius : ∀ i ∈ s, U (r i) = U i
  signs : ∀ i ∈ s, f (r i) = -f i

/-- The error consists of the inner replacement, the approximation on
the bounded region, and the exterior tail. The annulus cancels exactly. -/
theorem finite_error {r : ι → ι} (m : ℕ) (hL : 2 < L)
    (hu : ∀ i ∈ s, 0 ≤ U i) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (hδ : 0 ≤ δ) (happrox : ∀ i ∈ s, U i < L → ‖g i - f i‖ ≤ δ)
    (hr : Pairs (annulus s U L) U f r) :
    ‖(∑ i ∈ s, (window m (U i) : ℂ) * g i) - ∑ i ∈ inner s U, f i‖ ≤
      ((inner s U).card : ℝ) * (1 / 4 : ℝ) ^ m +
      (m : ℝ) * (δ + gauss L) * ∑ i ∈ s, gauss (U i) := by
  have hcancel : (∑ i ∈ annulus s U L, (window m (U i) : ℂ) * f i) = 0 :=
    reflection_cancel r hr.closed hr.involutive hr.radius hr.signs (fun t => (window m t : ℂ))
  calc
    _ = ‖∑ i ∈ s, ((window m (U i) : ℂ) * g i -
        ((if U i ≤ 2 then f i else 0) +
        (if 2 < U i ∧ U i < L then (window m (U i) : ℂ) * f i else 0)))‖ := by
      unfold annulus at hcancel
      rw [inner, sum_sub_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, hcancel, add_zero]
    _ ≤ ∑ i ∈ s, ((if U i ≤ 2 then (1 / 4 : ℝ) ^ m else 0) +
        (m : ℝ) * (δ + gauss L) * gauss (U i)) :=
      norm_sum_le_of_le _ fun i hi =>
        point_error m hL (hu i hi) (hf i hi) (hg i hi) hδ (happrox i hi)
    _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum]; rfl

/-- Joint finite estimate for radial Fourier inversion and reflection.
No first-period assumption is made on the degrees E. -/
theorem weighted_finite_error {S : ℕ} {ξ : ℂ} {A E : ι → ℕ} {r : ι → ι}
    (m : ℕ) (hξ : IsPrimitiveRoot ξ S) (hζ : IsPrimitiveRoot ζ T)
    (hH : H < S) (hK : K < T) (hD : 1 ≤ D) (hL : 2 < L)
    (hu : ∀ i ∈ s, 0 ≤ U i) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1)
    (hA : ∀ i ∈ s, U i < L → A i < S)
    (hr : Pairs (annulus s U L) U (fun i => exactTerm H K (A i) (E i) (f i)) r) :
    ‖(∑ i ∈ s, (window m (U i) : ℂ) * filtered S T H K ξ ζ D (A i) (E i) (f i)) -
      ∑ i ∈ inner s U, exactTerm H K (A i) (E i) (f i)‖ ≤
      ((inner s U).card : ℝ) * (1 / 4 : ℝ) ^ m +
      (m : ℝ) * ((D ^ T)⁻¹ + gauss L) * ∑ i ∈ s, gauss (U i) := by
  have hpos : 0 < D := by linarith
  refine finite_error m hL hu (fun i hi => norm_exactTerm _ _ _ _ (hf i hi))
    (fun i hi => norm_filtered hξ hζ hH hK hD _ _ (hf i hi))
      (by positivity) (fun i hi h => ?_) hr
  exact filter_error hξ hζ hH hK hD (hA i hi h) (E i) (hf i hi)

end Finite

section Frequencies

variable {J : ℝ}

/-- D is the multiplier for a positive power j in the inner sum. -/
def radial (J : ℝ) := Real.exp (2 * Real.pi / J)

theorem radial_ge (hJ : 0 < J) : 1 ≤ radial J :=
  Real.one_le_exp (by positivity)

theorem radial_damping (J : ℝ) (T : ℕ) :
    (radial J ^ T)⁻¹ = Real.exp (-2 * Real.pi * T / J) := by
  unfold radial
  rw [← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1
  ring

def ratio (ζ : ℂ) (D : ℝ) (v : ℕ) : ℂ := (D : ℂ) * (ζ ^ v)⁻¹

def frequency (T K : ℕ) (ζ : ℂ) (D : ℝ) (v : ℕ) : ℂ :=
  (∑ j ∈ range (K + 1), ratio ζ D v ^ j) / (T : ℂ)

/-- Grouping the j terms before multiplying by the positive character. -/
theorem frequency_form (T K : ℕ) (ζ : ℂ) (D : ℝ) (E : ℕ) :
    weighted T K ζ D E =
      ∑ v ∈ range T, frequency T K ζ D v * (((D : ℂ) ^ E)⁻¹ * (ζ ^ E) ^ v) := by
  rw [weighted, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [frequency, div_eq_mul_inv, mul_right_comm _ (↑T : ℂ)⁻¹]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [ratio, mul_pow, inv_pow, inv_pow, ← pow_mul ζ j v, ← pow_mul ζ v j, Nat.mul_comm v j]

theorem norm_ratio (hζ : IsPrimitiveRoot ζ T) (hT : 0 < T) (hD : 0 ≤ D) (v : ℕ) :
    ‖ratio ζ D v‖ = D := by
  rw [ratio, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD,
    norm_inv, norm_pow, hζ.norm'_eq_one hT.ne', one_pow, inv_one, mul_one]

/-- Even frequency zero has a nonzero geometric denominator. -/
theorem denominator (hζ : IsPrimitiveRoot ζ T) (hT : 0 < T) (hJ : 0 < J) (v : ℕ) :
    2 * Real.pi / J ≤ ‖ratio ζ (radial J) v - 1‖ := by
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_ratio hζ hT (zero_le_one.trans (radial_ge hJ)), norm_one, radial]
  linarith [Real.add_one_le_exp (2 * Real.pi / J)]

theorem geometric (hζ : IsPrimitiveRoot ζ T) (hT : 0 < T) (hJ : 0 < J) (K v : ℕ) :
    frequency T K ζ (radial J) v =
      ((ratio ζ (radial J) v ^ (K + 1) - 1) / (ratio ζ (radial J) v - 1)) / (T : ℂ) := by
  have hpos : 0 < 2 * Real.pi / J := by positivity
  have hne := norm_pos_iff.mp (hpos.trans_le (denominator hζ hT hJ v))
  rw [frequency, geom_sum_eq (sub_ne_zero.mp hne)]

theorem frequency_mass (hζ : IsPrimitiveRoot ζ T) (hT : 0 < T)
    (hJ : 0 < J) (hK : (K : ℝ) ≤ J) :
    ∑ v ∈ range T, ‖frequency T K ζ (radial J) v‖ ≤
      ((K : ℝ) + 1) * Real.exp (2 * Real.pi) := by
  have hpow (v j : ℕ) (hj : j ∈ range (K + 1)) :
      ‖ratio ζ (radial J) v ^ j‖ ≤ Real.exp (2 * Real.pi) := by
    have hj' : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hle : (j : ℝ) ≤ J := (show (j : ℝ) ≤ K by exact_mod_cast hj').trans hK
    rw [norm_pow, norm_ratio hζ hT (zero_le_one.trans (radial_ge hJ)), radial, ← Real.exp_nat_mul,
      Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ hJ, mul_comm (j : ℝ)]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  calc
    _ ≤ ∑ _v ∈ range T, (((K : ℝ) + 1) * Real.exp (2 * Real.pi)) / (T : ℝ) := by
      refine sum_le_sum fun v _ => ?_
      rw [frequency, norm_div, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (norm_sum_le_of_le _ (hpow v)).trans
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

theorem combined_mass (hζ : IsPrimitiveRoot ζ T) (hT : 0 < T)
    (hJ : 0 < J) (hK : (K : ℝ) ≤ J) (m : ℕ) :
    (∑ j ∈ Icc 1 m, |coefficient m j|) *
      (∑ v ∈ range T, ‖frequency T K ζ (radial J) v‖) ≤
        (2 : ℝ) ^ m * ((K : ℝ) + 1) * Real.exp (2 * Real.pi) := by
  rw [coefficient_mass, mul_assoc]
  exact mul_le_mul (sub_le_self _ zero_le_one) (frequency_mass hζ hT hJ hK)
    (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)

end Frequencies

section Mass

variable {ι : Type*} {s : Finset ι} {U : ι → ℝ} {f g : ι → ℂ} {L B δ : ℝ}

/-- The mass bound from the lattice estimate. -/
def envelope (u : ℝ) := Real.exp (-Real.pi * u / 128)

theorem gauss_le_envelope (hu : 0 ≤ u) : gauss u ≤ envelope u := by
  apply Real.exp_le_exp.mpr
  nlinarith [Real.pi_pos]

theorem inner_card (s : Finset ι) (hu : ∀ i ∈ s, 0 ≤ U i)
    (hB : ∑ i ∈ s, envelope (U i) ≤ B) : ((inner s U).card : ℝ) ≤ 2 * B := by
  calc
    _ = ∑ _i ∈ inner s U, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ inner s U, 2 * envelope (U i) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨his, hi2⟩ := mem_filter.mp hi
      have hp := mul_le_mul Real.pi_le_four hi2 (hu i his) (by norm_num)
      unfold envelope
      linarith [Real.add_one_le_exp (-Real.pi * U i / 128)]
    _ ≤ 2 * B := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => (Real.exp_pos _).le)).trans hB

theorem finite_mass_error {r : ι → ι} (m : ℕ) (hL : 2 < L)
    (hu : ∀ i ∈ s, 0 ≤ U i) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (hδ : 0 ≤ δ) (happrox : ∀ i ∈ s, U i < L → ‖g i - f i‖ ≤ δ)
    (hB : ∑ i ∈ s, envelope (U i) ≤ B)
    (hr : Pairs (annulus s U L) U f r) :
    ‖(∑ i ∈ s, (window m (U i) : ℂ) * g i) - ∑ i ∈ inner s U, f i‖ ≤
      2 * B * (1 / 4 : ℝ) ^ m + (m : ℝ) * B * (δ + gauss L) := by
  apply (finite_error m hL hu hf hg hδ happrox hr).trans
  apply add_le_add (mul_le_mul_of_nonneg_right (inner_card s hu hB) (by positivity))
  rw [mul_right_comm (m : ℝ) B]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum fun i hi => gauss_le_envelope (hu i hi)).trans hB)
    (mul_nonneg (by positivity) (add_nonneg hδ (gauss_pos L).le))

theorem summable_window (m : ℕ) (hu : ∀ i, 0 ≤ U i) (hg : ∀ i, ‖g i‖ ≤ 1)
    (hs : Summable fun i => envelope (U i)) :
    Summable fun i => (window m (U i) : ℂ) * g i := by
  refine Summable.of_norm_bounded (hs.mul_left (m : ℝ)) fun i => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (window_nonneg m (hu i))]
  exact ((mul_le_of_le_one_right (window_nonneg m (hu i)) (hg i)).trans
    (window_mass m (hu i))).trans
      (mul_le_mul_of_nonneg_left (gauss_le_envelope (hu i)) (by positivity))

/-- A single finite set s contains the region U < L. Outside it we only
need summability, the mass estimate, and the unit bound on g. -/
theorem infinite_mass_error {r : ι → ι} (m : ℕ) (hL : 2 < L)
    (hu : ∀ i, 0 ≤ U i) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1)
    (hδ : 0 ≤ δ) (happrox : ∀ i, U i < L → ‖g i - f i‖ ≤ δ)
    (hs : Summable fun i => envelope (U i)) (hB : ∑' i, envelope (U i) ≤ B)
    (hcover : ∀ i, U i < L → i ∈ s) (hr : Pairs (annulus s U L) U f r) :
    ‖(∑' i, (window m (U i) : ℂ) * g i) - ∑ i ∈ inner s U, f i‖ ≤
      2 * B * (1 / 4 : ℝ) ^ m + (m : ℝ) * B * (δ + gauss L) := by
  classical
  have hlim : Filter.Tendsto (fun t : Finset ι => ∑ i ∈ t, (window m (U i) : ℂ) * g i)
      Filter.atTop (nhds (∑' i, (window m (U i) : ℂ) * g i)) :=
    (summable_window m hu hg hs).hasSum
  apply le_of_tendsto (hlim.sub_const (∑ i ∈ inner s U, f i)).norm
  filter_upwards [Filter.eventually_ge_atTop s] with t ht
  have hi : inner t U = inner s U := by
    ext i
    simp only [inner, mem_filter]
    exact ⟨fun h => ⟨hcover i (h.2.trans_lt hL), h.2⟩, fun h => ⟨ht h.1, h.2⟩⟩
  have ha : annulus t U L = annulus s U L := by
    ext i
    simp only [annulus, mem_filter]
    exact ⟨fun h => ⟨hcover i h.2.2, h.2⟩, fun h => ⟨ht h.1, h.2⟩⟩
  have htB := (hs.sum_le_tsum t (fun _ _ => (Real.exp_pos _).le)).trans hB
  rw [← hi]
  exact finite_mass_error m hL (fun i _ => hu i) (fun i _ => hf i)
    (fun i _ => hg i) hδ (fun i _ => happrox i) htB (ha.symm ▸ hr)

/-- The shell modulus only needs to exclude aliases for U < L.
The radial selector handles unbounded degrees everywhere on the support. -/
theorem weighted_infinite_error {S : ℕ} {ξ : ℂ} {A E : ι → ℕ} {r : ι → ι} {J : ℝ}
    (m : ℕ) (hξ : IsPrimitiveRoot ξ S) (hζ : IsPrimitiveRoot ζ T)
    (hH : H < S) (hK : K < T) (hJ : 0 < J) (hL : 2 < L)
    (hu : ∀ i, 0 ≤ U i) (hf : ∀ i, ‖f i‖ ≤ 1)
    (hA : ∀ i, U i < L → A i < S)
    (hs : Summable fun i => envelope (U i)) (hB : ∑' i, envelope (U i) ≤ B)
    (hcover : ∀ i, U i < L → i ∈ s)
    (hr : Pairs (annulus s U L) U (fun i => exactTerm H K (A i) (E i) (f i)) r) :
    ‖(∑' i, (window m (U i) : ℂ) * filtered S T H K ξ ζ (radial J) (A i) (E i) (f i)) -
      ∑ i ∈ inner s U, exactTerm H K (A i) (E i) (f i)‖ ≤
      2 * B * (1 / 4 : ℝ) ^ m +
        (m : ℝ) * B * (Real.exp (-2 * Real.pi * T / J) + gauss L) := by
  have hD := radial_ge hJ
  have hpos : 0 < radial J := zero_lt_one.trans_le hD
  rw [← radial_damping]
  refine infinite_mass_error m hL hu (fun i => norm_exactTerm _ _ _ _ (hf i))
    (fun i => norm_filtered hξ hζ hH hK hD _ _ (hf i))
      (by positivity) (fun i h => ?_) hs hB hcover hr
  exact filter_error hξ hζ hH hK hD (hA i h) (E i) (hf i)

end Mass

section Precision

variable {M b : ℕ} {J B : ℝ}

/-- The normalized shell threshold. -/
def cutoff (m : ℕ) : ℝ := 64 * ((m : ℝ) + 1)

theorem shell_cutoff {N : ℝ} {S A : ℕ} (hN : 0 < N)
    (hS : (S : ℝ) = N * cutoff m) (hA : (A : ℝ) ≤ N * u) (hu : u < cutoff m) :
    A < S := by
  have h : (A : ℝ) < S := hS.symm ▸ hA.trans_lt (mul_lt_mul_of_pos_left hu hN)
  exact_mod_cast h

theorem cut_decay (m : ℕ) : gauss (cutoff m) ≤ (1 / 4 : ℝ) ^ m := by
  have he : 4 ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]
  have hpow := pow_le_pow_left₀ (by norm_num) he m
  rw [gauss, cutoff, div_pow, one_pow, one_div]
  apply le_trans _ (inv_anti₀ (by positivity) hpow)
  rw [← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp]
  nlinarith [Real.two_le_pi]

theorem radial_decay (hJ : 0 < J) (hT : (T : ℝ) = J * ((m : ℝ) + 1)) :
    Real.exp (-2 * Real.pi * T / J) ≤ (1 / 4 : ℝ) ^ m := by
  apply le_trans _ (cut_decay m)
  rw [gauss, cutoff, Real.exp_le_exp, hT, mul_left_comm (-2 * Real.pi) J,
    mul_div_cancel_left₀ _ hJ.ne']
  nlinarith [Real.pi_pos]

private theorem bit_estimate (hm : M + b + 32 ≤ m) :
    (2 : ℝ) * 2 ^ m * 2 ^ b * (1 / 4) ^ m < 1 / 2 ^ (M + 6) := by
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity)
    (by positivity), one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h : (2 : ℝ) * 2 ^ m * 2 ^ b * 2 ^ (M + 6) = 2 ^ (1 + m + b + (M + 6)) := by
    simp only [pow_add, pow_one]
  rw [h]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- b can be any integer upper bound for the base-two logarithm of B.
This estimates the whole error, including the inner replacement. -/
theorem precision_bound (hJ : 0 < J) (hT : (T : ℝ) = J * ((m : ℝ) + 1))
    (hB₀ : 0 ≤ B) (hB : B ≤ 2 ^ b) (hm : M + b + 32 ≤ m) :
    2 * B * (1 / 4 : ℝ) ^ m +
      (m : ℝ) * B * (Real.exp (-2 * Real.pi * T / J) + gauss (cutoff m)) <
        1 / 2 ^ (M + 6) := by
  have hm' : (m : ℝ) + 1 ≤ 2 ^ m := by
    exact_mod_cast (show m + 1 ≤ 2 ^ m from Nat.lt_two_pow_self)
  calc
    _ ≤ 2 * B * (1 / 4 : ℝ) ^ m + (m : ℝ) * B * ((1 / 4) ^ m + (1 / 4) ^ m) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (radial_decay hJ hT) (cut_decay m)) (by positivity))
    _ = 2 * ((m : ℝ) + 1) * B * (1 / 4 : ℝ) ^ m := by ring
    _ ≤ (2 : ℝ) * 2 ^ m * 2 ^ b * (1 / 4) ^ m :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hm' (by norm_num)) hB hB₀ (by positivity)) (by positivity)
    _ < _ := bit_estimate hm

end Precision

section Conclusion

variable {ι : Type*} {s : Finset ι} {U : ι → ℝ} {a f : ι → ℂ} {L : ℝ}

/-- Summability makes every bounded sublevel set finite. -/
theorem finite_cover (hs : Summable fun i => envelope (U i)) (L : ℝ) :
    ∃ s : Finset ι, ∀ i, U i < L → i ∈ s := by
  classical
  have hp : 0 < envelope L := Real.exp_pos _
  have he := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hp)
  have hfin : {i | ¬ envelope (U i) < envelope L}.Finite := Filter.eventually_cofinite.mp he
  refine ⟨hfin.toFinset, fun i hi => hfin.mem_toFinset.mpr ?_⟩
  change ¬ envelope (U i) < envelope L
  apply not_lt.mpr
  apply Real.exp_le_exp.mpr
  nlinarith [Real.pi_pos]

/-- Reflection need only be specified on nonzero terms.
The other terms are fixed by the extended involution. -/
theorem extend_reflection (hcover : ∀ i, U i < L → i ∈ s) (r : ι → ι)
    (hr : ∀ i, 2 < U i → U i < L → a i ≠ 0 →
      U (r i) = U i ∧ r (r i) = i ∧ a (r i) = -a i) :
    ∃ r' : ι → ι, Pairs (annulus s U L) U a r' := by
  classical
  let p (i : ι) := if a i = 0 then i else r i
  have h (i : ι) (hi : i ∈ annulus s U L) :
      U (p i) = U i ∧ p (p i) = i ∧ a (p i) = -a i := by
    obtain ⟨_, hi₂, hiL⟩ := mem_filter.mp hi
    by_cases ha : a i = 0
    · simp [p, ha]
    · obtain ⟨hU, hr₂, hsign⟩ := hr i hi₂ hiL ha
      have hne : a (r i) ≠ 0 := by rw [hsign]; exact neg_ne_zero.mpr ha
      simp only [p, if_neg ha, if_neg hne, hU, hr₂, hsign, and_self]
  refine ⟨p, ?_, fun i hi => (h i hi).2.1, fun i hi => (h i hi).1,
    fun i hi => (h i hi).2.2⟩
  intro i hi
  have hrad := (h i hi).1
  obtain ⟨_, hi₂, hiL⟩ := mem_filter.mp hi
  apply mem_filter.mpr
  have hpL : U (p i) < L := hrad.trans_lt hiL
  exact ⟨hcover _ hpL, hi₂.trans_eq hrad.symm, hpL⟩

/-- Joint correctness at the stated bit budget. N here denotes the
positive denominator in the radius (N + 1 in the paper). The nonnegative
degree E is evaluated on the support of the signed cone. -/
theorem reconstruction {S M b : ℕ} {J N B : ℝ} {ξ : ℂ} {A E : ι → ℕ}
    (hξ : IsPrimitiveRoot ξ S) (hζ : IsPrimitiveRoot ζ T)
    (hH : H < S) (hK : K < T) (hJ : 0 < J) (hN : 0 < N)
    (hT : (T : ℝ) = J * ((m : ℝ) + 1)) (hS : (S : ℝ) = N * cutoff m)
    (hm : M + b + 32 ≤ m) (hb : B ≤ 2 ^ b)
    (hu : ∀ i, 0 ≤ U i) (hf : ∀ i, ‖f i‖ ≤ 1) (hA : ∀ i, (A i : ℝ) ≤ N * U i)
    (hs : Summable fun i => envelope (U i)) (hB : ∑' i, envelope (U i) ≤ B)
    (r : ι → ι)
    (hr : ∀ i, 2 < U i → U i < cutoff m → exactTerm H K (A i) (E i) (f i) ≠ 0 →
      U (r i) = U i ∧ r (r i) = i ∧
      exactTerm H K (A (r i)) (E (r i)) (f (r i)) = -exactTerm H K (A i) (E i) (f i)) :
    ‖(∑' i, (window m (U i) : ℂ) * filtered S T H K ξ ζ (radial J) (A i) (E i) (f i)) -
      ∑' i, if U i ≤ 2 then exactTerm H K (A i) (E i) (f i) else 0‖ <
        1 / 2 ^ (M + 6) := by
  have hB₀ : 0 ≤ B := (tsum_nonneg (fun i => (Real.exp_pos _).le :
    ∀ i, 0 ≤ envelope (U i))).trans hB
  have hL : 2 < cutoff m := by unfold cutoff; linarith [(Nat.cast_nonneg (α := ℝ) m)]
  obtain ⟨s, hcover⟩ := finite_cover hs (cutoff m)
  let a (i : ι) := exactTerm H K (A i) (E i) (f i)
  obtain ⟨r', hpair⟩ := extend_reflection (a := a) hcover r hr
  have heq : (∑' i, if U i ≤ 2 then a i else 0) = ∑ i ∈ inner s U, a i := by
    rw [inner, sum_filter]
    apply tsum_eq_sum
    intro i hi
    rw [if_neg (fun h => hi (hcover i (h.trans_lt hL)))]
  have herr := weighted_infinite_error m hξ hζ hH hK hJ hL hu hf
    (fun i h => shell_cutoff hN hS (hA i) h) hs hB hcover
      (show Pairs (annulus s U (cutoff m)) U (fun i => exactTerm H K (A i) (E i) (f i)) r'
        from hpair)
  unfold a at heq
  rw [heq]
  exact herr.trans_lt (precision_bound hJ hT hB₀ hb hm)

end Conclusion

section Expansion

variable {ι : Type*} {U : ι → ℝ} {f : ι → ℂ} {S : ℕ} {ξ : ℂ} {J : ℝ}

/-- One summand of the damped complex series. The original phase and
its integer sign are included in z. -/
def mode (ξ ζ : ℂ) (J : ℝ) (H j p v : ℕ) (u : ℝ) (A E : ℕ) (z : ℂ) : ℂ :=
  (Real.exp (-Real.pi * (j * u / 32 + 2 * E / J)) : ℂ) *
    ((ξ ^ H)⁻¹) ^ p * (ξ ^ A) ^ p * (ζ ^ E) ^ v * z

def amplitude (S T K m : ℕ) (ζ : ℂ) (J : ℝ) (j v : ℕ) : ℂ :=
  (coefficient m j : ℂ) * (S : ℂ)⁻¹ * frequency T K ζ (radial J) v

theorem point_expansion (S T H K m : ℕ) (ξ ζ : ℂ) (J u : ℝ) (A E : ℕ) (z : ℂ) :
    (window m u : ℂ) * filtered S T H K ξ ζ (radial J) A E z =
      ∑ j ∈ Icc 1 m, ∑ p ∈ range S, ∑ v ∈ range T,
        amplitude S T K m ζ J j v * mode ξ ζ J H j p v u A E z := by
  rw [window_expansion, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul, filtered, shell, div_eq_mul_inv _ (S : ℂ), sum_mul, frequency_form,
    sum_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, radial_damping, amplitude, mode,
    show -Real.pi * (j * u / 32 + 2 * E / J) =
      -Real.pi * j * u / 32 + -2 * Real.pi * E / J by ring,
    Real.exp_add, Complex.ofReal_mul]
  ring

/-- The same summable majorant works for every frequency and every
positive binomial index. The sign restriction E ≥ 0 matters here. -/
theorem mode_bound (hξ : IsPrimitiveRoot ξ S) (hζ : IsPrimitiveRoot ζ T)
    (hS : 0 < S) (hT : 0 < T) (hJ : 0 < J) (hj : 1 ≤ j) (hu : 0 ≤ u)
    (H p v A E : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖mode ξ ζ J H j p v u A E z‖ ≤ envelope u := by
  simp only [mode, norm_mul, norm_pow, norm_inv, hξ.norm'_eq_one hS.ne',
    hζ.norm'_eq_one hT.ne', one_pow, inv_one, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply (mul_le_of_le_one_right (Real.exp_pos _).le hz).trans
  have hju : u ≤ j * u := le_mul_of_one_le_left hu (by exact_mod_cast hj)
  have hE : 0 ≤ (2 : ℝ) * E / J := by positivity
  have hu' : u / 128 ≤ j * u / 32 + 2 * E / J := by linarith
  apply Real.exp_le_exp.mpr
  rw [div_eq_mul_inv (-Real.pi * u), mul_assoc (-Real.pi) u, ← div_eq_mul_inv u]
  exact mul_le_mul_of_nonpos_left hu' (neg_nonpos.mpr Real.pi_pos.le)

/-- Absolute convergence of each inner series is independent of the
later analytic method for approximating it. -/
theorem mode_summable (hξ : IsPrimitiveRoot ξ S) (hζ : IsPrimitiveRoot ζ T)
    (hS : 0 < S) (hT : 0 < T) (hJ : 0 < J) (hj : 1 ≤ j)
    (hu : ∀ i, 0 ≤ U i) (hf : ∀ i, ‖f i‖ ≤ 1) (hs : Summable fun i => envelope (U i))
    (H p v : ℕ) (A E : ι → ℕ) :
    Summable fun i => mode ξ ζ J H j p v (U i) (A i) (E i) (f i) :=
  Summable.of_norm_bounded hs fun i =>
    mode_bound hξ hζ hS hT hJ hj (hu i) H p v (A i) (E i) (hf i)

/-- The finite sum of the separately evaluated frequency series. -/
def synthesize (S T K m : ℕ) (ζ : ℂ) (J : ℝ) (Z : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ j ∈ Icc 1 m, ∑ p ∈ range S, ∑ v ∈ range T, amplitude S T K m ζ J j v * Z j p v

theorem infinite_expansion (hξ : IsPrimitiveRoot ξ S) (hζ : IsPrimitiveRoot ζ T)
    (hS : 0 < S) (hT : 0 < T) (hJ : 0 < J)
    (hu : ∀ i, 0 ≤ U i) (hf : ∀ i, ‖f i‖ ≤ 1) (hs : Summable fun i => envelope (U i))
    (H K m : ℕ) (A E : ι → ℕ) :
    (∑' i, (window m (U i) : ℂ) * filtered S T H K ξ ζ (radial J) (A i) (E i) (f i)) =
      synthesize S T K m ζ J (fun j p v => ∑' i, mode ξ ζ J H j p v (U i) (A i) (E i) (f i)) := by
  simp_rw [point_expansion]
  unfold synthesize
  apply HasSum.tsum_eq
  refine hasSum_sum fun j hj => ?_
  refine hasSum_sum fun p _ => ?_
  refine hasSum_sum fun v _ => ?_
  exact (mode_summable hξ hζ hS hT hJ (mem_Icc.mp hj).1 hu hf hs H p v A E).hasSum.mul_left _

/-- Including the shell frequencies does not increase the total weight. -/
theorem amplitude_mass (hζ : IsPrimitiveRoot ζ T) (hS : 0 < S) (hT : 0 < T)
    (hJ : 0 < J) (hK : (K : ℝ) ≤ J) (m : ℕ) :
    (∑ j ∈ Icc 1 m, ∑ _p ∈ range S, ∑ v ∈ range T,
      ‖amplitude S T K m ζ J j v‖) ≤
        (2 : ℝ) ^ m * ((K : ℝ) + 1) * Real.exp (2 * Real.pi) := by
  have h (j : ℕ) :
      (∑ _p ∈ range S, ∑ v ∈ range T, ‖amplitude S T K m ζ J j v‖) =
        |coefficient m j| * ∑ v ∈ range T, ‖frequency T K ζ (radial J) v‖ := by
    rw [sum_const, card_range, nsmul_eq_mul]
    simp_rw [amplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_inv, Complex.norm_natCast, ← mul_sum]
    rw [← mul_assoc, mul_comm (|coefficient m j|), ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (S : ℝ) ≠ 0), one_mul]
  simp_rw [h, ← sum_mul]
  exact combined_mass hζ hT hJ hK m

/-- A uniform absolute error on the separately evaluated series. -/
theorem synthesis_error {ε : ℝ} {Z Z' : ℕ → ℕ → ℕ → ℂ}
    (hζ : IsPrimitiveRoot ζ T) (hS : 0 < S) (hT : 0 < T)
    (hJ : 0 < J) (hK : (K : ℝ) ≤ J) (hε : 0 ≤ ε)
    (hZ : ∀ j ∈ Icc 1 m, ∀ p ∈ range S, ∀ v ∈ range T, ‖Z' j p v - Z j p v‖ ≤ ε) :
    ‖synthesize S T K m ζ J Z' - synthesize S T K m ζ J Z‖ ≤
      (2 : ℝ) ^ m * ((K : ℝ) + 1) * Real.exp (2 * Real.pi) * ε := by
  unfold synthesize
  simp_rw [← sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ j ∈ Icc 1 m, ∑ _p ∈ range S, ∑ v ∈ range T,
          ‖amplitude S T K m ζ J j v‖ * ε := by
      refine norm_sum_le_of_le _ fun j hj => ?_
      refine norm_sum_le_of_le _ fun p hp => ?_
      refine norm_sum_le_of_le _ fun v hv => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hZ j hj p hp v hv) (norm_nonneg _)
    _ ≤ _ := by
      simp_rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (amplitude_mass hζ hS hT hJ hK m) hε

end Expansion

section Accuracy

/-- Precision requested from each damped series, allowing exact linear
combination of the resulting approximations. -/
def seriesBits (M m K : ℕ) := M + m + Nat.clog 2 (K + 1) + 22

private theorem exp_bound : Real.exp (2 * Real.pi) ≤ 2 ^ 16 := by
  have hhalf : Real.exp (1 / 2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1 / 2))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
    linarith
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le hhalf 16)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  norm_num
  linarith [Real.pi_le_four]

theorem guard_bits (M m K : ℕ) :
    (2 : ℝ) ^ m * ((K : ℝ) + 1) * Real.exp (2 * Real.pi) *
      (1 / 2 ^ seriesBits M m K) ≤ 1 / 2 ^ (M + 6) := by
  have hK : (K : ℝ) + 1 ≤ 2 ^ Nat.clog 2 (K + 1) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (K + 1)
  calc
    _ ≤ (2 : ℝ) ^ m * 2 ^ Nat.clog 2 (K + 1) * 2 ^ 16 * (1 / 2 ^ seriesBits M m K) :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hK (by positivity)) exp_bound
          (Real.exp_pos _).le (by positivity)) (by positivity)
    _ = _ := by
      rw [← pow_add, ← pow_add, show seriesBits M m K =
        (m + Nat.clog 2 (K + 1) + 16) + (M + 6) by unfold seriesBits; omega,
        pow_add (2 : ℝ) _ (M + 6), ← mul_div_assoc, mul_one, div_mul_eq_div_div,
        div_self (by positivity : (2 : ℝ) ^ (m + Nat.clog 2 (K + 1) + 16) ≠ 0)]

/-- Full absolute error after numerical evaluation of the damped series.
The amplitudes and the final finite linear combination are exact. -/
theorem approximation {ι : Type*} {S M b : ℕ} {J N B : ℝ} {ξ : ℂ}
    {U : ι → ℝ} {f : ι → ℂ} {A E : ι → ℕ} {Z : ℕ → ℕ → ℕ → ℂ}
    (hξ : IsPrimitiveRoot ξ S) (hζ : IsPrimitiveRoot ζ T)
    (hH : H < S) (hK : K < T) (hKJ : (K : ℝ) ≤ J) (hJ : 0 < J) (hN : 0 < N)
    (hT : (T : ℝ) = J * ((m : ℝ) + 1)) (hS : (S : ℝ) = N * cutoff m)
    (hm : M + b + 32 ≤ m) (hb : B ≤ 2 ^ b)
    (hu : ∀ i, 0 ≤ U i) (hf : ∀ i, ‖f i‖ ≤ 1) (hA : ∀ i, (A i : ℝ) ≤ N * U i)
    (hs : Summable fun i => envelope (U i)) (hB : ∑' i, envelope (U i) ≤ B)
    (r : ι → ι)
    (hr : ∀ i, 2 < U i → U i < cutoff m → exactTerm H K (A i) (E i) (f i) ≠ 0 →
      U (r i) = U i ∧ r (r i) = i ∧
      exactTerm H K (A (r i)) (E (r i)) (f (r i)) = -exactTerm H K (A i) (E i) (f i))
    (hZ : ∀ j ∈ Icc 1 m, ∀ p ∈ range S, ∀ v ∈ range T,
      ‖Z j p v - ∑' i, mode ξ ζ J H j p v (U i) (A i) (E i) (f i)‖ ≤
        1 / 2 ^ seriesBits M m K) :
    ‖synthesize S T K m ζ J Z -
      ∑' i, if U i ≤ 2 then exactTerm H K (A i) (E i) (f i) else 0‖ <
        1 / 2 ^ (M + 5) := by
  have hSp : 0 < S := by omega
  have hTp : 0 < T := by omega
  let series (j p v : ℕ) := ∑' i, mode ξ ζ J H j p v (U i) (A i) (E i) (f i)
  have herr := reconstruction hξ hζ hH hK hJ hN hT hS hm hb hu hf hA hs hB r hr
  rw [infinite_expansion hξ hζ hSp hTp hJ hu hf hs] at herr
  have hnum := (synthesis_error (Z := series) hζ hSp hTp hJ hKJ
    (show 0 ≤ (1 : ℝ) / 2 ^ seriesBits M m K by positivity) hZ).trans (guard_bits M m K)
  rw [← sub_add_sub_cancel _ (synthesize S T K m ζ J series) _]
  apply (norm_add_le _ _).trans_lt
  apply (add_lt_add_of_le_of_lt hnum herr).trans_le
  rw [show M + 6 = (M + 5) + 1 by omega, pow_succ, div_mul_eq_div_div]
  linarith

end Accuracy

#print axioms shell_eq
#print axioms norm_shell
#print axioms support_reduction
#print axioms weighted_split
#print axioms weighted_eq
#print axioms weighted_first_period
#print axioms weighted_hit
#print axioms weighted_miss
#print axioms residual_multiple
#print axioms norm_weighted
#print axioms alias_bound
#print axioms weighted_error
#print axioms flat_expansion
#print axioms coefficient_mass
#print axioms flat_unit
#print axioms flat_upper
#print axioms flat_inner
#print axioms window_expansion
#print axioms gauss_pos
#print axioms gauss_anti
#print axioms window_inner
#print axioms window_nonneg
#print axioms window_tail
#print axioms window_mass
#print axioms norm_exactTerm
#print axioms norm_filtered
#print axioms filter_error
#print axioms reflection_cancel
#print axioms point_error
#print axioms finite_error
#print axioms weighted_finite_error
#print axioms radial_ge
#print axioms radial_damping
#print axioms frequency_form
#print axioms norm_ratio
#print axioms denominator
#print axioms geometric
#print axioms frequency_mass
#print axioms combined_mass
#print axioms gauss_le_envelope
#print axioms inner_card
#print axioms finite_mass_error
#print axioms summable_window
#print axioms infinite_mass_error
#print axioms weighted_infinite_error
#print axioms shell_cutoff
#print axioms cut_decay
#print axioms radial_decay
#print axioms precision_bound
#print axioms finite_cover
#print axioms extend_reflection
#print axioms reconstruction
#print axioms point_expansion
#print axioms mode_bound
#print axioms mode_summable
#print axioms infinite_expansion
#print axioms amplitude_mass
#print axioms synthesis_error
#print axioms guard_bits
#print axioms approximation

end

end ECIdentity.Window
