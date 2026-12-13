import Mathlib

/-!
# Finite Fourier counting and exact recovery

The phase is any natural-valued function on a finite set. All differences in
the exponential are taken *after* casting, so negative shifts are allowed.
The modulus need only be positive.
-/

namespace DLog.Fourier

open Finset

variable {α : Type*} {q : ℕ}

/-- Number of points whose phase is congruent to the requested residue. -/
def count (B : Finset α) (P : α → ℕ) (q s : ℕ) : ℕ :=
  (B.filter fun x => P x ≡ s [MOD q]).card

/-- The shifted character at frequency `t`, including the constant shift. -/
noncomputable def term (q a s t : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) / q * ((a : ℂ) - s)))

/-- The unnormalized inner sum over the finite box. -/
noncomputable def innerSum (B : Finset α) (P : α → ℕ) (q s t : ℕ) : ℂ :=
  ∑ x ∈ B, term q (P x) s t

/-- Normalization is performed only once, over the frequencies. -/
noncomputable def average (q : ℕ) (F : ℕ → ℂ) : ℂ :=
  (∑ t ∈ range q, F t) / (q : ℂ)

theorem term_eq_pow (q a s t : ℕ) :
    term q a s t =
      (Complex.exp (2 * Real.pi * Complex.I / q) ^ ((a : ℤ) - s)) ^ t := by
  rw [term, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

/-- A nontrivial power of a primitive root need not be primitive.
Its geometric sum vanishes because its `q`th power is one. -/
theorem root_sum {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) (a s : ℕ) :
    (∑ t ∈ range q, (ζ ^ ((a : ℤ) - s)) ^ t) =
      if a ≡ s [MOD q] then (q : ℂ) else 0 := by
  have hone : ζ ^ ((a : ℤ) - s) = 1 ↔ a ≡ s [MOD q] := by
    rw [hζ.zpow_eq_one_iff_dvd, ← Nat.modEq_iff_dvd]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  split_ifs with h
  · simp [hone.mpr h]
  · have hpow : (ζ ^ ((a : ℤ) - s)) ^ q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hζ.zpow_eq_one, one_zpow]
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (mt hone.mp h))
    rw [geom_sum_mul, hpow, sub_self]

/-- Orthogonality, including `q = 1` and composite moduli. -/
theorem orthogonality (hq : 0 < q) (a s : ℕ) :
    average q (term q a s) = if a ≡ s [MOD q] then 1 else 0 := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [average, term_eq_pow, root_sum (Complex.isPrimitiveRoot_exp q hq.ne')]
  split_ifs <;> simp [hq']

/-- The exact inversion formula for one bucket, for arbitrary finite `B`. -/
theorem inversion (hq : 0 < q) (B : Finset α) (P : α → ℕ) (s : ℕ) :
    average q (innerSum B P q s) = (count B P q s : ℂ) := by
  unfold average innerSum count
  rw [sum_comm, Finset.sum_div, ← sum_boole]
  exact sum_congr rfl fun x _ => orthogonality hq (P x) s

/-- The normalized average preserves a uniform bound on absolute errors.
The bound applies to each *unnormalized* frequency sum. -/
theorem average_error (hq : 0 < q) {A F : ℕ → ℂ} {ε : ℝ}
    (herr : ∀ t ∈ range q, ‖A t - F t‖ ≤ ε) :
    ‖average q A - average q F‖ ≤ ε := by
  rw [average, average, ← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < q)).mpr
  simpa [nsmul_eq_mul, mul_comm] using
    norm_sum_le_of_le (range q) (f := fun t => A t - F t) (n := fun _ => ε) herr

/-- The strict version of the uniform bound, using that the range is nonempty. -/
theorem average_error_lt (hq : 0 < q) {A F : ℕ → ℂ} {ε : ℝ}
    (herr : ∀ t ∈ range q, ‖A t - F t‖ < ε) :
    ‖average q A - average q F‖ < ε := by
  rw [average, average, ← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < q)).mpr
  apply (norm_sum_le _ _).trans_lt
  simpa [nsmul_eq_mul, mul_comm] using
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hq.ne')
      (f := fun t => ‖A t - F t‖) (g := fun _ => ε) herr

/-- The three stage bounds suffice by the triangle inequality. The estimates
for the individual analytic and arithmetic steps are hypotheses. -/
theorem three_stage_error {exactSum smoothed truncated approxSum : ℂ}
    (hs : ‖smoothed - exactSum‖ ≤ 1 / 256)
    (ht : ‖truncated - smoothed‖ ≤ 1 / 256)
    (ha : ‖approxSum - truncated‖ ≤ 1 / 256) :
    ‖approxSum - exactSum‖ < 1 / 4 := by
  have h₁ := dist_triangle approxSum truncated exactSum
  have h₂ := dist_triangle truncated smoothed exactSum
  simp only [dist_eq_norm] at h₁ h₂
  linarith

/-- Error in the real part used for integer recovery. -/
theorem real_error (hq : 0 < q) (B : Finset α) (P : α → ℕ) (s : ℕ)
    {A : ℕ → ℂ} {ε : ℝ} (herr : ∀ t ∈ range q, ‖A t - innerSum B P q s t‖ ≤ ε) :
    |(average q A).re - (count B P q s : ℝ)| ≤ ε := by
  have h := average_error hq herr
  rw [inversion hq] at h
  simpa using (Complex.abs_re_le_norm _).trans h

private theorem round_of_lt_half {x : ℝ} {n : ℤ} (h : |x - n| < 1 / 2) :
    round x = n := by
  rw [round_eq_iff, Set.mem_Ico]
  rw [abs_lt] at h
  constructor <;> linarith

/-- An integer-valued exact average is recovered uniquely from inner sums
with absolute errors at most a quarter. The target may be negative. -/
theorem recover_integer (hq : 0 < q) {F A : ℕ → ℂ} {n : ℤ}
    (heq : average q F = (n : ℂ)) (herr : ∀ t ∈ range q, ‖A t - F t‖ ≤ 1 / 4) :
    round (average q A).re = n ∧
      ∀ z : ℤ, z ≠ n → |(average q A).re - n| < |(average q A).re - z| := by
  have h := (average_error hq herr).trans_lt (by norm_num : (1 : ℝ) / 4 < 1 / 2)
  rw [heq] at h
  have hreal := (Complex.abs_re_le_norm _).trans_lt h
  rw [Complex.sub_re, Complex.intCast_re] at hreal
  have hr := round_of_lt_half hreal
  refine ⟨hr, ?_⟩
  intro z hz
  by_contra! hc
  exact hz ((round_of_lt_half (hc.trans_lt hreal)).symm.trans hr)

/-- The real part rounds to the exact count, which is strictly closer than
every other integer. The result also covers an empty bucket. -/
theorem recover (hq : 0 < q) (B : Finset α) (P : α → ℕ) (s : ℕ)
    {A : ℕ → ℂ} (herr : ∀ t ∈ range q, ‖A t - innerSum B P q s t‖ ≤ 1 / 4) :
    round (average q A).re = (count B P q s : ℤ) ∧
      ∀ z : ℤ, z ≠ (count B P q s : ℤ) →
        |(average q A).re - (count B P q s : ℝ)| < |(average q A).re - z| := by
  have heq : average q (innerSum B P q s) = ((count B P q s : ℤ) : ℂ) := by
    rw [Int.cast_natCast, inversion hq]
  simpa using recover_integer hq heq herr

/-- A sum of arbitrary residue weights is a sum over the buckets. -/
theorem sum_by_residue {R : Type*} [Semiring R] (hq : 0 < q)
    (B : Finset α) (P : α → ℕ) (f : ℕ → R) :
    (∑ s ∈ range q, (count B P q s : R) * f s) = ∑ x ∈ B, f (P x % q) := by
  have hmem : ∀ x ∈ B, P x % q ∈ range q :=
    fun x _ => mem_range.mpr (Nat.mod_lt (P x) hq)
  rw [← sum_fiberwise_of_maps_to hmem (fun x => f (P x % q))]
  refine sum_congr rfl ?_
  intro s hs
  have hs' := Nat.mod_eq_of_lt (mem_range.mp hs)
  calc
    (count B P q s : R) * f s = ∑ x ∈ B with P x % q = s, f s := by
      simp [count, Nat.ModEq, hs', nsmul_eq_mul]
    _ = ∑ x ∈ B with P x % q = s, f (P x % q) := by
      refine sum_congr rfl ?_
      intro x hx
      rw [(mem_filter.mp hx).2]

/-- Reweighting the buckets works in any semiring, in particular in
`ZMod r`. The weight only has to satisfy `w ^ q = 1`. -/
theorem weighted_sum {R : Type*} [Semiring R] (hq : 0 < q)
    (B : Finset α) (P : α → ℕ) {w : R} (hw : w ^ q = 1) :
    (∑ s ∈ range q, (count B P q s : R) * w ^ s) = ∑ x ∈ B, w ^ P x := by
  rw [sum_by_residue hq B P (fun s => w ^ s)]
  exact sum_congr rfl fun x _ => (pow_eq_pow_mod (P x) hw).symm

/-- End-to-end recovery of the weighted sum from all approximate inner sums. -/
theorem recover_weighted_sum {R : Type*} [Semiring R] (hq : 0 < q)
    (B : Finset α) (P : α → ℕ) {w : R} (hw : w ^ q = 1) {A : ℕ → ℕ → ℂ}
    (herr : ∀ s ∈ range q, ∀ t ∈ range q, ‖A s t - innerSum B P q s t‖ ≤ 1 / 4) :
    (∑ s ∈ range q, ((round (average q (A s)).re).toNat : R) * w ^ s) =
      ∑ x ∈ B, w ^ P x := by
  rw [← weighted_sum hq B P hw]
  refine sum_congr rfl ?_
  intro s hs
  rw [(recover hq B P s (herr s hs)).1, Int.toNat_natCast]


/-! ## One product per frequency for arbitrary integer weights -/

/-- Negative-sign Fourier transform of the integer weights. -/
noncomputable def weightTransform (q : ℕ) (f : ℕ → ℤ) (t : ℕ) : ℂ :=
  ∑ s ∈ range q, (f s : ℂ) * term q 0 s t

/-- Positive-sign phase sum over the box, independent of the weights. -/
noncomputable def boxTransform (B : Finset α) (P : α → ℕ) (q t : ℕ) : ℂ :=
  innerSum B P q 0 t

theorem term_mul (q a s t : ℕ) :
    term q 0 s t * term q a 0 t = term q a s t := by
  simp only [term, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Factoring out the phase sum at a fixed frequency. -/
theorem transform_product (B : Finset α) (P : α → ℕ) (q : ℕ) (f : ℕ → ℤ) (t : ℕ) :
    weightTransform q f t * boxTransform B P q t =
      ∑ s ∈ range q, (f s : ℂ) * innerSum B P q s t := by
  unfold weightTransform boxTransform innerSum
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro s _
  simp_rw [mul_sum, mul_assoc, term_mul]

/-- The normalized sum of products equals an integer. Only the values of
the weight function on `range q` are used, and they may have either sign. -/
theorem product_inversion (hq : 0 < q) (B : Finset α) (P : α → ℕ) (f : ℕ → ℤ) :
    average q (fun t => weightTransform q f t * boxTransform B P q t) =
      ((∑ x ∈ B, f (P x % q) : ℤ) : ℂ) := by
  unfold average
  simp_rw [transform_product]
  rw [sum_comm, sum_div, ← sum_by_residue hq B P f, Int.cast_sum]
  refine sum_congr rfl ?_
  intro s _
  rw [← mul_sum, mul_div_assoc, ← average, inversion hq, Int.cast_mul, Int.cast_natCast,
    mul_comm]

/-- The product approximation needs an absolute error at most a quarter
at each frequency to recover the full integer sum by rounding. -/
theorem recover_product (hq : 0 < q) (B : Finset α) (P : α → ℕ) (f : ℕ → ℤ)
    {A : ℕ → ℂ}
    (herr : ∀ t ∈ range q,
      ‖A t - weightTransform q f t * boxTransform B P q t‖ ≤ 1 / 4) :
    round (average q A).re = ∑ x ∈ B, f (P x % q) :=
  (recover_integer hq (product_inversion hq B P f) herr).1

/-- The modulus of each character value is one. -/
theorem norm_term (q a s t : ℕ) : ‖term q a s t‖ = 1 := by
  simp [term, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem norm_weightTransform (q : ℕ) (f : ℕ → ℤ) (t : ℕ) {W : ℝ}
    (hw : ∀ s ∈ range q, |(f s : ℝ)| ≤ W) :
    ‖weightTransform q f t‖ ≤ q * W := by
  unfold weightTransform
  have h : ∀ s ∈ range q, ‖(f s : ℂ) * term q 0 s t‖ ≤ W := by
    intro s hs
    simpa [norm_mul, norm_term] using hw s hs
  simpa [nsmul_eq_mul] using
    norm_sum_le_of_le (range q) (f := fun s => (f s : ℂ) * term q 0 s t)
      (n := fun _ => W) h

theorem norm_boxTransform (B : Finset α) (P : α → ℕ) (q t : ℕ) :
    ‖boxTransform B P q t‖ ≤ B.card := by
  unfold boxTransform innerSum
  simpa [norm_term] using norm_sum_le B (fun x => term q (P x) 0 t)

/-- If two exact factors have magnitude at most `2^(2*b)`, approximating
each to absolute error `2^(-20*b)` suffices for their product. -/
theorem product_error {b : ℕ} (hb : 1 ≤ b) {F S F' S' : ℂ}
    (hF : ‖F‖ ≤ (2 : ℝ) ^ (2 * b)) (hS : ‖S‖ ≤ (2 : ℝ) ^ (2 * b))
    (haF : ‖F' - F‖ ≤ ((2 : ℝ) ^ (20 * b))⁻¹)
    (haS : ‖S' - S‖ ≤ ((2 : ℝ) ^ (20 * b))⁻¹) :
    ‖F' * S' - F * S‖ < 1 / 4 := by
  let C := (2 : ℝ) ^ (2 * b)
  let δ := ((2 : ℝ) ^ (20 * b))⁻¹
  have hδ : δ ≤ C :=
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans
      (one_le_pow₀ (by norm_num))
  have hS' : ‖S'‖ ≤ C + C :=
    (norm_le_norm_sub_add S' S).trans (add_le_add (haS.trans hδ) hS)
  have hscale : δ * C ≤ 1 / 16 := by
    apply (inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (20 * b))).mpr
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    change (2 : ℝ) ^ (2 * b) * 16 ≤ _
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    ‖F' * S' - F * S‖ = ‖(F' - F) * S' + F * (S' - S)‖ := by congr 1; ring
    _ ≤ ‖(F' - F) * S'‖ + ‖F * (S' - S)‖ := norm_add_le _ _
    _ ≤ δ * (C + C) + C * δ := by
      rw [norm_mul, norm_mul]
      exact add_le_add
        (mul_le_mul haF hS' (norm_nonneg _) (by positivity))
        (mul_le_mul hF haS (norm_nonneg _) (by positivity))
    _ = 3 * (δ * C) := by ring
    _ < 1 / 4 := by linarith

/-- Recovery directly from approximations of the two factors. -/
theorem recover_from_factors (hq : 0 < q) (B : Finset α) (P : α → ℕ) (f : ℕ → ℤ)
    {b : ℕ} (hb : 1 ≤ b) {A D : ℕ → ℂ}
    (hF : ∀ t ∈ range q, ‖weightTransform q f t‖ ≤ (2 : ℝ) ^ (2 * b))
    (hS : ∀ t ∈ range q, ‖boxTransform B P q t‖ ≤ (2 : ℝ) ^ (2 * b))
    (haF : ∀ t ∈ range q, ‖A t - weightTransform q f t‖ ≤ ((2 : ℝ) ^ (20 * b))⁻¹)
    (haS : ∀ t ∈ range q, ‖D t - boxTransform B P q t‖ ≤ ((2 : ℝ) ^ (20 * b))⁻¹) :
    round (average q (fun t => A t * D t)).re = ∑ x ∈ B, f (P x % q) := by
  apply recover_product hq B P f
  intro t ht
  exact (product_error hb (hF t ht) (hS t ht) (haF t ht) (haS t ht)).le

end DLog.Fourier
