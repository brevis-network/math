import DLog.FiniteField
import DLog.Fourier

/-!
# Lifting one box to the Fourier calculation at an auxiliary prime

The root and discrete logarithms are selected by finite searches. No
factorization of the auxiliary group order is needed. The two frequency
factors are the only analytic inputs to the recovery theorems.
-/

namespace DLog.Auxiliary

open Finset DLog.FiniteField DLog.Fourier

variable {p r : ℕ} {α : Type*}

/-- An auxiliary modulus must avoid every integer base appearing in the lift. -/
def Valid (g h : (ZMod p)ˣ) (d B r : ℕ) : Prop :=
  (∀ a < d, ∀ j < d, ¬r ∣ liftedBase g B (a + j)) ∧
    ∀ j < d, ¬r ∣ liftedBase h⁻¹ B j

/-- The least successful trial, with zero as a fallback for invalid inputs. -/
def firstIndex (s : Finset ℕ) : ℕ :=
  if hs : s.Nonempty then s.min' hs else 0

theorem firstIndex_mem {s : Finset ℕ} (hs : s.Nonempty) : firstIndex s ∈ s := by
  rw [firstIndex, dif_pos hs]
  exact s.min'_mem hs

/-- Test for first return to one at exponent `r - 1`. -/
def candidates (r : ℕ) : Finset ℕ :=
  (range r).filter fun (a : ℕ) =>
    (a : ZMod r) ^ (r - 1) = 1 ∧
      ((range (r - 1)).filter fun k => 0 < k ∧ (a : ZMod r) ^ k = 1) = ∅

/-- A deterministic choice of generator found by scanning standard representatives. -/
def generator (r : ℕ) : ZMod r := (firstIndex (candidates r) : ZMod r)

/-- Read the exponent of `z` from the powers of `w` at indices `0,...,r-2`. -/
def tableLog (w z : ZMod r) : ℕ :=
  firstIndex ((range (r - 1)).filter fun i => w ^ i = z)

section Generator

variable (r) [Fact r.Prime]

theorem order_pos : 0 < r - 1 := Nat.sub_pos_of_lt (Fact.out : r.Prime).one_lt

/-- Existence in a prime field follows from cyclicity of its group of units. -/
theorem exists_generator : ∃ w : ZMod r, IsPrimitiveRoot w (r - 1) := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod r)ˣ)
  rw [Nat.card_units, Nat.card_zmod] at hu
  exact ⟨↑u, IsPrimitiveRoot.coe_units_iff.mpr (hu ▸ IsPrimitiveRoot.orderOf u)⟩

theorem mem_candidates {a : ℕ} :
    a ∈ candidates r ↔ a < r ∧ IsPrimitiveRoot (a : ZMod r) (r - 1) := by
  simp only [candidates, mem_filter, filter_eq_empty_iff, mem_range, not_and, IsPrimitiveRoot.iff (order_pos r)]
  constructor
  · rintro ⟨ha, hpow, h⟩
    exact ⟨ha, hpow, fun _ hk hlt => h hlt hk⟩
  · rintro ⟨ha, hpow, h⟩
    exact ⟨ha, hpow, fun k hlt hk => h k hk hlt⟩

theorem generator_spec : IsPrimitiveRoot (generator r) (r - 1) := by
  obtain ⟨w, hw⟩ := exists_generator r
  have hc : (candidates r).Nonempty := by
    refine ⟨w.val, (mem_candidates r).mpr ⟨ZMod.val_lt _, ?_⟩⟩
    rwa [ZMod.natCast_zmod_val]
  exact ((mem_candidates r).mp (firstIndex_mem hc)).2

variable {r}

/-- The search finds the unique exponent in the standard range. -/
theorem tableLog_spec {w z : ZMod r} (hw : IsPrimitiveRoot w (r - 1)) (hz : z ≠ 0) :
    tableLog w z < r - 1 ∧ w ^ tableLog w z = z := by
  have : NeZero (r - 1) := ⟨(order_pos r).ne'⟩
  obtain ⟨i, hi, he⟩ := hw.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
  have hs : ((range (r - 1)).filter fun k => w ^ k = z).Nonempty :=
    ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, he⟩⟩
  exact ⟨mem_range.mp (mem_filter.mp (firstIndex_mem hs)).1,
    (mem_filter.mp (firstIndex_mem hs)).2⟩

theorem tableLog_unique {w z : ZMod r} (hw : IsPrimitiveRoot w (r - 1)) (hz : z ≠ 0)
    {k : ℕ} (hk : k < r - 1) (he : w ^ k = z) : k = tableLog w z := by
  obtain ⟨hlt, hpow⟩ := tableLog_spec hw hz
  exact hw.pow_inj hk hlt (he.trans hpow.symm)

end Generator

/-- The matrix and linear coefficient tables for the bilinear phase. -/
def A (g : (ZMod p)ˣ) (B : ℕ) (w : ZMod r) (a j : ℕ) : ℕ :=
  tableLog w (liftedBase g B (a + j) : ZMod r)

def c (h : (ZMod p)ˣ) (B : ℕ) (w : ZMod r) (j : ℕ) : ℕ :=
  tableLog w (liftedBase h⁻¹ B j : ZMod r)

/-- The phase is exactly `xᵀ A y + cᵀ y`, with no constant shift. -/
def phase (g h : (ZMod p)ˣ) (d B : ℕ) (w : ZMod r) (x y : ℕ → ℕ) : ℕ :=
  (∑ a ∈ range d, ∑ j ∈ range d, A g B w a j * (x a * y j)) +
    ∑ j ∈ range d, c h B w j * y j

/-- Integer weights are the standard representatives of powers of `w`. -/
def weight (w : ZMod r) (s : ℕ) : ℤ := (w ^ s).val

noncomputable def factorF (w : ZMod r) (t : ℕ) : ℂ :=
  weightTransform (r - 1) (weight w) t

noncomputable def factorS (g h : (ZMod p)ˣ) (d B : ℕ) (w : ZMod r)
    (T : Finset α) (x y : α → ℕ → ℕ) (t : ℕ) : ℂ :=
  boxTransform T (fun z => phase g h d B w (x z) (y z)) (r - 1) t

noncomputable def prefixS (g h : (ZMod p)ˣ) (U d B : ℕ) (w : ZMod r)
    (x y : ℕ → ℕ → ℕ) (t : ℕ) : ℂ :=
  factorS g h d B w (range U ×ˢ range (p - 1)) (fun z => x z.1) (fun z => y z.2) t

section Lift

variable [Fact r.Prime] (g h : (ZMod p)ˣ) {d B : ℕ} {w : ZMod r}

theorem A_spec (hvalid : Valid g h d B r) (hw : IsPrimitiveRoot w (r - 1))
    {a j : ℕ} (ha : a < d) (hj : j < d) :
    A g B w a j < r - 1 ∧ w ^ A g B w a j = (liftedBase g B (a + j) : ZMod r) :=
  tableLog_spec hw (mt (ZMod.natCast_eq_zero_iff _ _).mp (hvalid.1 a ha j hj))

theorem c_spec (hvalid : Valid g h d B r) (hw : IsPrimitiveRoot w (r - 1))
    {j : ℕ} (hj : j < d) :
    c h B w j < r - 1 ∧ w ^ c h B w j = (liftedBase h⁻¹ B j : ZMod r) :=
  tableLog_spec hw (mt (ZMod.natCast_eq_zero_iff _ _).mp (hvalid.2 j hj))

/-- The integer lift modulo the auxiliary prime is a single power of `w`. -/
theorem liftedTerm_mod (hvalid : Valid g h d B r) (hw : IsPrimitiveRoot w (r - 1))
    (x y : ℕ → ℕ) :
    (liftedTerm g h d B x y : ZMod r) = w ^ phase g h d B w x y := by
  simp only [liftedTerm, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow,
    phase, pow_add, ← prod_pow_eq_pow_sum]
  congr 1
  · refine prod_congr rfl fun a ha => prod_congr rfl fun j hj => ?_
    rw [pow_mul w, (A_spec g h hvalid hw (mem_range.mp ha) (mem_range.mp hj)).2]
  · refine prod_congr rfl fun j hj => ?_
    rw [pow_mul w, (c_spec g h hvalid hw (mem_range.mp hj)).2]

theorem weight_cast (hw : IsPrimitiveRoot w (r - 1)) (k : ℕ) :
    (weight w (k % (r - 1)) : ZMod r) = w ^ k := by
  rw [weight, Int.cast_natCast, ZMod.natCast_zmod_val, ← pow_eq_pow_mod k hw.pow_eq_one]

/-- Reduction of the entire sum of integer weights gives the lifted residue. -/
theorem weights_mod (hvalid : Valid g h d B r) (hw : IsPrimitiveRoot w (r - 1))
    (T : Finset α) (x y : α → ℕ → ℕ) :
    ((∑ z ∈ T, weight w (phase g h d B w (x z) (y z) % (r - 1)) : ℤ) : ZMod r) =
      ((∑ z ∈ T, liftedTerm g h d B (x z) (y z) : ℕ) : ZMod r) := by
  rw [Int.cast_sum, Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [weight_cast hw, liftedTerm_mod g h hvalid hw]

end Lift

section Recovery

variable [Fact r.Prime] {b : ℕ}

/-- The integer weight transform is bounded by the sum of the magnitudes
of the standard representatives. -/
theorem norm_factorF (w : ZMod r) (t : ℕ) (hr : r ≤ 2 ^ b) :
    ‖factorF w t‖ ≤ (2 : ℝ) ^ (2 * b) := by
  have hwr : ∀ s ∈ range (r - 1), |(weight w s : ℝ)| ≤ r := by
    intro s _
    rw [weight, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt (w ^ s)).le
  apply (norm_weightTransform (r - 1) (weight w) t hwr).trans
  have h : (r : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hr
  rw [two_mul, pow_add]
  exact mul_le_mul ((Nat.cast_le.mpr (Nat.sub_le r 1)).trans h) h
    (Nat.cast_nonneg _) (by positivity)

variable (g h : (ZMod p)ˣ) {d B : ℕ}

/-- A box may be any finite index set with two digit vectors per point. -/
theorem recover_box (T : Finset α) (x y : α → ℕ → ℕ)
    (hvalid : Valid g h d B r) (w : ZMod r) (hw : IsPrimitiveRoot w (r - 1))
    (hb : 1 ≤ b) (hr : r ≤ 2 ^ b) (hcard : T.card ≤ 2 ^ (2 * b)) {F S : ℕ → ℂ}
    (hF : ∀ t ∈ range (r - 1), ‖F t - factorF w t‖ ≤ ((2 : ℝ) ^ (20 * b))⁻¹)
    (hS : ∀ t ∈ range (r - 1),
      ‖S t - factorS g h d B w T x y t‖ ≤ ((2 : ℝ) ^ (20 * b))⁻¹) :
    (round (average (r - 1) (fun t => F t * S t)).re : ZMod r) =
      ((∑ z ∈ T, liftedTerm g h d B (x z) (y z) : ℕ) : ZMod r) := by
  let P := fun z => phase g h d B w (x z) (y z)
  have hScard : ∀ t ∈ range (r - 1),
      ‖boxTransform T P (r - 1) t‖ ≤ (2 : ℝ) ^ (2 * b) := by
    intro t _
    apply (norm_boxTransform T P (r - 1) t).trans
    exact_mod_cast hcard
  rw [recover_from_factors (order_pos r) T P (weight w) hb
    (fun t _ => norm_factorF w t hr) hScard hF hS]
  exact weights_mod g h hvalid hw T x y

/-- The full prefix is a special case, with no assumption on the digit maps. -/
theorem recover_liftedSum {U : ℕ} (x y : ℕ → ℕ → ℕ)
    (hvalid : Valid g h d B r) (w : ZMod r) (hw : IsPrimitiveRoot w (r - 1))
    (hb : 1 ≤ b) (hp : p ≤ 2 ^ b) (hr : r ≤ 2 ^ b) (hU : U < p) {F S : ℕ → ℂ}
    (hF : ∀ t ∈ range (r - 1), ‖F t - factorF w t‖ ≤ ((2 : ℝ) ^ (20 * b))⁻¹)
    (hS : ∀ t ∈ range (r - 1),
      ‖S t - prefixS g h U d B w x y t‖ ≤ ((2 : ℝ) ^ (20 * b))⁻¹) :
    (round (average (r - 1) (fun t => F t * S t)).re : ZMod r) =
      (liftedSum g h U d B x y : ZMod r) := by
  have hcard : (range U ×ˢ range (p - 1)).card ≤ 2 ^ (2 * b) := by
    rw [card_product, card_range, card_range, two_mul, pow_add]
    exact Nat.mul_le_mul (hU.le.trans hp) ((Nat.sub_le _ _).trans hp)
  have he := recover_box g h (range U ×ˢ range (p - 1)) (fun z => x z.1) (fun z => y z.2)
    hvalid w hw hb hr hcard hF hS
  simpa only [sum_product, liftedSum] using he

end Recovery

/-! ## Precision of the weight transform -/

/-- Accumulating approximate roots with the exact integer weights.
The summation and multiplication of the approximants here are exact. -/
theorem factorF_error [Fact r.Prime] (w : ZMod r) {b : ℕ} (hr : r ≤ 2 ^ b)
    (t : ℕ) {E : ℕ → ℂ}
    (hE : ∀ s ∈ range (r - 1),
      ‖E s - term (r - 1) 0 s t‖ ≤ ((2 : ℝ) ^ (24 * b))⁻¹) :
    ‖(∑ s ∈ range (r - 1), (weight w s : ℂ) * E s) - factorF w t‖ ≤
      ((2 : ℝ) ^ (20 * b))⁻¹ := by
  let δ := ((2 : ℝ) ^ (24 * b))⁻¹
  have hr' : (r : ℝ) ≤ 2 ^ b := by exact_mod_cast hr
  have hq : ((r - 1 : ℕ) : ℝ) ≤ 2 ^ b :=
    (Nat.cast_le.mpr (Nat.sub_le r 1)).trans hr'
  have he : ∀ s ∈ range (r - 1),
      ‖(weight w s : ℂ) * (E s - term (r - 1) 0 s t)‖ ≤ 2 ^ b * δ := by
    intro s hs
    have hw : ‖(weight w s : ℂ)‖ ≤ 2 ^ b := by
      rw [weight, Int.cast_natCast, Complex.norm_natCast]
      exact (Nat.cast_le.mpr (ZMod.val_lt (w ^ s)).le).trans hr'
    rw [norm_mul]
    exact mul_le_mul hw (hE s hs) (norm_nonneg _) (by positivity)
  unfold factorF weightTransform
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le_of_le (range (r - 1)) (n := fun _ => 2 ^ b * δ) he).trans
  rw [sum_const, card_range, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (2 : ℝ) ^ b * δ)).trans
  rw [← mul_assoc, ← pow_add]
  unfold δ
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-! ## Reducing the rational coefficients modulo one -/

/-- Exact representative of `t * a / q` modulo one. -/
def reduced (q t a : ℕ) : ℚ := ((t * a % q : ℕ) : ℚ) / q

theorem reduced_mem {q : ℕ} (hq : 0 < q) (t a : ℕ) :
    reduced q t a ∈ Set.Ico (0 : ℚ) 1 := by
  unfold reduced
  refine ⟨by positivity, (div_lt_one (by positivity : 0 < (q : ℚ))).mpr ?_⟩
  exact_mod_cast Nat.mod_lt (t * a) hq

/-- A change of numerator by a multiple of the modulus leaves the character unchanged. -/
theorem term_of_modEq {q t a k : ℕ} (hq : 0 < q) (h : t * a ≡ k [MOD q]) :
    term q a 0 t = Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / q)) := by
  have he := (Complex.isPrimitiveRoot_exp q hq.ne').pow_eq_one
  rw [term_eq_pow, Nat.cast_zero, sub_zero, zpow_natCast, ← pow_mul, mul_comm a t,
    pow_eq_pow_mod _ he, show t * a % q = k % q from h, ← pow_eq_pow_mod k he,
    ← Complex.exp_nat_mul]
  congr 1
  ring

section RationalPhase

open Matrix

variable (g h : (ZMod p)ˣ) (d B : ℕ) (w : ZMod r) (t : ℕ)

/-- Rational matrix and vector for the analytic box calculation. -/
def reducedA : Matrix (Fin d) (Fin d) ℚ :=
  fun i j => reduced (r - 1) t (A g B w i j)

def reducedC : Fin d → ℚ :=
  fun j => reduced (r - 1) t (c h B w j)

theorem coefficients_mem [Fact r.Prime] :
    (∀ i j, reducedA g d B w t i j ∈ Set.Ico (0 : ℚ) 1) ∧
    (∀ j, reducedC h d B w t j ∈ Set.Ico (0 : ℚ) 1) :=
  ⟨fun _ _ => reduced_mem (order_pos r) _ _, fun _ => reduced_mem (order_pos r) _ _⟩

/-- The reduced phase in turns, written as a matrix expression. -/
def rationalPhase (x y : ℕ → ℕ) : ℚ :=
  let X : Fin d → ℚ := fun i => x i
  let Y : Fin d → ℚ := fun j => y j
  (X ⬝ᵥ (reducedA g d B w t *ᵥ Y)) + reducedC h d B w t ⬝ᵥ Y

private def numerator (x y : ℕ → ℕ) : ℕ :=
  (∑ a ∈ range d, ∑ j ∈ range d, (t * A g B w a j % (r - 1)) * (x a * y j)) +
    ∑ j ∈ range d, (t * c h B w j % (r - 1)) * y j

private theorem numerator_mod (x y : ℕ → ℕ) :
    t * phase g h d B w x y ≡ numerator g h d B w t x y [MOD r - 1] := by
  simp only [phase, numerator, mul_add, mul_sum]
  apply Nat.ModEq.add
  · refine Nat.ModEq.sum fun a _ => Nat.ModEq.sum fun j _ => ?_
    rw [← mul_assoc]
    exact ((Nat.mod_modEq _ _).symm.mul_right _)
  · refine Nat.ModEq.sum fun j _ => ?_
    rw [← mul_assoc]
    exact ((Nat.mod_modEq _ _).symm.mul_right _)

private theorem rationalPhase_eq (x y : ℕ → ℕ) :
    rationalPhase g h d B w t x y =
      (numerator g h d B w t x y : ℚ) / ((r - 1 : ℕ) : ℚ) := by
  simp only [rationalPhase, reducedA, reducedC, mulVec, dotProduct, reduced,
    numerator, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ← Fin.sum_univ_eq_sum_range,
    add_div, sum_div, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  · refine sum_congr rfl fun j _ => ?_
    ring

/-- Reducing each coefficient separately gives the same character,
with zero constant term, at every pair of digit vectors. -/
theorem term_rationalPhase [Fact r.Prime] (x y : ℕ → ℕ) :
    term (r - 1) (phase g h d B w x y) 0 t =
      Complex.exp (2 * Real.pi * Complex.I * (rationalPhase g h d B w t x y : ℂ)) := by
  rw [rationalPhase_eq, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact term_of_modEq (order_pos r) (numerator_mod g h d B w t x y)

theorem factorS_rationalPhase [Fact r.Prime] (T : Finset α) (x y : α → ℕ → ℕ) :
    factorS g h d B w T x y t =
      ∑ z ∈ T, Complex.exp (2 * Real.pi * Complex.I *
        (rationalPhase g h d B w t (x z) (y z) : ℂ)) :=
  sum_congr rfl fun z _ => term_rationalPhase g h d B w t (x z) (y z)

end RationalPhase

/-- The bit parameter from the frequency calculation. -/
def bits (p r : ℕ) : ℕ := Nat.clog 2 p + Nat.clog 2 r

theorem bits_bounds (p r : ℕ) [Fact r.Prime] :
    1 ≤ bits p r ∧ p ≤ 2 ^ bits p r ∧ r ≤ 2 ^ bits p r := by
  have hp : p ≤ 2 ^ bits p r :=
    (Nat.le_pow_clog (by decide : 1 < 2) p).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hr : r ≤ 2 ^ bits p r :=
    (Nat.le_pow_clog (by decide : 1 < 2) r).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  refine ⟨?_, hp, hr⟩
  by_contra! hb
  rw [show bits p r = 0 by omega, pow_zero] at hr
  exact (Fact.out : r.Prime).one_lt.not_ge hr

/-- One-box reduction with the explicit generator, exact rational matrix,
and the precision requirements on the negative unit roots and the positive
box sums. The cardinality bound holds for any subset of the prefix pairs. -/
theorem recover_rational_box [Fact r.Prime] (g h : (ZMod p)ˣ) {d B : ℕ}
    (T : Finset α) (x y : α → ℕ → ℕ) (hvalid : Valid g h d B r)
    (hcard : T.card ≤ p ^ 2) (E : ℕ → ℕ → ℂ) (S : ℕ → ℂ)
    (hE : ∀ t ∈ range (r - 1), ∀ s ∈ range (r - 1),
      ‖E t s - term (r - 1) 0 s t‖ ≤ ((2 : ℝ) ^ (24 * bits p r))⁻¹)
    (hS : ∀ t ∈ range (r - 1),
      ‖S t - ∑ z ∈ T, Complex.exp (2 * Real.pi * Complex.I *
        (rationalPhase g h d B (generator r) t (x z) (y z) : ℂ))‖ ≤
          ((2 : ℝ) ^ (20 * bits p r))⁻¹) :
    (round (average (r - 1) (fun t =>
      (∑ s ∈ range (r - 1), (weight (generator r) s : ℂ) * E t s) * S t)).re : ZMod r) =
      ((∑ z ∈ T, liftedTerm g h d B (x z) (y z) : ℕ) : ZMod r) := by
  obtain ⟨hb, hp, hr⟩ := bits_bounds p r
  have hc : T.card ≤ 2 ^ (2 * bits p r) := by
    rw [two_mul, pow_add]
    exact hcard.trans (by rw [sq]; exact Nat.mul_le_mul hp hp)
  apply recover_box g h T x y hvalid (generator r) (generator_spec r) hb hr hc
  · exact fun t ht => factorF_error (generator r) hr t (hE t ht)
  · intro t ht
    rw [factorS_rationalPhase]
    exact hS t ht

end DLog.Auxiliary
