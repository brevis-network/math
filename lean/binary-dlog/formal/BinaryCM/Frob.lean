import BinaryCM.PolyBasic
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Frobenius in the translated coordinate of the ordinary reduction. -/

noncomputable section
namespace BinaryCM.Pair

open Polynomial

variable {k : Type*} [Field k] [CharP k 2] {a b : k} {e : ℕ}

/-- The old homogeneous coordinates in terms of the translated ones. -/
private def original (a x y : k) : k × k := (a^2*x + y/a, y)

private def translated (a : k) (v : k × k) : k := (v.1 + v.2/a) / a^2

private lemma original_translated (ha : a ≠ 0) (v : k × k) :
    original a (translated a v) v.2 = v := by
  simp only [original, translated, mul_div_cancel₀ _ (pow_ne_zero 2 ha),
    CharTwo.add_cancel_right]

private lemma translated_original (ha : a ≠ 0) (x y : k) :
    translated a (original a x y) = x := by
  simp only [original, translated, CharTwo.add_cancel_right,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 ha)]

/-- Keep the common scale a⁶ in both components of the duplication map. -/
private lemma dup_original (ha : a ≠ 0) (x y : k) :
    dup a (original a x y) =
      original a (a^6 * (x^4 + ((a^3 + 1) / a^12) * y^4)) (a^6 * (x^2 * y^2)) := by
  have h4 : (4 : k) = 0 := by
    rw [show (4 : k) = 2 + 2 by norm_num, CharTwo.add_self_eq_zero]
  have hadd4 (u v : k) : (u+v)^4 = u^4 + v^4 := add_pow_char_pow u v 2 2
  apply Prod.ext
  · simp only [dup, original, CharTwo.two_eq_zero, zero_mul,
      CharTwo.sub_eq_add, hadd4, CharTwo.add_sq]
    field_simp
    ring
  · simp only [dup, original, h4, CharTwo.two_eq_zero, zero_mul, zero_add, add_zero,
      CharTwo.add_sq]
    have hy : a^2 * (y/a)^2 * y^2 = y^4 := by field_simp
    rw [mul_add, add_mul, hy, CharTwo.add_cancel_right]
    ring

/-- With constant affine denominator, the second component forces the first to be
a multiple of a Frobenius power on the finite chart. -/
private lemma first_component {r : k} {P : k → k → k} (hr : r ≠ 0) (hb : b ≠ 0)
    (hs : ∀ x y, b * (r * (x^2 * y^2))^(2^e) =
      r * ((P x y)^2 * (b * y^(2^e))^2)) :
    ∃ c : k, c ≠ 0 ∧ r * b * c^2 = r^(2^e) ∧
      ∀ x y : k, y ≠ 0 → P x y = c * x^(2^e) := by
  have h (x y : k) (hy : y ≠ 0) :
      r * b * (P x y)^2 = r^(2^e) * (x^(2^e))^2 := by
    apply mul_right_cancel₀ (mul_ne_zero hb (pow_ne_zero 2 (pow_ne_zero (2^e) hy)))
    have ht := hs x y
    rw [mul_pow, mul_pow, pow_right_comm x, pow_right_comm y, mul_pow b] at ht
    linear_combination -ht
  have h₁ : r * b * (P 1 1)^2 = r^(2^e) := by simpa using h 1 1 one_ne_zero
  refine ⟨P 1 1, ?_, h₁, ?_⟩
  · intro hz
    apply pow_ne_zero (2^e) hr
    rw [← h₁, hz, zero_pow two_ne_zero, mul_zero]
  · intro x y hy
    rw [← CharTwo.sq_inj]
    apply mul_left_cancel₀ (mul_ne_zero hr hb)
    rw [h x y hy, mul_pow, ← mul_assoc, h₁]

/-- Comparing the first component at two nonzero arguments determines the
leading coefficient and the translated constant. -/
private lemma compare_values {r c B w : k} (hr : r ≠ 0) (hc : c ≠ 0)
    (hw : w ≠ 0) (hw₁ : w ≠ 1) (hscale : r * b * c^2 = r^(2^e))
    (h : ∀ x : k, x ≠ 0 → c * r^(2^e) * ((x^(2^e))^4 + B^(2^e)) =
      r * (c^4 * (x^(2^e))^4 + B * b^4)) :
    b = c ∧ B^(2^e) = B := by
  have hw' : (w^(2^e))^4 ≠ 1 := by
    intro h'
    apply hw₁
    apply iterateFrobenius_inj k 2 e
    apply iterateFrobenius_inj k 2 2
    simpa only [map_one, iterateFrobenius_def, show (2 : ℕ)^2 = 4 by decide] using h'
  have h₁ := h 1 one_ne_zero
  simp only [one_pow, mul_one] at h₁
  have hlead : c * r^(2^e) = r * c^4 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hw')
    linear_combination h w hw - h₁
  have heq : b = c := by
    apply mul_left_cancel₀ (mul_ne_zero hr (pow_ne_zero 3 hc))
    linear_combination c * hscale + hlead
  refine ⟨heq, ?_⟩
  rw [hlead, heq] at h₁
  apply mul_left_cancel₀ (mul_ne_zero hr (pow_ne_zero 4 hc))
  linear_combination h₁

/-- On every finite argument the commuting map acts by Frobenius in the
translated coordinate. This only needs the distinct nonzero test arguments
`1` and `a`, so the field can be finite. -/
theorem frob_formula {F : Pair k} (hF : F.Good (2^e) 0) (hc : F.Commutes (2^e) a)
    (hd : F.d = C b) (hb : b ≠ 0) (ha : a ≠ 0) (ha3 : a^3 ≠ 1) :
    ((a^3 + 1) / a^12)^(2^e) = (a^3 + 1) / a^12 ∧
      ∀ x : k, (F.p.eval x / b + 1/a) / a^2 = ((x + 1/a) / a^2)^(2^e) := by
  let r := a^6
  let B := (a^3 + 1) / a^12
  let P (x y : k) := translated a (F.ev (2^e) (original a x y))
  have hr : r ≠ 0 := pow_ne_zero 6 ha
  have hP (x y : k) :
      F.ev (2^e) (original a x y) = original a (P x y) (b * y^(2^e)) := by
    have hy : (F.ev (2^e) (original a x y)).2 = b * y^(2^e) := by
      simp only [ev, hd, homogen_C, original]
    rw [← hy]
    exact (original_translated ha _).symm
  have hpair (x y : k) :
      P (r * (x^4 + B * y^4)) (r * (x^2 * y^2)) =
        r * ((P x y)^4 + B * (b * y^(2^e))^4) ∧
      b * (r * (x^2 * y^2))^(2^e) = r * ((P x y)^2 * (b * y^(2^e))^2) := by
    have h := hc (original a x y)
    rw [dup_original ha, hP, hP, dup_original ha] at h
    refine ⟨?_, congrArg Prod.snd h⟩
    simpa only [translated_original ha] using congrArg (translated a) h
  obtain ⟨c, hc₀, hscale, hform⟩ := first_component (P := P) hr hb
    (fun x y => (hpair x y).2)
  have hfirst (x : k) (hx : x ≠ 0) :
      c * r^(2^e) * ((x^(2^e))^4 + B^(2^e)) = r * (c^4 * (x^(2^e))^4 + B * b^4) := by
    have h := (hpair x 1).1
    simp only [one_pow, mul_one] at h
    rw [hform _ _ (mul_ne_zero hr (pow_ne_zero 2 hx)), hform _ _ one_ne_zero,
      mul_pow, add_pow_char_pow, pow_right_comm x, mul_pow c, ← mul_assoc c] at h
    exact h
  have ha₁ : a ≠ 1 := fun h => ha3 (by rw [h, one_pow])
  obtain ⟨hbc, hB⟩ := compare_values hr hc₀ ha ha₁ hscale hfirst
  refine ⟨hB, ?_⟩
  intro x
  have h := hform ((x + 1/a) / a^2) 1 one_ne_zero
  have ho : original a ((x + 1/a) / a^2) 1 = (x, 1) := original_translated ha (x, 1)
  unfold P at h
  rw [ho, hF.ev_one, hd, eval_C, ← hbc] at h
  apply mul_left_cancel₀ hb
  rw [← h]
  simp only [translated]
  field_simp

/-- The translated constant and each finite fixed point descend to the
subfield fixed by the `e`-fold Frobenius. -/
theorem frob_fixed {F : Pair k} (hF : F.Good (2^e) 0) (hc : F.Commutes (2^e) a)
    (hd : F.d = C b) (hb : b ≠ 0) (ha : a ≠ 0) (ha3 : a^3 ≠ 1) (_he : 0 < e) :
    ((a^3 + 1) / a^12)^(2^e) = (a^3 + 1) / a^12 ∧
      ∀ x : k, F.p.eval x = x * F.d.eval x →
        ((x + 1/a) / a^2)^(2^e) = (x + 1/a) / a^2 := by
  obtain ⟨hB, hx⟩ := frob_formula hF hc hd hb ha ha3
  refine ⟨hB, ?_⟩
  intro x h
  rw [← hx, h, hd, eval_C, mul_div_cancel_right₀ _ hb]

end BinaryCM.Pair
