import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Arithmetic behind the common list of Frobenius translates. This file
does not assert the geometry, complexity, or analytic parts of the algorithm. -/

namespace ECIdentity.FrobeniusDigits

section Descent

variable {R : Type*} [CommRing R]

theorem reduce_step (a b h t B x : R) :
    a+b*x - ((a-B*h) + x*((b+t*h) - h*x)) =
      h*(x^2-t*x+B) := by ring

theorem digit_step (a b h t B x : R) (rel : x^2-t*x+B = 0) :
    a+b*x = (a-B*h) + x*((b+t*h) - h*x) := by
  apply sub_eq_zero.mp
  rw [reduce_step, rel, mul_zero]

theorem horner_step (a b t B x z : R) (rel : x^2-t*x+B = 0) :
    z+x*(a+b*x) = (z-B*b)+(a+t*b)*x := by
  have aux : b*(x^2-t*x+B) = 0 := by rw [rel, mul_zero]
  linear_combination aux

theorem no_zero_difference {F : Type*} [Field F]
    {t B x p q h : F} (hf : x^2-t*x+B ≠ 0) (hh : h ≠ 0)
    (hd : p-q = (x^2-t*x+B)*h) : p ≠ q := by
  rw [← sub_ne_zero, hd]
  exact mul_ne_zero hf hh

end Descent

section Contraction
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem next_pair {a b h t w r : R} (hr : 3 ≤ r)
    (ha : |a| ≤ w) (hb : r^2 * |b| ≤ w)
    (ht : |t| ≤ 2*r^2)
    (hd : 2*|a-r^4*h| ≤ r^4) :
    max |b+t*h| (r^2 * |-h|) ≤ w/r + r^2 := by
  have hp : 0 < r := by linarith
  have hw : 0 ≤ w := le_trans (abs_nonneg _) ha
  have hc : 2*r^4*|h| ≤ 2*w+r^4 := by
    have sub := abs_sub a (a-r^4*h)
    rw [sub_sub_cancel, abs_mul, abs_of_nonneg (show 0 ≤ r^4 by positivity)] at sub
    linarith
  have hr2 : 0 < r^2 := by positivity
  have hbound : r^2*(w/r+r^2) = r*w+r^4 := by
    field_simp
  have weight : 3*w ≤ r*w := mul_le_mul_of_nonneg_right hr hw
  rw [abs_neg]
  refine max_le ?_ ?_
  · have up : |b+t*h| ≤ |b|+2*r^2*|h| := by
      have ab := abs_add_le b (t*h)
      rw [abs_mul] at ab
      exact le_trans ab (add_le_add_right (mul_le_mul_of_nonneg_right ht (abs_nonneg _)) _)
    apply le_of_mul_le_mul_left _ hr2
    rw [hbound]
    have step := mul_le_mul_of_nonneg_left up hr2.le
    linarith
  · apply le_of_mul_le_mul_left _ hr2
    rw [hbound]
    linarith [show 0 ≤ r^4 by positivity]

theorem many_steps (w : ℕ → R) {r : R} (hr : 3 ≤ r)
    (step : ∀ j, w (j+1) ≤ w j / r + r^2) (k : ℕ) :
    w k ≤ w 0 / r^k + 2*r^2 := by
  have hp : 0 < r := by linarith
  induction k with
  | zero => simpa using (show w 0 ≤ w 0 + 2*r^2 by nlinarith [sq_nonneg r])
  | succ k ih =>
    have aux := div_le_div_of_nonneg_right ih hp.le
    rw [add_div] at aux
    have same : w 0 / r^k / r = w 0 / r^(k+1) := by rw [pow_succ, div_mul_eq_div_div]
    rw [same] at aux
    have small : 2*r^2 / r ≤ r^2 := by
      rw [div_le_iff₀ hp]
      nlinarith [mul_nonneg (show 0 ≤ r-2 by linarith) (sq_nonneg r)]
    linarith [step k]

end Contraction

section Twists

variable {F : Type*} [Field F] [DecidableEq F]

theorem eigenvector_gate {q : ℕ} (hq : 1 ≤ q)
    {a x : F} (ha : a ≠ 0) (eigen : x^q = a*x) :
    1-a⁻¹*x^(q-1) = if x = 0 then 1-a⁻¹*(0:F)^(q-1) else 0 := by
  split
  · rename_i h
    rw [h]
  · rename_i hx
    have fact : x^(q-1) = a := by
      apply mul_right_cancel₀ hx
      rw [← pow_succ, Nat.sub_add_cancel hq, eigen]
    rw [fact, inv_mul_cancel₀ ha, sub_self]

theorem zero_gate {q : ℕ} (hq : 1 < q)
    {a x : F} (ha : a ≠ 0) (eigen : x^q = a*x) :
    1-a⁻¹*x^(q-1) = if x = 0 then 1 else 0 := by
  rw [eigenvector_gate hq.le ha eigen, zero_pow (show q-1 ≠ 0 by omega)]
  simp

theorem adjacent_exponents (p k l : ℕ) (h : k ≤ l) :
    p^k * (p^(l-k)-1) = p^l - p^k := by
  rw [Nat.mul_sub, ← pow_add, Nat.add_sub_of_le h, mul_one]

theorem total_exponent {p : ℕ} (hp : 1 ≤ p) (k : ℕ → ℕ)
    (k0 : k 0 = 0) (step : ∀ i, k i ≤ k (i+1)) (d : ℕ) :
    ∑ i ∈ Finset.range d, p^(k i) * (p^(k (i+1)-k i)-1) = p^(k d)-1 := by
  induction d with
  | zero => simp [k0]
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, adjacent_exponents _ _ _ (step d)]
    have big := Nat.pow_le_pow_right hp (step d)
    have one := Nat.one_le_pow (k d) p hp
    omega

omit [DecidableEq F] in
theorem block_product (x : F) {p : ℕ} (hp : 1 ≤ p) (k : ℕ → ℕ)
    (k0 : k 0 = 0) (step : ∀ i, k i ≤ k (i+1)) (d : ℕ) :
    ∏ i ∈ Finset.range d, (x^(p^(k i)))^(p^(k (i+1)-k i)-1) =
    x^(p^(k d)-1) := by
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, total_exponent hp k k0 step]

end Twists

#print axioms reduce_step
#print axioms digit_step
#print axioms horner_step
#print axioms no_zero_difference
#print axioms next_pair
#print axioms many_steps
#print axioms eigenvector_gate
#print axioms zero_gate
#print axioms adjacent_exponents
#print axioms total_exponent
#print axioms block_product

end ECIdentity.FrobeniusDigits
