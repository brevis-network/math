import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two

/-! # Binary trace and the scalar of the affine line -/

namespace BinaryHecke.Orbit

open Finset

variable {K : Type*} [Field K] [CharP K 2]

/-- The trace polynomial, without any fixed-field assumption. -/
def tr (k : ℕ) (x : K) : K := ∑ i ∈ Finset.range k, x ^ (2^i)

/-- The q=s⁸ scalar, with normalized trace from q to s⁴. -/
def scalar (s : ℕ) (C : K) : K := C / (C + C^(s^4))

theorem tr_add (k : ℕ) (x y : K) : tr k (x+y) = tr k x + tr k y := by
  simp only [tr,add_pow_char_pow,Finset.sum_add_distrib]

omit [CharP K 2] in
theorem tr_extend (k j : ℕ) (x : K) :
    tr (k+j) x = tr k x + tr j (x^(2^k)) := by
  simp only [tr,Finset.sum_range_add,pow_add,← pow_mul]

theorem tr_double (k : ℕ) (x : K) :
    tr (2*k) x = tr k (x + x^(2^k)) := by
  rw [two_mul,tr_extend,tr_add]

theorem tr_sq (k : ℕ) (x : K) : (tr k x)^2 = tr k (x^2) := by
  rw [tr,← frobenius_def,map_sum,tr]
  apply Finset.sum_congr rfl
  intro i _
  rw [frobenius_def,pow_right_comm]

theorem tr_sq_add (k : ℕ) (x : K) :
    tr k (x^2+x) = x^(2^k)+x := by
  induction k with
  | zero => simp [tr,CharTwo.add_self_eq_zero]
  | succ k ih =>
    rw [tr, Finset.sum_range_succ, ← tr, ih, add_pow_char_pow, pow_right_comm x 2,
      pow_succ (2:ℕ) k, pow_mul]
    grind

theorem tr_fixed {k : ℕ} {x : K} (hx : x^(2^k)=x) :
    tr k (x^2+x) = 0 := by
  rw [tr_sq_add,hx,CharTwo.add_self_eq_zero]

theorem tr_bit {k : ℕ} {x : K} (hx : x^(2^k)=x) :
    tr k x = 0 ∨ tr k x = 1 := by
  have h := tr_fixed hx
  rw [tr_add, ← tr_sq, CharTwo.add_eq_zero] at h
  exact eq_zero_or_one_of_sq_eq_self h

end BinaryHecke.Orbit
