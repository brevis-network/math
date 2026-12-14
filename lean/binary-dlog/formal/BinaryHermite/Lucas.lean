import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# Binary binomial coefficients

The diagonal operator `X^b ∂_b` at a power of two reads a single bit.
The sum of two adjacent bit operators is supported on the middle half
of a residue interval of length eight times the lower scale.
-/

namespace BinaryHermite

open Polynomial

/-- Lucas's theorem specialized to a power of two in the lower index. -/
theorem choose_pow_mod (n k : ℕ) :
    n.choose (2^k) % 2 = (n / 2^k) % 2 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := n) (k := 2^(k+1)) (p := 2)
    rw [Nat.ModEq, pow_succ, Nat.mul_mod_left, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel _ (by decide : 0 < 2)] at h
    rw [Nat.mul_comm (2^k) 2] at h
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact h.trans (ih _)

variable (K : Type*) [Field K] [CharP K 2]

theorem choose_pow (n k : ℕ) :
    (n.choose (2^k) : K) = ↑((n / 2^k) % 2) := by
  rw [CharP.natCast_eq_natCast K 2, Nat.ModEq, choose_pow_mod, Nat.mod_mod]

/-- Interpreting the bit as membership in the upper half of the period. -/
theorem choose_bit (n : ℕ) {b : ℕ} (hb : ∃ k : ℕ, b = 2^k) :
    (n.choose b : K) = if n % (2*b) < b then 0 else 1 := by
  obtain ⟨k,rfl⟩ := hb
  rw [choose_pow, ← Nat.mod_mul_left_div_self]
  split
  · next h => rw [Nat.div_eq_of_lt h, Nat.cast_zero]
  · next h =>
    have hm := Nat.mod_lt n (by positivity : 0 < 2*2^k)
    rw [Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega), Nat.cast_one]

variable {K}

omit [CharP K 2] in
/-- The shift-normalized Hasse derivative is diagonal on coefficients. -/
theorem coeff_X_hasse (P : K[X]) (b n : ℕ) :
    (X^b * hasseDeriv b P).coeff n = (n.choose b : K) * P.coeff n := by
  rw [coeff_X_pow_mul']
  split
  · next h => rw [hasseDeriv_coeff, Nat.sub_add_cancel h]
  · next h => rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

variable (K)

/-- Adjacent bits disagree on the middle half of each period. -/
theorem choose_pair (n : ℕ) {h : ℕ} (hh : ∃ k : ℕ, h = 2^k) :
    (n.choose (4*h) : K) + n.choose (2*h) =
      if 2*h ≤ n % (8*h) ∧ n % (8*h) < 6*h then 1 else 0 := by
  obtain ⟨k,hk⟩ := hh
  have hh₀ : 0 < h := hk.symm ▸ Nat.pow_pos (by decide : 0 < 2)
  have h₂ : ∃ l : ℕ, 2*h = 2^l := ⟨k+1, by rw [hk,pow_succ']⟩
  have h₄ : ∃ l : ℕ, 4*h = 2^l := ⟨k+2, by rw [hk,pow_add]; ring⟩
  rw [choose_bit K n h₄, choose_bit K n h₂, show 2*(4*h) = 8*h by omega,
    show 2*(2*h) = 4*h by omega]
  have hm := Nat.mod_lt n (by omega : 0 < 8*h)
  rw [← Nat.mod_mod_of_dvd n (show 4*h ∣ 8*h from ⟨2, by omega⟩)]
  by_cases ht : n % (8*h) < 4*h
  · rw [Nat.mod_eq_of_lt ht]
    split_ifs <;> first | rfl | exact zero_add _ | exact add_zero _ | omega
  · rw [Nat.mod_eq_sub_mod (by omega : n % (8*h) ≥ 4*h),
      Nat.mod_eq_of_lt (by omega : n % (8*h) - 4*h < 4*h)]
    split_ifs <;> first | rfl | exact add_zero _ | exact CharTwo.add_self_eq_zero _ | omega

end BinaryHermite
