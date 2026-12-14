import BitDLPStatement
import BinaryPT.PublicStatement

/-!
# The binary numeral in the bit specification

The fuel is internal to the numeral definition. It is sufficient for
every value, including zero. The resulting digit list agrees with
Mathlib's low-bit-first expansion.
-/

namespace BitDLP

theorem digits_eq (fuel n : Nat) (h : n ≤ fuel) : digits fuel n = n.bits := by
  induction fuel generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [digits]
  | succ fuel ih =>
    by_cases hn : n = 0
    · simp [hn, digits]
    rw [digits, if_neg hn, ih (n/2) (by omega)]
    by_cases hp : n%2 = 1
    · have he : n = 2 * (n/2) + 1 := by omega
      have hh := Nat.bit1_bits (n/2)
      rw [← he] at hh
      rw [hh]
      simp [hp]
    · have he : n = 2 * (n/2) := by omega
      have hh := Nat.bit0_bits (n/2) (by omega)
      rw [← he] at hh
      rw [hh]
      simp [hp]

theorem number_eq (n : Nat) : number n = BinaryDLP.number n := by
  simp only [number, BinaryDLP.number, digits_eq n n (le_refl _)]

end BitDLP
