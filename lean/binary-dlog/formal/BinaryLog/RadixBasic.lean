import Mathlib.Algebra.BigOperators.Fin

/-!
# Fixed-length radix vectors

Digits are always ordered from least to most significant.
-/

namespace BinaryLog.Radix

/-- Interpret a fixed-length vector in radix `q`. -/
def pack {d : ℕ} (q : ℕ) (t : Fin d → ℕ) : ℕ :=
  ∑ i, q ^ i.val * t i

/-- The lowest `d` digits, padding on the left by zeros as necessary. -/
def unpack (q d x : ℕ) : Fin d → ℕ :=
  fun i => x / q ^ i.val % q

end BinaryLog.Radix
