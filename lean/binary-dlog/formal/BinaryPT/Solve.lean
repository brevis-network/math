import BinaryPT.TapeRelabel
import BinaryPT.PublicArithmetic

/-!
# Polynomial-time discrete logarithms in binary fields

The proposition is defined in PublicStatement.lean using only Mathlib.
The machine, the number of symbols, the number of states, and the
polynomial time bound are fixed before the input word is quantified.
-/

namespace BinaryDLP

theorem polynomial_time : PolynomialTime := transport arithmetic_correct

end BinaryDLP

