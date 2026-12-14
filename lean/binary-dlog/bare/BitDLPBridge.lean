import BitDLPValid
import BitDLPNumbers
import BitDLPTape

/-!
# Bit words and polynomial residues give the same answers

The equivalences apply to all input and output words. They do not use
any property of the algorithm or the existence theorem.
-/

namespace BitDLP

open BinaryDLP (poly)

theorem answer_iff (f g h out : Word) :
    Answer f g h out ↔ BinaryDLP.Answer (poly f) (poly g) (poly h) out := by
  simp only [Answer, BinaryDLP.Answer, eqMod_iff, number_eq, poly_one]

theorem correct_iff (w out : Word) :
    Correct w out ↔ BinaryDLP.Correct w out := by
  simp only [Correct, BinaryDLP.Correct, valid_iff, answer_iff]

theorem of_polynomial_time (pt : BinaryDLP.PolynomialTime) : PolynomialTime :=
  machine pt fun w out h => (correct_iff w out).mpr h

end BitDLP
