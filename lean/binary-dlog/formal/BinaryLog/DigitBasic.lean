import Mathlib.Data.Fin.Basic

/-! # Complementary radix digits with one high bit removed

A pair consists of a radix digit and its complement. At a designated
position `p`, subtract half the radix from the member of the pair in
the upper half. For an even radix, precisely one member is changed.
-/

namespace BinaryLog.Digits

def digits {d : ℕ} (q : ℕ) (t : Fin d → ℕ) (p : Fin d) (i : Fin d × Bool) : ℕ :=
  let a := if i.2 then q - 1 - t i.1 else t i.1
  a - (if i.1 = p ∧ q / 2 ≤ a then q / 2 else 0)

end BinaryLog.Digits
