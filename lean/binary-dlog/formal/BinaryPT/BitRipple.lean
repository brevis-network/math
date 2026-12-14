import BinaryPT.BitRippleDef
import BinaryPT.BitRippleStages
import BinaryPT.BitCarry

/-!
# Binary addition and truncated subtraction on the stack machine

The per-column loop consumes at least one input digit on each pass. The
linear bound includes the two reversals of the first operand, handling the
last carry or borrow, and writing the self-delimiting result.
-/

namespace BinaryPT.StackVM

namespace RippleVM

open BitCarry

def circuit (sub : Bool) : Machine := prepare.seq ((walk sub).seq (complete sub))

theorem run_linear (sub : Bool) (x y : ℕ) (s a : Word) :
    (circuit sub).Runs (io ((Tree.pair (.num x) (.num y)).bits ++ s) a)
      (io ((Tree.num (if sub then x - y else x + y)).bits ++ s) a)
      (10 * x.size + 6 * y.size + 11) := by
  have h₁ := prepare_runs x y s a
  have h₂ := walk_runs sub x.bits y.bits false [] s a
  rw [List.append_nil] at h₂
  have h₃ := complete_runs sub (raw sub x.bits y.bits false).2
    (raw sub x.bits y.bits false).1.reverse s a
  rw [correct, List.length_reverse] at h₃
  have len := raw_length sub x.bits y.bits false
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len] at len h₂
  exact (h₁.seq (h₂.seq h₃)).mono (by omega)

theorem time_bound (u v : ℕ) : 10 * u + 6 * v + 11 ≤ (u + v + 2)^4 := by
  by_cases h : u + v = 0
  · rw [h]
    omega
  · have hp := Nat.pow_le_pow_left (show 3 ≤ u + v + 2 by omega) 3
    rw [Nat.pow_succ]
    exact (show 10 * u + 6 * v + 11 ≤ 3^3 * (u + v + 2) by omega).trans
      (Nat.mul_le_mul_right _ hp)

theorem run (sub : Bool) (x y : ℕ) (s a : Word) :
    (circuit sub).Runs (io ((Tree.pair (.num x) (.num y)).bits ++ s) a)
      (io ((Tree.num (if sub then x - y else x + y)).bits ++ s) a)
      ((x.size + y.size + 2)^4) :=
  (run_linear sub x y s a).mono (time_bound _ _)

end RippleVM

theorem ripple_add : Ripple .add :=
  ⟨RippleVM.circuit false, 4, RippleVM.run false⟩

theorem ripple_sub : Ripple .sub :=
  ⟨RippleVM.circuit true, 4, RippleVM.run true⟩

end BinaryPT.StackVM
