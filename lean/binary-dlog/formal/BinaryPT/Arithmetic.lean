import BinaryPT.BitCompare
import BinaryPT.BitWidth
import BinaryPT.BitOps
import BinaryPT.SemanticsLoop

/-!
# Eliminating the arithmetic operations

This is an acyclic lowering. The loop compiler only needs addition and
comparison. These have direct implementations independent of the loop
compiler and of the algorithms for multiplication and extended gcd.
-/

namespace BinaryPT

open StackVM

theorem Wire.implements {p : Prim} (h : Wire p) : Implements p := by
  cases h with
  | copy => exact .copy
  | lit t => exact .lit t
  | left => exact .left
  | right => exact .right
  | isPair => exact .isPair
  | eq => exact .eq
  | width => exact width_of_add .add
  | add => exact .add
  | sub => exact .sub
  | lt => exact .lt
  | le => exact .le

theorem Verified.compiled_of_loop
    (hloop : ∀ {c a b : Prog}, Compiled c → Compiled a → Compiled b →
      Compiled (.loop c a b)) {p : Prog} (h : Verified p) : Compiled p := by
  induction h with
  | prim h => exact .prim h.implements
  | seq _ _ u v => exact .seq u v
  | pair _ _ u v => exact .pair u v
  | branch _ _ _ c u v => exact .branch c u v
  | loop _ _ _ c u v => exact hloop c u v

theorem arithmetic_of_loop
    (hloop : ∀ {c a b : Prog}, Compiled c → Compiled a → Compiled b →
      Compiled (.loop c a b)) : Arithmetic :=
  ⟨width_of_add .add, implements_op_of_verified (Verified.compiled_of_loop hloop)⟩

/-- No arithmetic subroutines remain as assumptions. -/
theorem arithmetic : StackVM.Arithmetic :=
  arithmetic_of_loop fun hc ha hb => .loop hc ha hb .add .lt

end BinaryPT

