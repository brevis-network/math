import BinaryPT.SemanticsVM

/-! The binary arithmetic interface on a pair of natural-number leaves. -/

namespace BinaryPT.StackVM

/-- A bit-level arithmetic routine may use the private stacks and must
preserve both caller suffixes. Its time bound depends on the input bit
lengths alone. -/
def Ripple (op : Op) : Prop :=
  ∃ m : Machine, ∃ d : ℕ, ∀ (x y : ℕ) (s a : Word),
    m.Runs (io ((Tree.pair (.num x) (.num y)).bits ++ s) a)
      (io ((Tree.num (op.act x y)).bits ++ s) a) ((x.size + y.size + 2)^d)

end BinaryPT.StackVM
