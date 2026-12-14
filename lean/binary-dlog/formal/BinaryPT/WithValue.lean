import BinaryPT.Basic

/-!
# Reusing a computed value

A program can evaluate an expensive table once, pair it with its input
and run the continuation on the pair. In the continuation the table is
available by a single projection, including inside nested loops.
-/

namespace BinaryPT

/-- Evaluate `x` once before running the continuation. Its input
family has the same indices, so facts on the original data still apply. -/
theorem P.withValue {I : Type} {X : I → Tree} {A B : I → Type}
    [∀ i, Pack (A i)] [∀ i, Pack (B i)] {x : ∀ i, A i} {z : ∀ i, B i}
    (hx : P X x)
    (body : ∀ {Y : I → Tree}, Sub X Y id → P Y x → P Y z) :
    P X z := by
  let Y (i : I) := Tree.pair (X i) (encode (x i))
  have hy := P.input Y
  have h : P Y z := body hy.left hy.right
  exact h.pull (σ := id) ((P.input X).treePair hx.raw)

end BinaryPT
