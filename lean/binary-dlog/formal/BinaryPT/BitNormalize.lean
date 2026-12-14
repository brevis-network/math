import BinaryPT.SemanticsCompiled
import BinaryPT.SemanticsPrim
import BinaryPT.BitRippleDef

/-!
# Normalizing operands for binary arithmetic

A numerical instruction accepts any tree. Projection on a leaf and taking
the numerical value of a pair both return zero. This module implements
these conventions before running arithmetic on a pair of numerical leaves.
-/

namespace BinaryPT.StackVM

/-- A compiled program can implement a primitive if its traces are bounded
in terms of the combined input and output widths. -/
theorem Compiled.implementsOfRun {p : Prog} {t : Prim} (hp : Compiled p)
    {f : ℕ → ℕ} (hf : PolyBound f)
    (h : ∀ x, Run (f (x.width + (t.act x).width)) p x (t.act x)) : Implements t := by
  obtain ⟨m, d, hm⟩ := hp
  obtain ⟨k, hk⟩ := (hf.add (.const 2)).pow d
  exact ⟨m, k, fun x s a => (hm (h x) s a).mono (hk _)⟩

namespace Operands

def asNum : Prog := .branch (.prim .isPair) (.prim (.lit (.num 0))) (.prim .copy)

def normalize : Prog := .pair (.seq (.prim .left) asNum) (.seq (.prim .right) asNum)

theorem compiled_asNum : Compiled asNum :=
  .branch (.prim .isPair) (.prim (.lit _)) (.prim .copy)

theorem compiled_normalize : Compiled normalize :=
  .pair (.seq (.prim .left) compiled_asNum) (.seq (.prim .right) compiled_asNum)

theorem run_asNum {B : ℕ} {x : Tree} (hx : x.width ≤ B) (hb : 2 ≤ B) :
    Run B asNum x (.num x.val) := by
  cases x with
  | num n =>
    exact .no (.prim .isPair hx ((show 1 ≤ 2 by decide).trans hb)) (.prim .copy hx hx)
  | pair a b =>
    exact .yes (.prim .isPair hx (by simpa [Prim.act, Tree.isPair, Tree.width] using hb))
      (.prim (.lit (.num 0)) hx ((show 1 ≤ 2 by decide).trans hb))

theorem projections_width (x : Tree) :
    x.left.width + x.right.width + 1 ≤ x.width + 2 := by
  cases x <;> simp [Tree.width, Tree.left, Tree.right]

theorem asNum_width (x : Tree) : (Tree.num x.val).width ≤ x.width := by
  cases x <;> simp [Tree.width, Tree.val]

theorem sizes (x : Tree) : x.left.val.size + x.right.val.size ≤ x.width := by
  have h := projections_width x
  have hl := asNum_width x.left
  have hr := asNum_width x.right
  rw [Tree.width] at hl hr
  omega

/-- The extra two nodes are needed when the input is the leaf zero. -/
theorem run_normalize (x : Tree) :
    Run (x.width + 2) normalize x (.pair (.num x.left.val) (.num x.right.val)) := by
  have h := projections_width x
  have hl : x.left.width ≤ x.width + 2 := by omega
  have hr : x.right.width ≤ x.width + 2 := by omega
  exact .pair (.seq (.prim .left (by omega) hl) (run_asNum hl (by omega)))
    (.seq (.prim .right (by omega) hr) (run_asNum hr (by omega)))
    ((Nat.succ_le_succ (Nat.add_le_add (asNum_width x.left) (asNum_width x.right))).trans h)

end Operands

/-- Lifting a bit routine to arbitrary input trees preserves both suffixes.
The normalization pass and the arithmetic pass share one polynomial bound. -/
theorem Ripple.implements {op : Op} (h : Ripple op) : Implements (.op op) := by
  obtain ⟨r, d, hr⟩ := h
  obtain ⟨m, k, hm⟩ := Operands.compiled_normalize
  obtain ⟨e, he⟩ := (((PolyBound.id.add (.const 4)).pow k).add (.cap d))
  refine ⟨m.seq r, e, fun x s a => ?_⟩
  have run := (hm (Operands.run_normalize x) s a).seq (hr x.left.val x.right.val s a)
  apply run.mono
  have hb := Nat.pow_le_pow_left (Nat.add_le_add_right (Operands.sizes x) 2) d
  exact ((Nat.add_le_add le_rfl hb).trans (he x.width)).trans
    (Nat.pow_le_pow_left (by omega) _)

end BinaryPT.StackVM
