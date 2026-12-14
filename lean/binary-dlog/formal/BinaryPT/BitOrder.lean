import BinaryPT.BitNormalize
import BinaryPT.NatBounds

/-!
# Comparing binary naturals by truncated subtraction

The difference vanishes precisely for the non-strict order. Testing
the reverse order and interchanging its two answers yields strict order.
-/

namespace BinaryPT.StackVM

namespace Operands

def leTest : Prog :=
  .seq (.pair (.prim (.op .sub)) (.prim (.lit (.num 0)))) (.prim .eq)

def ltTest : Prog :=
  .branch (.seq (.pair (.prim .right) (.prim .left)) (.prim (.op .le)))
    (.prim (.lit (.num 0))) (.prim (.lit (.num 1)))

private theorem le_width (x : Tree) : ((Prim.op .le).act x).width ≤ 2 :=
  Nat.succ_le_succ (size_toNat_le _)

private theorem difference_eq (x : Tree) :
    Prim.eq.act (.pair ((Prim.op .sub).act x) (.num 0)) = (Prim.op .le).act x := by
  change Tree.num (decide (Tree.num (x.left.val - x.right.val) = Tree.num 0)).toNat =
    Tree.num (decide (x.left.val ≤ x.right.val)).toNat
  exact congrArg (fun b : Bool => Tree.num b.toNat)
    (decide_eq_decide.mpr (Tree.num.injEq _ _ |>.to_iff |>.trans Nat.sub_eq_zero_iff_le))

theorem run_leTest (x : Tree) :
    Run (x.width + 3) leTest x ((Prim.op .le).act x) := by
  have hs := (Nat.size_le_size (Nat.sub_le x.left.val x.right.val)).trans
    ((Nat.le_add_right _ _).trans (sizes x))
  have hw : ((Prim.op .sub).act x).width ≤ x.width + 1 := Nat.succ_le_succ hs
  have hp : (Tree.pair ((Prim.op .sub).act x) (.num 0)).width ≤ x.width + 3 := by
    change ((Prim.op .sub).act x).width + 1 + 1 ≤ _
    omega
  have hq : (Prim.eq.act (.pair ((Prim.op .sub).act x) (.num 0))).width ≤ x.width + 3 := by
    rw [difference_eq]
    exact (le_width x).trans (by omega)
  rw [← difference_eq]
  exact .seq (.pair (.prim (.op .sub) (by omega) (by omega))
    (.prim (.lit (.num 0)) (by omega) (show 1 ≤ _ by omega)) hp)
    (.prim .eq hp hq)

theorem run_ltTest (x : Tree) :
    Run (x.width + 2) ltTest x ((Prim.op .lt).act x) := by
  have hw := projections_width x
  have hs : (Tree.pair x.right x.left).width ≤ x.width + 2 := by
    rw [Tree.width]
    omega
  have hg : Run (x.width + 2)
      (.seq (.pair (.prim .right) (.prim .left)) (.prim (.op .le))) x
      ((Prim.op .le).act (.pair x.right x.left)) :=
    .seq (.pair (.prim .right (by omega) (show x.right.width ≤ _ by omega))
      (.prim .left (by omega) (show x.left.width ≤ _ by omega)) hs)
      (.prim (.op .le) hs ((le_width _).trans (by omega)))
  change Run _ _ _ (.num (decide (x.right.val ≤ x.left.val)).toNat) at hg
  change Run _ _ _ (.num (decide (x.left.val < x.right.val)).toNat)
  by_cases h : x.right.val ≤ x.left.val
  · rw [decide_eq_true h] at hg
    rw [decide_eq_false (not_lt.mpr h)]
    exact .yes hg (.prim (.lit (.num 0)) (by omega) (show 1 ≤ _ by omega))
  · rw [decide_eq_false h] at hg
    rw [decide_eq_true (lt_of_not_ge h)]
    exact .no hg (.prim (.lit (.num 1)) (by omega)
      (by simp only [Prim.act, Tree.width, Nat.size_one]; omega))

end Operands

theorem Implements.le_of_sub_eq (hs : Implements (.op .sub)) (he : Implements .eq) :
    Implements (.op .le) := by
  have hc : Compiled Operands.leTest := .seq (.pair (.prim hs) (.prim (.lit _))) (.prim he)
  exact hc.implementsOfRun (PolyBound.id.add (.const 3)) fun x =>
    (Operands.run_leTest x).mono (by omega)

theorem Implements.lt_of_le (hl : Implements (.op .le)) : Implements (.op .lt) := by
  have hc : Compiled Operands.ltTest :=
    .branch (.seq (.pair (.prim .right) (.prim .left)) (.prim hl))
      (.prim (.lit _)) (.prim (.lit _))
  exact hc.implementsOfRun (PolyBound.id.add (.const 2)) fun x =>
    (Operands.run_ltTest x).mono (by omega)

end BinaryPT.StackVM
