import BinaryPT.BitIndex
import BinaryPT.BitBezout
import BinaryPT.BitNormalize

/-! Every numerical instruction has a program over the elementary operations.
Its resource budget can depend on the output width, even though the only
input supplied to the program is the initial tree. -/
namespace BinaryPT

theorem BP.operation {I : Type} {B X : I → Tree} {x y : I → ℕ}
    (op : Op) (hx : BP B X x) (hy : BP B X y)
    (hs : Small B (fun i => (op.act (x i) (y i)).size)) :
    BP B X (fun i => op.act (x i) (y i)) := by
  cases op with
  | add => exact hx.nadd hy
  | sub => exact hx.nsub hy
  | mul => exact hx.nmul hy
  | div => exact hx.ndiv hy
  | mod => exact hx.nmod hy
  | pow => exact hx.npow hy hs
  | lt => exact hx.nlt hy
  | le => exact hx.nle hy
  | size => exact hx.size
  | log2 => exact hx.log2
  | bit => exact hx.testBit hy
  | gcd => exact hx.gcd hy
  | magA => exact (hx.gcdA hy).inatAbs
  | magB => exact (hx.gcdB hy).inatAbs
  | negA => exact (hx.gcdA hy).isNeg
  | negB => exact (hx.gcdB hy).isNeg

namespace StackVM

/-- A combined width budget is used only in the proof. -/
private def budget (p : Prim) (x : Tree) := Tree.pair x (p.act x)

theorem implements_op_of_verified
    (hc : ∀ {p : Prog}, Verified p → Compiled p) (op : Op) : Implements (.op op) := by
  let t := Prim.op op
  have hin : BP (budget t) id id := BP.input
    ((Small.width _).mono fun _ => le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
  have hs : Small (budget t) (fun x => (op.act x.left.val x.right.val).size) := by
    apply (Small.width _).mono
    intro x
    change (op.act x.left.val x.right.val).size ≤
      x.width + ((op.act x.left.val x.right.val).size + 1) + 1
    omega
  obtain ⟨p,k,hv,hp⟩ := BP.operation op hin.left.treeVal hin.right.treeVal hs
  exact (hc hv).implementsOfRun ((PolyBound.id.add (.const 3)).pow k) hp

end StackVM
end BinaryPT

