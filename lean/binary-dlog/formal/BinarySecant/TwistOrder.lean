import BinarySecant.Parameters
import BinaryCircle.NuSections

/-!
# Order of the twist in the geometric model

The cyclic quotient has the same rational point count as its source.
The trace kernel contributes that count to the sum of the two orders.
-/

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinarySecant.Parameters

variable {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Fintype k] [DecidableEq k] [DecidableEq K] [DecidableEq L]
    [CharP k 2] [CharP L 2] [IsAlgClosed L]
    {A C : k} {q d n s : ℕ} {D : Elliptic.Data q d (Point K A C) K}
    (S : Extension L D n)

theorem quotient_order (hc : C ≠ 0) :
    Nat.card (G S.R.Z.π') = Kloosterman.count A C := by
  rw [S.R.target_frob, (CyclicModel.counts hc S.R S.onto).1]
  let e : G (π L A S.R.C₁) ≃ {P : Point L A S.R.C₁ // π L A S.R.C₁ P = P} :=
    Equiv.subtypeEquivRight (fun z => mem_G _ z)
  exact (Nat.card_congr e).trans (card_fixed A S.R.ne)

theorem trace_kernel_order (hc : C ≠ 0) :
    Nat.card (tr S.R.Z.π').ker = Kloosterman.count A C := by
  rw [ker_card, S.quotient_order hc]

theorem twist_order (hc : C ≠ 0) (hk : Fintype.card k = q) :
    Nat.card S.Twist = 2*q+2-Kloosterman.count A C := by
  rw [← S.count hk, S.trace_kernel_order hc, Nat.add_sub_cancel]

theorem twist_mod_four (hc : C ≠ 0) (hk : Fintype.card k = q)
    (sz : BinaryTwo.Size d s) (hq : q = s*s) (hm : Kloosterman.count A C = order d q) :
    Nat.card S.Twist % 4 = 2 := by
  rw [S.twist_order hc hk, hm, hq]
  exact complement_mod_four sz

theorem twist_order_bounds (hc : C ≠ 0) (hk : Fintype.card k = q)
    (sz : BinaryTwo.Size d s) (hq : q = s*s) (hm : Kloosterman.count A C = order d q) :
    q+2-4*d ≤ Nat.card S.Twist ∧ Nat.card S.Twist ≤ q+1 := by
  rw [S.twist_order hc hk, hm, hq]
  exact complement_bounds sz

end BinaryCircle.Nu.Extension
