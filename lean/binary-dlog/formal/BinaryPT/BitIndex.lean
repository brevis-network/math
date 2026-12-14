import BinaryPT.BitDivision

/-! The index of a bit may be exponentially larger than the input width. -/
namespace BinaryPT

theorem BP.testBit {I : Type} {B X : I → Tree} {u v : I → ℕ}
    (hu : BP B X u) (hv : BP B X v) : BP B X (fun i => (u i).testBit (v i)) := by
  have hk := (hv.nle hu.size).ite hv hu.size
  have hs := hu.bitSize.mono (g := fun i => if v i ≤ (u i).size then v i else (u i).size)
    fun i => by split <;> omega
  have h1 := BP.const hu.base (1 : ℕ)
  have hd := h1.shift hk hs
  apply (((hu.ndiv hd).nmod (BP.const hu.base 2)).eq h1).congr
  intro i
  rw [Nat.testBit_eq_decide_div_mod_eq, one_mul]
  split
  · rfl
  next h =>
    have h₁ := Nat.lt_size_self (u i)
    have h₂ : u i < 2 ^ v i := Nat.size_le.mp (by omega)
    rw [Nat.div_eq_of_lt h₁, Nat.div_eq_of_lt h₂]

theorem BP.treeVal {I : Type} {B X u : I → Tree} (hu : BP B X u) :
    BP B X (fun i => (u i).val) := by
  apply (hu.isPair.bite (BP.const hu.base (Tree.num 0)) hu).of_encode
  intro i
  cases u i <;> rfl

end BinaryPT

