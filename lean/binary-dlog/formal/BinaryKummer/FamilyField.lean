import BinaryKummer.FamilyVector

/-!
# The vector field instance

The inverse of a nonzero vector uses binary powering to `#L^d-2`.
Only the coefficient field `L` is enumerated by the implementation.
The quotient and its power basis certify the laws of the operations.
-/

namespace BinaryKummer.Family.Element

open Polynomial

variable {L : Type*} [Field L] {d : ℕ} {z : L}

private theorem product_assoc (hd : 0 < d) (x y w : Element d z) :
    x*y*w = x*(y*w) := by
  apply value_injective hd z
  simp only [value_mul hd,mul_assoc]

private theorem value_pow (hd : 0 < d) (x : Element d z) (n : ℕ) :
    value (npowBinRec n x) = value x ^ n := by
  let _ : Semigroup (Element d z) := { mul_assoc := product_assoc hd }
  induction n with
  | zero => rw [npowBinRec_zero,value_one hd,pow_zero]
  | succ n ih => rw [npowBinRec_succ,value_mul hd,ih,pow_succ]

variable [Fintype L] [DecidableEq L]

instance : Inv (Element d z) :=
  ⟨fun x => if x = 0 then 0 else npowBinRec (Fintype.card L ^ d - 2) x⟩

variable [hi : Fact (Irreducible (X^d-C z))]

omit [Fintype L] [DecidableEq L] in
private theorem positive (d : ℕ) (z : L) [h : Fact (Irreducible (X^d-C z))] : 0 < d :=
  Nat.pos_iff_ne_zero.mpr (ne_zero_of_irreducible_X_pow_sub_C h.out)

private theorem cancel_inverse (x : Element d z) (hx : x ≠ 0) : x*x⁻¹ = 1 := by
  have hd := positive d z
  let P := X^d-C z
  have hm : P.Monic := monic_X_pow_sub_C z hd.ne'
  have hcard : Nat.card (AdjoinRoot P) = Fintype.card L ^ d := by
    let _ := hm.finite_adjoinRoot
    rw [Module.natCard_eq_pow_finrank (K := L),Nat.card_eq_fintype_card,
      (AdjoinRoot.powerBasis hm.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
    exact congrArg ((Fintype.card L)^·) natDegree_X_pow_sub_C
  have hpos : 1 < Fintype.card L ^ d :=
    Nat.one_lt_pow hd.ne' (Fintype.one_lt_card (α := L))
  have : Finite (AdjoinRoot P) := Nat.finite_of_card_ne_zero
    (hcard.symm ▸ (by omega : Fintype.card L ^ d ≠ 0))
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have hcard' : Fintype.card (AdjoinRoot P) = Fintype.card L ^ d :=
    Nat.card_eq_fintype_card.symm.trans hcard
  have hx' : value x ≠ 0 := fun he => hx (value_injective hd z (he.trans value_zero.symm))
  apply value_injective hd z
  have hinv : x⁻¹ = npowBinRec (Fintype.card L ^ d - 2) x := if_neg hx
  rw [hinv,value_mul hd,value_pow hd,← pow_succ',value_one hd,
    show Fintype.card L ^ d - 2 + 1 = Fintype.card L ^ d - 1 by omega,← hcard']
  exact FiniteField.pow_card_sub_one_eq_one _ hx'

/-- The ordinary field interface is available from the coefficient
presentation, the degree and an irreducibility proof. -/
instance instField : Field (Element d z) := by
  have hd := positive d z
  refine Field.ofMinimalAxioms _ ?_ ?_ ?_ (product_assoc hd) ?_ ?_
    cancel_inverse ?_ ?_ ?_
  · intro x y w
    apply value_injective hd z
    simp only [value_add,add_assoc]
  · intro x
    apply value_injective hd z
    rw [value_add,value_zero,zero_add]
  · intro x
    apply value_injective hd z
    rw [value_add,value_neg,value_zero,neg_add_cancel]
  · intro x y
    apply value_injective hd z
    rw [value_mul hd,value_mul hd,mul_comm]
  · intro x
    apply value_injective hd z
    rw [value_mul hd,value_one hd,one_mul]
  · exact if_pos rfl
  · intro x y w
    apply value_injective hd z
    simp only [value_mul hd,value_add,left_distrib]
  · refine ⟨0,1,fun he => ?_⟩
    have hh := congrArg value he
    rw [value_zero,value_one hd] at hh
    exact zero_ne_one hh

/-- The coefficient inclusion sends an element to a constant vector. -/
def inclusion (d : ℕ) (z : L) [Fact (Irreducible (X^d-C z))] : L →+* Element d z where
  toFun x := term 0 x
  map_one' := rfl
  map_zero' := by
    apply value_injective (positive d z) z
    rw [value_term (positive d z),map_zero,zero_mul,value_zero]
  map_add' := by
    intro x y
    apply value_injective (positive d z) z
    simp only [value_add,value_term (positive d z),pow_zero,mul_one,map_add]
  map_mul' := by
    intro x y
    apply value_injective (positive d z) z
    simp only [value_mul (positive d z),value_term (positive d z),pow_zero,mul_one,map_mul]

instance instBinary [CharP L 2] : CharP (Element d z) 2 :=
  charP_of_injective_ringHom (inclusion d z).injective 2

/-- Equality with the quotient realization, used in proofs only. -/
noncomputable def realization (d : ℕ) (z : L) [Fact (Irreducible (X^d-C z))] :
    Element d z →+* AdjoinRoot (X^d-C z) where
  toFun := value
  map_zero' := value_zero
  map_one' := value_one (positive d z) z
  map_add' := value_add
  map_mul' := value_mul (positive d z)

def root (d : ℕ) (z : L) : Element d z := term 1 1

theorem root_pow (hd : 1 < d) (z : L) [Fact (Irreducible (X^d-C z))] :
    (root d z)^d = inclusion d z z := by
  apply (realization d z).injective
  rw [map_pow]
  change value (term (d := d) (z := z) 1 1) ^ d = value (term (d := d) (z := z) 0 z)
  rw [value_term hd,value_term (positive d z),map_one,one_mul,pow_one,
    root_X_pow_sub_C_pow,pow_zero,mul_one]

end BinaryKummer.Family.Element
