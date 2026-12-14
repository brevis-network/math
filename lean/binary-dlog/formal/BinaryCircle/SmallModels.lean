import BinaryCircle.SmallField
import BinaryCircle.RabinModulus
import BinaryCircle.TowerBasis

/-!
# Two computed small fields and a tower over the selected base

The two small fields use the first monic irreducible polynomial at
each binary degree. A supplied degree-2n modulus over the base then
specifies the ambient field. The base map, finite enumeration and
labelling used for curve selection are unchanged in the resulting model.
-/

namespace BinaryCircle

open BinaryTwo.Parameters (q q_log2 q_pow square)
open BinaryTwo.Synthetic (poly)
open InputEmbedding (Input)

namespace SmallField

/-- The selected modulus carries its mathematical certificates. -/
def modulus (m : ℕ) (hm : 0 < m) : Rabin.Modulus (ZMod 2) m :=
  ⟨first m,first_monic m,first_irreducible hm,first_degree m,first_length m⟩

abbrev model (m : ℕ) (hm : 0 < m) := (modulus m hm).Extension

/-- A certified binary modulus gives an ordinary polynomial presentation. -/
def present {m : ℕ} (M : Rabin.Modulus (ZMod 2) m) : Input m M.Extension where
  gen := M.gen
  modulus := M.cs
  coeffs x := List.ofFn x.coeffs
  monic := M.monic
  irreducible := M.irreducible
  root := (InputEmbedding.value_eq _ _).trans M.root
  repr x := (InputEmbedding.value_eq _ _).trans (M.power_basis x)
  length := M.length.le
  width _ := List.length_ofFn.le

theorem model_card (m : ℕ) (hm : 0 < m) : Nat.card (model m hm) = 2^m := by
  rw [Nat.card_eq_fintype_card,(modulus m hm).card,ZMod.card]

def presentation (m : ℕ) (hm : 0 < m) : Input m (model m hm) := present (modulus m hm)

variable (n : ℕ) (hn : 4 ≤ n)

include hn in
theorem degree_pos : 0 < (q (2*n)).log2 := by
  rw [q_log2]
  exact Nat.mul_pos (by decide) (square (by omega : 2 ≤ n)).a_pos

theorem binary_order (n : ℕ) : q (2*n) = 2^(q (2*n)).log2 := by
  rw [q_log2,← q_pow]

theorem quadratic_order (n : ℕ) : (q (2*n))^2 = 2^(2*(q (2*n)).log2) := by
  rw [Nat.mul_comm 2 (q (2*n)).log2,pow_mul,← binary_order]

abbrev Base (n : ℕ) (hn : 4 ≤ n) := model (q (2*n)).log2 (degree_pos n hn)

abbrev Quadratic (n : ℕ) (hn : 4 ≤ n) :=
  model (2*(q (2*n)).log2) (Nat.mul_pos (by decide) (degree_pos n hn))

def baseInput : Input (q (2*n)).log2 (Base n hn) := presentation _ _
def quadraticInput : Input (2*(q (2*n)).log2) (Quadratic n hn) := presentation _ _

theorem base_card : Fintype.card (Base n hn) = q (2*n) :=
  Nat.card_eq_fintype_card.symm.trans ((model_card _ _).trans (binary_order n).symm)

theorem quadratic_card : Fintype.card (Quadratic n hn) = (q (2*n))^2 :=
  Nat.card_eq_fintype_card.symm.trans ((model_card _ _).trans (quadratic_order n).symm)

/-- These are the explicit coefficient-bit labels used by the curve search. -/
def enc : Base n hn ≃ Fin (q (2*n)) :=
  (baseInput n hn).index (model_card _ _) (binary_order n)

def labels : Quadratic n hn ≃ Fin ((q (2*n))^2) :=
  (quadraticInput n hn).index (model_card _ _) (quadratic_order n)

end SmallField

namespace Fields

open SmallField (Base Quadratic baseInput quadraticInput)

variable {n : ℕ} {G : Type*} [Field G] [CharP G 2] (D : Input n G)
  (hG : Nat.card G=2^n) (hn : 4 ≤ n) (f : Rabin.Modulus (Base n hn) (2*n))

theorem modulus_card :
    Nat.card f.Extension=(q (2*n))^(2*n) := by
  rw [Nat.card_eq_fintype_card,f.card,SmallField.base_card]

theorem modulus_binary_card :
    Nat.card f.Extension=2^((q (2*n)).log2*(2*n)) := by
  rw [pow_mul 2 (q (2*n)).log2,← SmallField.binary_order,modulus_card]

/-- Compute the trace coordinates from the two power lists over the
binary field and the base field, in that order. -/
def modulus_basis : BinaryHecke.BinaryRoots.Coordinates f.Extension ((q (2*n)).log2*(2*n)) :=
  let v := fun i : Fin (2*n) => f.gen^i.val
  let b := (baseInput n hn).powers
  InputEmbedding.coordinates (modulus_binary_card hn f) (TowerBasis.product b v)
    (TowerBasis.spans (baseInput n hn).spans
      (TowerBasis.of_powers f.gen VectorField.E.coeffs f.power_basis))

/-- From the input representation and an ambient modulus over the
computed base, construct the entire field presentation. -/
def of_modulus : Fields n G := by
  let m := (q (2*n)).log2
  let b := modulus_basis hn f
  let ι := (quadraticInput n hn).inject b (show 2*m ∣ m*(2*n) from ⟨n,by ring⟩)
    (SmallField.model_card _ _) (modulus_binary_card hn f)
  let e := TowerBasis.baseMap (SmallField.enc n hn) (SmallField.labels n hn) ι
  let _ : Algebra (Base n hn) (Quadratic n hn) := e.toAlgebra
  let _ : Algebra (Quadratic n hn) f.Extension := ι.toAlgebra
  let _ : IsScalarTower (Base n hn) (Quadratic n hn) f.Extension :=
    IsScalarTower.of_algebraMap_eq' (TowerBasis.tower (SmallField.enc n hn) (SmallField.labels n hn) ι)
  exact { base := Base n hn
          quadratic := Quadratic n hn
          ambient := f.Extension
          enc := SmallField.enc n hn
          labels := SmallField.labels n hn
          inject := D.inject b ((dvd_mul_left n 2).trans (dvd_mul_left _ _)) hG
            (modulus_binary_card hn f)
          card := modulus_card hn f
          basis := b }

end Fields
end BinaryCircle
