import BinaryPT.TowerLabels
import BinaryPT.SmallField
import BinaryPT.Vector

/-!
# Arithmetic of the three fields of the tower

The two binary searches have respectively q and q² candidates. The
ambient extension receives the coefficients of its defining modulus
from the marked fibre construction. Only its degree and base field
order are needed in addition to the coefficients.
-/

namespace BinaryPT.Params

open BinaryCircle
open BinaryCircle.SmallField (Base Quadratic)

variable {I : Type} {X : I → Tree} {n : I → ℕ} (p : Params X n)

theorem baseModulus : P X (fun i => (SmallField.baseInput (n i) (p.four i)).modulus) :=
  p.cardinal.log2.smallFieldFirst (p.qsmall.congr fun i => SmallField.binary_order (n i))

theorem quadraticModulus :
    P X (fun i => (SmallField.quadraticInput (n i) (p.four i)).modulus) :=
  p.quadraticBits.smallFieldFirst
    ((p.qsmall.pow 2).congr fun i => SmallField.quadratic_order (n i))

theorem baseField : PField X (fun i => Base (n i) (p.four i)) :=
  (PField.zmodTwo X).extension
    (fun i => SmallField.modulus _ (SmallField.degree_pos _ (p.four i)))
    p.baseModulus p.cardinal.log2 p.cardinal.small_log2 (P.const X (Fintype.card (ZMod 2)))

theorem quadraticField : PField X (fun i => Quadratic (n i) (p.four i)) :=
  (PField.zmodTwo X).extension
    (fun i => SmallField.modulus _
      (Nat.mul_pos (by decide : 0 < 2) (SmallField.degree_pos _ (p.four i))))
    p.quadraticModulus p.quadraticBits p.quadraticBitsSmall (P.const X (Fintype.card (ZMod 2)))

theorem baseGenerator : P X (fun i => (SmallField.baseInput (n i) (p.four i)).gen) :=
  (PField.zmodTwo X).extensionGen
    (fun i => SmallField.modulus _ (SmallField.degree_pos _ (p.four i)))
    p.baseModulus p.cardinal.log2 p.cardinal.small_log2

variable (f : ∀ i, Rabin.Modulus (Base (n i) (p.four i)) (2*n i))

theorem baseAmbient :
    PF X (fun i => ⇑(algebraMap (Base (n i) (p.four i)) (f i).Extension)) :=
  p.baseField.extensionMap f p.d p.dsmall

theorem ambientField (hf : P X (fun i => (f i).cs)) :
    PField X (fun i => (f i).Extension) :=
  p.baseField.extension f hf p.d p.dsmall
    (p.cardinal.congr fun i => (SmallField.base_card (n i) (p.four i)).symm)

theorem ambientGenerator (hf : P X (fun i => (f i).cs)) :
    P X (fun i => (f i).gen) :=
  p.baseField.extensionGen f hf p.d p.dsmall

end BinaryPT.Params
