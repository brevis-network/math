import BinaryPT.InputField
import BinaryPT.Select
import BinaryPT.Marked
import BinaryPT.TowerSmall

/-!
# Uniform selection of the curve and the ambient modulus

Curve existence supplies the proof for `Option.get`. The computed data
come from the ordered finite search, including the kernel generator.
The irreducible extension polynomial is computed from those data.
-/

namespace BinaryPT.CurveBranch

open BinaryCircle BinaryHecke BinarySecant
open BinaryTwo.Parameters (q s)
open BinaryPT.Task (Large largeWord large_params)

abbrev n (i : Large) := i.val.n
abbrev k (i : Large) := SmallField.Base (n i) i.property.1
abbrev J (i : Large) := SmallField.Quadratic (n i) i.property.1
abbrev base (i : Large) := SmallField.enc (n i) i.property.1
abbrev labels (i : Large) := SmallField.labels (n i) i.property.1

theorem hd (i : Large) : 2 < 2*n i := by
  have h : 4 ≤ n i := i.property.1
  omega

theorem hd' (i : Large) : 4 < 2*n i := by
  have h : 4 ≤ n i := i.property.1
  omega

abbrev order (i : Large) := Parameters.order (2*n i) (q (2*n i))

theorem selected (i : Large) :
    (CurveSearch.select (base i) (hd i) (order i)).isSome = true :=
  Option.isSome_iff_exists.mpr (CurveSearch.select_spec (base i) (hd i)
    (BinaryCM.ready (n i) i.property.1 i.property.2))

def curve (i : Large) : CurveSearch.Rational (k i) (2*n i) (order i) :=
  (CurveSearch.select (base i) (hd i) (order i)).get (selected i)

theorem curve_eq (i : Large) :
    CurveSearch.select (base i) (hd i) (order i) = some (curve i) :=
  (Option.some_get (selected i)).symm

theorem curve_fields :
    P largeWord (fun i => (curve i).A) ∧ P largeWord (fun i => (curve i).c) ∧
    P largeWord (fun i => (curve i).Q) :=
  large_params.baseField.selectCurve (enc := base) (b := curve)
    large_params.baseElements large_params.d large_params.dsmall large_params.order curve_eq

def modulus (i : Large) : Rabin.Modulus (k i) (2*n i) :=
  MarkedConstruction.modulus (base i) (curve i) (hd i) rfl

theorem coefficients : P largeWord (fun i => (modulus i).cs) :=
  Marked.modulus (enc := base) (b := curve) large_params.baseField large_params.baseElements
    curve_fields.1 curve_fields.2.1 curve_fields.2.2
    large_params.degree large_params.small hd (fun _ => rfl)

abbrev K (i : Large) := (modulus i).Extension

theorem arithmetic : PField largeWord K :=
  large_params.ambientField modulus coefficients

theorem cardK (i : Large) : Fintype.card (K i) = q (2*n i) ^ (2*n i) :=
  Nat.card_eq_fintype_card.symm.trans (Fields.modulus_card i.property.1 (modulus i))

theorem cardK_binary (i : Large) :
    Fintype.card (K i) = 2 ^ ((q (2*n i)).log2 * (2*n i)) :=
  Nat.card_eq_fintype_card.symm.trans (Fields.modulus_binary_card i.property.1 (modulus i))

abbrev basis (i : Large) := Fields.modulus_basis i.property.1 (modulus i)

theorem dvd_binary (i : Large) : n i ∣ (q (2*n i)).log2 * (2*n i) :=
  (dvd_mul_left _ 2).trans (dvd_mul_left _ _)

def embedding (i : Large) : i.val.G →+* K i :=
  (SmallField.present i.val.M).inject (basis i) (dvd_binary i) i.val.card
    (Fields.modulus_binary_card i.property.1 (modulus i))

abbrev Bundle (i : Large) := BinarySecant.Bundle (k i) (K i) (s (2*n i)) (2*n i)

end BinaryPT.CurveBranch
