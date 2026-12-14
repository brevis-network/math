import BinaryPT.Prepared
import BinaryPT.Tower
import BinaryPT.Lang

/-!
# The two points of the prepared bundle

Only a polynomial list of trace coordinates is computed in the
ambient field. The generator is included from the base and the other
point comes from the Lang search.
-/

namespace BinaryPT.CurveBranch

open BinaryCircle
open BinaryPT.Task (Large largeWord large_params)

theorem coordinates : P largeWord (fun i => (basis i).pairs) :=
  large_params.basisPairs modulus coefficients

theorem bundle :
    ∃ B : ∀ i, Bundle i,
      P largeWord (fun i => (B i).A) ∧ P largeWord (fun i => (B i).c) ∧
      P largeWord (fun i => (B i).D.Q) ∧ P largeWord (fun i => (B i).D.P) :=
  arithmetic.prepareCurve (b := curve) (basis := basis) (large_params.baseAmbient modulus)
    curve_fields.1 curve_fields.2.1 curve_fields.2.2 coordinates
    large_params.cardinal large_params.qsmall
    (fun i => SmallField.base_card (n i) i.property.1) cardK cardK_binary hd

end BinaryPT.CurveBranch
