import BinaryCircle.SmallModels
import BinaryCircle.MarkedConstruction
import BinaryCircle.Comparison

/-!
# Computing the complete tower of auxiliary fields

The field constructor enumerates the two small binary fields, selects
a curve and a rational torsion point over the first, and uses a marked
fibre to define the larger extension. The search for the marked fibre
has a proof of success for every accepted curve. We retain the choice
of the target curve order as a parameter for other comparison arguments.
-/

namespace BinaryCircle

open BinaryHecke
open BinaryTwo.Parameters (s q size_input curveOrder)
open SmallField (Base enc)
open InputEmbedding (Input)

variable {n : ℕ} {G : Type*} [Field G] [CharP G 2]
  (D : Input n G) (hG : Nat.card G=2^n) (hn : 4 ≤ n) (H : ℕ)

def initializeAt : Option (Fields n G) :=
  (CurveSearch.select (enc n hn) (by omega : 2 < 2*n) H).map fun b =>
    Fields.of_modulus D hG hn (MarkedConstruction.modulus (enc n hn) b (by omega) rfl)

theorem initializeAt_of_selected {b : CurveSearch.Rational (Base n hn) (2*n) H}
    (hb : CurveSearch.select (enc n hn) (by omega : 2 < 2*n) H = some b) :
    initializeAt D hG hn H = some (Fields.of_modulus D hG hn
      (MarkedConstruction.modulus (enc n hn) b (by omega) rfl)) := by
  rw [initializeAt,hb]
  rfl

theorem initializeAt_success
    (sel : ∃ b, CurveSearch.select (enc n hn) (by omega : 2 < 2*n) H = some b) :
    ∃ M, initializeAt D hG hn H = some M := by
  obtain ⟨b,hb⟩ := sel
  exact ⟨_,initializeAt_of_selected D hG hn H hb⟩

theorem initializeAt_traces (R : Model.RealizesCyclicTraces (Base n hn))
    {M : Fields n G} (hm : initializeAt D hG hn H = some M) :
    Model.RealizesCyclicTraces M.base := by
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp hm
  exact R

/-- Target order for the comparison using both pencils. -/
def fieldsFor : Option (Fields n G) :=
  initializeAt D hG hn (curveOrder (2*n) (q (2*n)))

theorem fieldsFor_success (R : Model.RealizesCyclicTraces (Base n hn)) :
    ∃ M, fieldsFor D hG hn = some M := by
  apply initializeAt_success
  have sz := size_input hn
  have he : Even (2*n) := even_two_mul _
  obtain ⟨W,hW,hcard,P,hP⟩ := sz.choose_ordered_curve he R (SmallField.base_card n hn)
  have he' : 2 ∣ Nat.card W.toAffine.Point := hcard.symm ▸ (sz.curve_order he).2.1
  obtain ⟨A,c,hc,ho,hpoint⟩ := BinaryHermite.Curve.ordinary_point W he' P hP
  exact CurveSearch.select_spec _ _ ⟨A,c,hc,ho.trans hcard,hpoint⟩

end BinaryCircle
