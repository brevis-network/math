import BinaryPT.TowerSmall
import BinaryPT.Embed
import BinaryPT.Traces
import BinaryPT.WithValue

/-!
# Trace coordinates and compatible maps of the tower

The product of the two power bases has polynomial length. Trace
coordinates computed from this list permit the quadratic embedding.
The remaining map uses a search over the quadratic labels to enforce
compatibility with the existing constant embedding.
-/

namespace BinaryPT.Params

open BinaryCircle
open BinaryCircle.SmallField (Base baseInput quadraticInput enc labels)
open BinaryTwo.Parameters (q)

variable {I : Type} {X : I → Tree} {n : I → ℕ} (p : Params X n)
  (f : ∀ i, Rabin.Modulus (Base (n i) (p.four i)) (2*n i))
  (hf : P X (fun i => (f i).cs))

include hf

/-- Random access to the ambient binary spanning family. -/
theorem basisVectors :
    PF X (fun i => TowerBasis.product (baseInput (n i) (p.four i)).powers
      (fun j : Fin (2*n i) => (f i).gen ^ j.val)) := by
  intro J Y σ h x hx
  have hK := p.ambientField f hf
  exact hK.towerProduct (F := fun i => Base (n i) (p.four i))
    (b := fun i => (baseInput (n i) (p.four i)).powers)
    (v := fun i (j : Fin (2*n i)) => (f i).gen ^ j.val)
    p.d (p.baseAmbient f)
    (p.baseField.powers (d := fun i => (q (2*n i)).log2) p.baseGenerator)
    (hK.powers (d := fun i => 2*n i) (p.ambientGenerator f hf)) h hx

/-- The exact input for the trace splitter in both embedding computations. -/
theorem basisPairs :
    P X (fun i => (Fields.modulus_basis (p.four i) (f i)).pairs) :=
  Traces.coordinates
    (b := fun i => TowerBasis.product (baseInput (n i) (p.four i)).powers
      (fun j : Fin (2*n i) => (f i).gen ^ j.val))
    (p.ambientField f hf) p.ambient_bits p.ambient_bits_small
    (p.basisVectors f hf) (fun i => Fields.modulus_binary_card (p.four i) (f i))
    (fun i => TowerBasis.spans (baseInput (n i) (p.four i)).spans
      (TowerBasis.of_powers (f i).gen VectorField.E.coeffs (f i).power_basis))

/-- Split the quadratic model's binary polynomial in the ambient field. -/
theorem quadraticRoot :
    P X (fun i => (quadraticInput (n i) (p.four i)).first
      (Fields.modulus_basis (p.four i) (f i))) :=
  (p.ambientField f hf).inputFirst (fun i => quadraticInput (n i) (p.four i))
    (fun i => Fields.modulus_basis (p.four i) (f i)) p.quadraticModulus (p.basisPairs f hf)

/-- Evaluate the coefficient list at the selected root. -/
theorem quadraticAmbient :
    PF X (fun i => ⇑(Tower.quadraticMap (p.four i) (f i))) := by
  intro J Y σ h x hx
  exact ((p.ambientField f hf).pull h).inputValue
    ((p.quadraticRoot f hf).pull h) hx.vectorCoeffs

/-- Find the unique quadratic label whose image agrees with the constant
embedding. Compute the root once before scanning the q² labels. -/
theorem baseQuadratic :
    PF X (fun i => ⇑(Tower.baseMap (p.four i) (f i))) := by
  intro J Y σ h x hx
  apply ((p.quadraticRoot f hf).pull h).withValue
  intro Z g hz
  have hg : Sub X Z σ := h.trans g
  have hK := (p.ambientField f hf).pull hg
  have hι : PF Z (fun j => ⇑(Tower.quadraticMap (p.four (σ j)) (f (σ j)))) := by
    intro U W τ t y hy
    exact (hK.pull t).inputValue (hz.pull t) hy.vectorCoeffs
  exact hK.towerBase (p.quadraticField.pull hg)
    (fun j => enc (n (σ j)) (p.four (σ j))) (fun j => labels (n (σ j)) (p.four (σ j)))
    (fun j => Tower.quadraticMap (p.four (σ j)) (f (σ j))) (p.quadraticElements.pull hg)
    hι (fun {_ _ _} t {_} ha => p.baseAmbient f (hg.trans t) ha) (.self Z) (hx.pull g)

end BinaryPT.Params
