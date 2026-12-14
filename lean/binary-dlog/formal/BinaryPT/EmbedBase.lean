import BinaryPT.Field
import BinaryPT.ListMap
import BinaryCircle.TowerBasis

/-!
# Polynomial presentations and maps in a field tower

A binary coefficient list is read by a single Horner pass. The two
power lists in a tower can be queried by splitting a product index.
Only the map back to the quadratic field uses a search, over its
given list of labels.
-/

namespace BinaryPT.PField

open BinaryCircle
open BinaryLog.Search (elements)

variable {I : Type} {X : I → Tree}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {x : ∀ i, K i} {d m : I → ℕ}

theorem inputBit (hK : PField X K) :
    PF X (fun i => (InputEmbedding.bit : ZMod 2 → K i)) := by
  intro J Y σ hs c hc
  exact (hc.eq (P.const Y (0 : ZMod 2))).ite (hK.zero.pull hs) (hK.one.pull hs)

private theorem horner_eq {L : Type} [Field L] (z : L) (cs : List (ZMod 2)) :
    cs.foldr (fun c a => InputEmbedding.bit c + z * a) (0 : L) =
      InputEmbedding.value z cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldr_cons, ih]
    rfl

theorem inputValue {cs : I → List (ZMod 2)} (hK : PField X K) (hx : P X x) (hcs : P X cs) :
    P X (fun i => InputEmbedding.value (x i) (cs i)) := by
  have step : PF₂ X (fun i c (a : K i) => InputEmbedding.bit c + x i * a) := by
    intro J Y σ hs c a hc ha
    exact (hK.pull hs).add (hK.inputBit hs hc) ((hK.pull hs).mul (hx.pull hs) ha)
  exact (hcs.foldr_bounded hK.zero step hK.bounded).congr fun _ => horner_eq _ _

/-- A queried power uses the binary digits of its exponent. -/
theorem powers (hK : PField X K) (hx : P X x) :
    PF X (fun i (j : Fin (d i)) => x i ^ j.val) := by
  intro J Y σ hs j hj
  exact (hK.pull hs).pow (hx.pull hs) hj.finVal

variable {F : I → Type} [∀ i, Field (F i)] [∀ i, Pack (F i)] [∀ i, Algebra (F i) (K i)]

theorem towerProduct {b : ∀ i, Fin (m i) → F i} {v : ∀ i, Fin (d i) → K i}
    (hK : PField X K) (hd : P X d)
    (he : PF X (fun i => ⇑(algebraMap (F i) (K i)))) (hb : PF X b) (hv : PF X v) :
    PF X (fun i => TowerBasis.product (b i) (v i)) := by
  intro J Y σ hs j hj
  have h₁ : P Y (fun t => (finProdFinEquiv.symm (j t)).1) :=
    hj.finVal.ndiv (hd.pull hs)
  have h₂ : P Y (fun t => (finProdFinEquiv.symm (j t)).2) :=
    hj.finVal.nmod (hd.pull hs)
  exact (hK.pull hs).mul (he hs (hb hs h₁)) (hv hs h₂)

variable {J : I → Type} [∀ i, Field (J i)] [∀ i, Pack (J i)] [∀ i, DecidableEq (K i)]
  {q : I → ℕ}

theorem towerBase (hK : PField X K) (hJ : PField X J) (enc : ∀ i, F i ≃ Fin (q i))
    (labels : ∀ i, J i ≃ Fin (q i ^ 2)) (ι : ∀ i, J i →+* K i)
    (hlabels : P X (fun i => elements (labels i))) (hι : PF X (fun i => ⇑(ι i)))
    (he : PF X (fun i => ⇑(algebraMap (F i) (K i)))) :
    PF X (fun i => ⇑(TowerBasis.baseMap (enc i) (labels i) (ι i))) := by
  intro T Y σ hs a ha
  have hfind : P Y (fun t => (elements (labels (σ t))).find? fun y =>
      decide (ι (σ t) y = algebraMap (F (σ t)) (K (σ t)) (a t))) := by
    apply (hlabels.pull hs).find?
    intro U Z τ ht y _ hy
    exact (hK.pull (hs.trans ht)).eq (hι (hs.trans ht) hy) ((he hs ha).pull ht)
  exact hfind.getD (hJ.zero.pull hs)

end BinaryPT.PField
