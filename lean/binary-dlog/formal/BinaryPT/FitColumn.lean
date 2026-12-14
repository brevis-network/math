import BinaryPT.FitLookup
import BinaryPT.Field
import BinaryPT.ListMap
import BinaryTwo.Cached

/-!
# Explicit columns for elimination over a field

The code of a column contains its stored index and value pairs in order.
A read is a first-match lookup, with zero as its default. Matrix rows are
materialized by evaluating a uniform entry program on enumerated indices.
-/

namespace BinaryPT

open BinaryLog.Eliminate BinaryTwo

instance {C K : Type} [Pack C] [Pack K] : Pack (Column C K) :=
  ⟨fun v => encode v.entries⟩

theorem encode_column {C K : Type} [Pack C] [Pack K] (v : Column C K) :
    encode v = encode v.entries := rfl

variable {I : Type} {X : I → Tree} {C K : I → Type}
    [∀ i, Pack (C i)] [∀ i, Pack (K i)]
    {cs : ∀ i, List (C i)} {v : ∀ i, Column (C i) (K i)}

theorem P.columnEntries (hv : P X v) : P X (fun i => (v i).entries) := hv

theorem P.saveColumn {r : ∀ i, C i → K i} (hcs : P X cs) (hr : PF X r) :
    P X (fun i => save (cs i) (r i)) := by
  change P X (fun i => (cs i).map (fun c => (c, r i c)))
  apply hcs.map
  intro J Y σ hs c _ hc
  exact hc.pair (hr hs hc)

section Matrix

variable {R : I → Type} [∀ i, Pack (R i)]
    {rs : ∀ i, List (R i)} {A : ∀ i, Matrix (R i) (C i) (K i)} {b : ∀ i, R i → K i}

theorem P.storeMatrix (hA : PF₂ X (fun i j u => A i j u)) (hrs : P X rs) (hcs : P X cs) :
    P X (fun i => Cached.store (A i) (cs i) (rs i)) := by
  unfold Cached.store
  apply hrs.map
  intro J Y σ hs r _ hr
  apply (hcs.pull hs).saveColumn
  intro L Z τ ht c hc
  exact hA (hs.trans ht) (hr.pull ht) hc

theorem PField.augment [∀ i, Field (K i)] (hK : PField X K)
    (hA : PF₂ X (fun i j u => A i j u)) (hb : PF X b) :
    PF₂ X (fun i j u => BinaryLog.Eliminate.augment (A i) (b i) j u) := by
  intro J Y σ hs j u hj hu
  apply hu.optionElim ((hK.pull hs).neg (hb hs hj))
  intro L Z τ ht c hc
  exact hA (hs.trans ht) (hj.pull ht) hc

end Matrix

namespace PField

variable [∀ i, Field (K i)] [∀ i, DecidableEq (C i)] [∀ i, FaithfulPack (C i)]

theorem readColumn (hK : PField X K) (hv : P X v) :
    PF X (fun i => (v i).read) := by
  intro J Y σ hs c hc
  exact ((hv.columnEntries.pull hs).lookup hc).getD (hK.zero.pull hs)

theorem single {c : ∀ i, C i} (hK : PField X K) (hc : P X c) :
    PF X (fun i => Pi.single (c i) (1 : K i) : ∀ i, C i → K i) := by
  intro J Y σ hs u hu
  refine ((hu.eq (hc.pull hs)).ite (hK.one.pull hs) (hK.zero.pull hs)).congr ?_
  intro j
  simp [Pi.single_apply]

theorem standard (hK : PField X K) (hcs : P X cs) :
    P X (fun i => BinaryLog.Eliminate.standard (K i) (cs i)) := by
  unfold BinaryLog.Eliminate.standard
  apply hcs.map
  intro J Y σ hs c _ hc
  exact (hcs.pull hs).saveColumn ((hK.pull hs).single hc)

end PField
end BinaryPT
