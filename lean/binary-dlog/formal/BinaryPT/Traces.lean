import BinaryPT.TraceGram
import BinaryPT.Range
import BinaryPT.Fit
import BinaryPT.WithValue
import BinaryCircle.InputEmbedding

/-!
# Trace-dual coordinates from a binary spanning list

Both matrix indices run over the binary dimension. The program tabulates
the spanning vectors before elimination and stores the solution column
before pairing its entries with the corresponding vectors.
-/

namespace BinaryPT.Traces

open BinaryHecke BinaryCircle BinaryTwo

variable {I : Type} {X : I → Tree}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]
  {m : I → ℕ} {b : ∀ i, Fin (m i) → K i}

/-- Store the augmented kernel once before normalizing its selected column. -/
private theorem weightColumn (hK : PField X K) (hm : P X m) (hs : Small X m) (hb : PF X b) :
    P X (fun i =>
      let cs := List.finRange (m i)
      let A := BinaryLog.Eliminate.augment (BinaryRoots.gram (b i)) (b i)
      Cached.particular cs (Cached.cachedKernel A (none :: cs.map some) cs)) := by
  have hcs := hm.finRange hs
  have hkernel := hK.augmentedKernel (A := fun i => BinaryRoots.gram (b i))
    (hK.traceGram hm hs hb) hb hcs hcs (fun _ u => List.mem_finRange u)
  apply hkernel.withValue
  intro Y h hv
  exact (hK.pull h).cachedNormalize (hcs.pull h) hv

/-- Read the particular solution selected by the trace-coordinate routine. -/
theorem weights (hK : PField X K) (hm : P X m) (hs : Small X m) (hb : PF X b) :
    PF X (fun i => BinaryRoots.weights (b i)) := by
  intro J Y σ h j hj
  exact hK.readColumn (weightColumn hK hm hs hb) h hj

/-- Construct the exact list consumed by the binary root splitter. -/
theorem coordinates [∀ i, CharP (K i) 2] (hK : PField X K) (hm : P X m)
    (hs : Small X m) (hb : PF X b) (hcard : ∀ i, Nat.card (K i) = 2 ^ m i)
    (hspan : ∀ i, BinaryRoots.Spans (b i)) :
    P X (fun i => (InputEmbedding.coordinates (hcard i) (b i) (hspan i)).pairs) := by
  apply (hm.ofFn hs hb).withValue
  intro Y h ht
  apply (weightColumn (hK.pull h) (hm.pull h) (hs.pull h) ht.ofFn_entries).withValue
  intro Z g hw
  have hg := h.trans g
  apply (hm.pull hg).ofFn (hs.pull hg) (f := fun i j => (b i j, BinaryRoots.weights (b i) j))
  intro J W σ u j hj
  exact (ht.ofFn_entries (g.trans u) hj).pair ((hK.pull hg).readColumn hw u hj)

end BinaryPT.Traces
