import BinaryPT.FitStep
import BinaryPT.FitBound
import BinaryPT.ListMapDedup

/-!
# Uniform elimination of stored rows

The right fold computes the exact suffix kernels of the original
elimination. Deduplication is local to finite-type sums. The original
column list, with its order and repetitions, determines the pivots.
-/

namespace BinaryPT

open BinaryLog.Eliminate BinaryTwo

variable {I : Type} {X : I → Tree} {C K : I → Type}
    [∀ i, Pack (C i)] [∀ i, Pack (K i)]
    {cs : ∀ i, List (C i)}

theorem P.augmentCols (hcs : P X cs) :
    P X (fun i => Option.none :: (cs i).map Option.some) := by
  apply (P.none X C).cons
  apply hcs.map
  intro J Y σ _ c _ hc
  exact hc.some

namespace PField

variable [∀ i, Field (K i)] [∀ i, DecidableEq (C i)] [∀ i, FaithfulPack (C i)]
    [∀ i, DecidableEq (K i)] [∀ i, Fintype (C i)]

private theorem runStepFn (hK : PField X K) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    PF₂ X (fun i (r : Column (C i) (K i)) vs => Cached.step (cs i) r.read vs) := by
  intro J Y σ hs r vs hr hvs
  exact (hK.pull hs).cachedStep (hcs.pull hs) (hcs.dedup.pull hs)
    (fun _ => List.nodup_dedup _) (fun j c => List.mem_dedup.mpr (hc (σ j) c))
    (r := fun j => (r j).read) ((hK.pull hs).readColumn hr) hvs

omit [∀ i, FaithfulPack (C i)] in
private theorem runFoldWidth {rows : ∀ i, List (Column (C i) (K i))}
    (hK : PField X K) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    ∃ k : ℕ, ∀ i j, j ≤ (rows i).length →
      (encode (((rows i).drop j).foldr (fun r vs => Cached.step (cs i) r.read vs)
        (BinaryLog.Eliminate.standard (K i) (cs i)))).width ≤ ((X i).width + 2)^k := by
  obtain ⟨d, hd⟩ := hK.cachedRun_width hcs hc
  refine ⟨d, fun i j _ => ?_⟩
  rw [cachedRun_foldr]
  exact hd i _

theorem cachedRun {rows : ∀ i, List (Column (C i) (K i))}
    (hK : PField X K) (hrows : P X rows) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    P X (fun i => Cached.run (cs i) (rows i)) := by
  have h : P X (fun i => (rows i).foldr (fun r vs => Cached.step (cs i) r.read vs)
      (BinaryLog.Eliminate.standard (K i) (cs i))) := by
    apply hrows.foldr (hK.standard hcs)
    · intro J Y σ hs r vs hr hvs
      exact runStepFn hK hcs hc hs hr hvs
    · exact runFoldWidth (rows := rows) hK hcs hc
  exact h.congr fun i => cachedRun_foldr (cs i) (rows i)

variable {R : I → Type} [∀ i, Pack (R i)]
    {rs : ∀ i, List (R i)} {A : ∀ i, Matrix (R i) (C i) (K i)} {b : ∀ i, R i → K i}

theorem cachedKernel (hK : PField X K) (hA : PF₂ X (fun i j u => A i j u))
    (hrs : P X rs) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    P X (fun i => Cached.cachedKernel (A i) (cs i) (rs i)) :=
  hK.cachedRun (P.storeMatrix (A := A) hA hrs hcs) hcs hc

theorem augmentedKernel (hK : PField X K) (hA : PF₂ X (fun i j u => A i j u))
    (hb : PF X b) (hrs : P X rs) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    P X (fun i => Cached.cachedKernel (BinaryLog.Eliminate.augment (A i) (b i))
      (none :: (cs i).map some) (rs i)) :=
  hK.cachedKernel (A := fun i => BinaryLog.Eliminate.augment (A i) (b i))
    (hK.augment (A := A) hA hb) hrs hcs.augmentCols (fun i => Cached.augmented_cover (hc i))

end PField
end BinaryPT
