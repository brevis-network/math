import BinaryPT.FitKernel

/-!
# Particular solutions and affine generating lists

Both outputs are computed from the same kind of augmented kernel.
The score of a column against the extra coordinate is a single read.
The resulting programs compute the exact selected solutions even on
singular or inconsistent systems.
-/

namespace BinaryPT.PField

open BinaryLog.Eliminate BinaryTwo Matrix

variable {I : Type} {X : I → Tree} {C K : I → Type}
    [∀ i, Pack (C i)] [∀ i, Pack (K i)]
    [∀ i, Field (K i)] [∀ i, DecidableEq (C i)] [∀ i, FaithfulPack (C i)]
    {cs : ∀ i, List (C i)} {vs : ∀ i, List (Column (Option (C i)) (K i))}

theorem cachedAffine {x : ∀ i, Column (C i) (K i)}
    {v : ∀ i, Column (Option (C i)) (K i)}
    (hK : PField X K) (hcs : P X cs) (hx : P X x) (hv : P X v) :
    P X (fun i => Cached.affine (cs i) (x i) (v i)) := by
  have hcoef := hK.sub hK.one (hK.readColumn hv (.self X) (P.none X C))
  unfold Cached.affine
  apply hcs.saveColumn
  intro J Y σ hs c hc
  exact hK.addFn hs (hK.readColumn hv hs hc.some)
    (hK.mulFn hs (hcoef.pull hs) (hK.readColumn hx hs hc))

variable [∀ i, DecidableEq (K i)] [∀ i, Fintype (C i)]

theorem cachedNormalize (hK : PField X K) (hcs : P X cs) (hvs : P X vs) :
    P X (fun i => Cached.particular (cs i) (vs i)) := by
  have hscores : P X (fun i =>
      Cached.scores (I := Option (C i)) (K := K i) (Pi.single none 1) (vs i)) := by
    unfold Cached.scores
    apply hvs.map
    intro J Y σ hs v _ hv
    refine (hv.pair ((hK.pull hs).readColumn hv (.self Y)
      (P.none Y (fun j => C (σ j))))).congr ?_
    intro j
    simp only [single_dotProduct, one_mul, id_eq]
  unfold Cached.particular
  apply hcs.saveColumn
  intro J Y σ hs c hc
  exact hK.cachedPick hscores hs hc.some

theorem cachedGenerate (hK : PField X K) (hcs : P X cs) (hvs : P X vs) :
    P X (fun i => Cached.generate (cs i) (vs i)) := by
  have hx := hK.cachedNormalize hcs hvs
  unfold Cached.generate
  apply hx.cons
  apply hvs.map
  intro J Y σ hs v _ hv
  exact (hK.pull hs).cachedAffine (hcs.pull hs) (hx.pull hs) hv

variable {R : I → Type} [∀ i, Pack (R i)]
    {rs : ∀ i, List (R i)} {A : ∀ i, Matrix (R i) (C i) (K i)} {b : ∀ i, R i → K i}

theorem cachedParticular (hK : PField X K) (hA : PF₂ X (fun i j u => A i j u))
    (hb : PF X b) (hrs : P X rs) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    PF X (fun i => (Cached.particular (cs i)
      (Cached.cachedKernel (BinaryLog.Eliminate.augment (A i) (b i))
        (none :: (cs i).map some) (rs i))).read) :=
  hK.readColumn (hK.cachedNormalize hcs (hK.augmentedKernel (A := A) hA hb hrs hcs hc))

theorem solve (hK : PField X K) (hA : PF₂ X (fun i j u => A i j u))
    (hb : PF X b) (hrs : P X rs) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    PF X (fun i => BinaryLog.Eliminate.solve (A i) (b i) (rs i) (cs i)) := by
  intro J Y σ hs c h
  refine (hK.cachedParticular (A := A) hA hb hrs hcs hc hs h).congr ?_
  intro j
  exact congrFun (Cached.particular_eq _ _ (hc (σ j)) _) (c j)

theorem cachedAll (hK : PField X K) (hA : PF₂ X (fun i j u => A i j u))
    (hb : PF X b) (hrs : P X rs) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    P X (fun i => Cached.all (A i) (b i) (cs i) (rs i)) :=
  hK.cachedGenerate hcs (hK.augmentedKernel (A := A) hA hb hrs hcs hc)

end BinaryPT.PField
