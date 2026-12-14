import BinaryPT.ListMap
import BinaryPT.Point
import BinaryPT.Residues
import BinarySecant.Biased

/-!
# Queries to the biased scalar table

The two searches use the supplied lists in their original order. The
ordinate search visits only the labelled quadratic extension. The second
search reads the projected solution at the first matching active index.
Both searches and the twist test retain their defaults on arbitrary inputs.
-/

namespace BinaryPT

open BinaryHecke BinaryHermite BinarySecant

variable {I : Type} {X : I → Tree} {q d L : I → ℕ}
  {K E U : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  [∀ i, Pack (E i)]
  [∀ i, Field (U i)] [∀ i, Pack (U i)]
  {A c : ∀ i, K i} {mk : ∀ i, K i → K i → E i}
  {ι : ∀ i, U i →+* K i} {labels : ∀ i, U i ≃ Fin ((q i)^2)}

section Ordinate

variable [∀ i, DecidableEq (K i)]

theorem P.sampleOrdinate (hK : PField X K) (hU : PField X U)
    (hA : P X A) (hc : P X c) (hι : PF X (fun i u => ι i u))
    (hlabels : P X (fun i => BinaryLog.Search.elements (labels i)))
    {z : ∀ i, K i} (hz : P X z) :
    P X (fun i => Finish.PlanSearch.ordinate (A i) (c i) (z i) (ι i) (labels i)) := by
  unfold Finish.PlanSearch.ordinate
  apply hι.apply
  refine P.getD (hlabels.find? ?_) hU.zero
  intro J Y σ hs u _ hu
  exact (hK.pull hs).curveEqn (hA.pull hs) (hc.pull hs) (hz.pull hs) (hι hs hu)

theorem PF.sampleLift (hK : PField X K) (hU : PField X U)
    (hA : P X A) (hc : P X c) (hmk : PF₂ X mk) (hι : PF X (fun i u => ι i u))
    (hlabels : P X (fun i => BinaryLog.Search.elements (labels i))) :
    PF X (fun i => Samples.sample (A i) (c i) (mk i) (ι i) (labels i)) := by
  intro J Y σ hs z hz
  exact hmk hs hz (P.sampleOrdinate (hK.pull hs) (hU.pull hs) (hA.pull hs) (hc.pull hs)
    (hι.pull hs) (hlabels.pull hs) hz)

end Ordinate

variable [∀ i, AddCommGroup (E i)] [∀ i, DecidableEq (E i)]
  {D : ∀ i, Elliptic.Data (q i) (d i) (E i) (K i)}
  {sample : ∀ i, K i → E i}

theorem PF.twistPoint [∀ i, FaithfulPack (E i)]
    (hsample : PF X sample) (hzero : P X (fun i => (0 : E i)))
    (hπ : PF X (fun i p => (D i).π p)) (hneg : PF X (fun i (p : E i) => -p)) :
    PF X (fun i => Sample.point (D i) (sample i)) := by
  intro J Y σ hs z hz
  have hp := hsample hs hz
  have he := (hπ hs hp).eq (hneg hs hp)
  apply (he.ite hp (hzero.pull hs)).of_encode
  intro j
  unfold Sample.point
  dsimp only
  split <;> rfl

variable {T J : I → Type}
  [∀ i, Pack (T i)] [∀ i, FaithfulPack (T i)] [∀ i, DecidableEq (T i)]
  [∀ i, Pack (J i)]
  {φ : ∀ i, (D i).twist → T i} {index : ∀ i, J i → T i} {js : ∀ i, List (J i)}

theorem PF.sampleRead (hpoint : PF X (fun i => Sample.point (D i) (sample i)))
    (hφ : PF X φ) (hindex : PF X index) (hjs : P X js) (hL : P X L)
    {w : ∀ i, J i → ZMod (L i)} (hw : PF X w) :
    PF X (fun i => Sample.read (D i) (φ i) (index i) (js i) (sample i) (w i)) := by
  intro H Y σ hs z hz
  have ht := hφ hs (hpoint hs hz)
  unfold Sample.read
  refine P.getD (P.optionMap ((hjs.pull hs).find? ?_) (hw.pull hs)) (hL.zzero.pull hs)
  intro R Z τ hr j _ hj
  exact (hindex (hs.trans hr) hj).eq (ht.pull hr)

variable [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (J i)] [∀ i, FaithfulPack (E i)]
  [∀ i, AddCommGroup (T i)]
  {Γ V F : I → Type} [∀ i, AddCommGroup (Γ i)] [∀ i, DecidableEq (V i)]
  {C : ∀ i, BinaryCircle.Data (T i) (Γ i) (V i) (F i) (ZMod (L i))}
  {ts : ∀ i, List (T i)} {gs : ∀ i, List (Γ i)}
  {xs : ∀ i, List (V i)} {is : ∀ i, List (F i)}

/-- The exact sample function, including the trivial-modulus branch. -/
theorem PF.withBias (hK : PField X K) (hU : PField X U)
    (hA : P X A) (hc : P X c) (hmk : PF₂ X mk) (hι : PF X (fun i u => ι i u))
    (hlabels : P X (fun i => BinaryLog.Search.elements (labels i)))
    (hzero : P X (fun i => (0 : E i)))
    (hπ : PF X (fun i p => (D i).π p)) (hneg : PF X (fun i (p : E i) => -p))
    (hφ : PF X φ) (hindex : PF X index) (hjs : P X js) (hL : P X L)
    (hsolve : PF X (fun i => Projected.solve (C i) (index i) (ts i) (gs i)
      (xs i) (is i) (js i))) :
    PF X (fun i => Sample.withBias (D i) (C i) (φ i) (index i) (ts i) (gs i)
      (xs i) (is i) (js i) (A i) (c i) (mk i) (ι i) (labels i)) := by
  let lift := fun i => Samples.sample (A i) (c i) (mk i) (ι i) (labels i)
  have hlift : PF X lift := PF.sampleLift hK hU hA hc hmk hι hlabels
  have hp : PF X (fun i => Sample.point (D i) (lift i)) :=
    PF.twistPoint @hlift hzero hπ hneg
  intro H Y σ hs z hz
  have hr := PF.sampleRead @hp hφ hindex hjs hL @hsolve hs hz
  have he := (hL.pull hs).eq (P.const Y 1)
  apply (he.ite (hL.zzero.pull hs) hr).congr
  intro j
  dsimp only [Sample.withBias]
  split <;> rfl

end BinaryPT
