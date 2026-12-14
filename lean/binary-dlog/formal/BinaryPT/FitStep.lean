import BinaryPT.FitColumn

/-!
# A cached elimination step

The dot product needs an enumeration without duplicates because it is a
finite type sum. The order of the candidate columns is preserved when
finding the first nonzero score.
-/

namespace BinaryPT.PField

open BinaryLog.Eliminate BinaryTwo Matrix

variable {I : Type} {X : I → Tree} {C K : I → Type}
    [∀ i, Pack (C i)] [∀ i, Pack (K i)]
    [∀ i, Field (K i)] [∀ i, DecidableEq (C i)]
    {cs : ∀ i, List (C i)} {vs : ∀ i, List (Column (C i) (K i))}
    {r : ∀ i, C i → K i} {ws : ∀ i, List (Column (C i) (K i) × K i)}

section Dot

variable [∀ i, Fintype (C i)]

theorem dot {x : ∀ i, C i → K i} (hK : PField X K) (hcs : P X cs)
    (hn : ∀ i, (cs i).Nodup) (hc : ∀ i c, c ∈ cs i) (hr : PF X r) (hx : PF X x) :
    P X (fun i => r i ⬝ᵥ x i) := by
  have h : P X (fun i => (cs i).map (fun c => r i c * x i c)) := by
    apply hcs.map
    intro J Y σ hs c _ h
    exact hK.mulFn hs (hr hs h) (hx hs h)
  refine (h.sum_bounded hK.zero hK.addFn hK.bounded).congr ?_
  intro i
  have hu : (cs i).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun c => List.mem_toFinset.mpr (hc i c)
  rw [← List.sum_toFinset _ (hn i), hu]
  rfl

theorem cachedScores [∀ i, FaithfulPack (C i)] (hK : PField X K) (hcs : P X cs)
    (hn : ∀ i, (cs i).Nodup) (hc : ∀ i c, c ∈ cs i) (hr : PF X r) (hvs : P X vs) :
    P X (fun i => Cached.scores (r i) (vs i)) := by
  unfold Cached.scores
  apply hvs.map
  intro J Y σ hs v _ hv
  exact hv.pair ((hK.pull hs).dot (hcs.pull hs) (fun j => hn (σ j)) (fun j => hc (σ j))
    (hr.pull hs) ((hK.pull hs).readColumn hv))

end Dot

variable [∀ i, FaithfulPack (C i)]

theorem cachedPick [∀ i, DecidableEq (K i)] (hK : PField X K) (hws : P X ws) :
    PF X (fun i => Cached.pick (ws i)) := by
  have hp : P X (fun i => (ws i).find? (fun w => decide (w.2 ≠ 0))) := by
    apply hws.find?
    intro J Y σ hs w _ hw
    exact ((hK.pull hs).isZero hw.snd).bnot.congr fun _ => by simp
  intro J Y σ hs c hc
  unfold Cached.pick
  apply (hp.pull hs).optionCases
  · intro L Z τ ht hnone
    exact (hK.zero.pull (hs.trans ht)).congr fun k => by dsimp only; rw [hnone k]; rfl
  · intro L Z τ ht w hsome hw
    have h := hK.pull (hs.trans ht)
    refine (h.mul (h.inv hw.snd) (h.readColumn hw.fst (.self Z) (hc.pull ht))).congr ?_
    intro k
    dsimp only
    rw [hsome k]
    rfl

theorem cachedUpdate {u : ∀ i, Column (C i) (K i)}
    {w : ∀ i, Column (C i) (K i) × K i}
    (hK : PField X K) (hcs : P X cs) (hu : P X u) (hw : P X w) :
    P X (fun i => Cached.update (cs i) (u i) (w i)) := by
  unfold Cached.update
  apply hcs.saveColumn
  intro J Y σ hs c hc
  exact (hK.pull hs).sub (hK.readColumn hw.fst hs hc)
    (hK.mulFn hs (hw.snd.pull hs) (hK.readColumn hu hs hc))

theorem cachedStep [∀ i, Fintype (C i)] [∀ i, DecidableEq (K i)]
    {ds : ∀ i, List (C i)} (hK : PField X K) (hcs : P X cs) (hds : P X ds)
    (hn : ∀ i, (ds i).Nodup) (hc : ∀ i c, c ∈ ds i) (hr : PF X r) (hvs : P X vs) :
    P X (fun i => Cached.step (cs i) (r i) (vs i)) := by
  have hw := hK.cachedScores hds hn hc hr hvs
  have hu := hcs.saveColumn (r := fun i => Cached.pick (Cached.scores (r i) (vs i)))
    (hK.cachedPick hw)
  unfold Cached.step
  apply hw.map
  intro J Y σ hs w _ hw
  exact (hK.pull hs).cachedUpdate (hcs.pull hs) (hu.pull hs) hw

end BinaryPT.PField
