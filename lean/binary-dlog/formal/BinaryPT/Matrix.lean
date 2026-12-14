import BinaryPT.MatrixSweep
import BinaryPT.ListMapDedup

/-!
# Polynomial-time projection from cached modular elimination

The right fold runs over the product of the computed columns and the
requested coordinates. The remaining modulus always divides the initial
one. Its numeric value is never used as an iteration count.
-/

namespace BinaryPT

open BinaryLog.Linear
open BinaryCircle.Stream

namespace CachedMatrix

section Selection

variable {m : ℕ} {F O : Type} [DecidableEq F] [DecidableEq O]

def selectNext (p : Column m (F ⊕ O) × O) (t : ℕ × Column m (F ⊕ O)) :
    ℕ × Column m (F ⊕ O) :=
  let k := remain t.1 (p.1.read (.inr p.2))
  (k, patch (t.1 / k) t.2 p.1)

theorem foldr_selectNext (cs : List (F ⊕ O)) (xs : List (Column m (F ⊕ O) × O)) :
    xs.foldr selectNext (m, save cs 0) = pick cs xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨v, j⟩
    rw [List.foldr_cons, ih, pick]
    rfl

end Selection

end CachedMatrix

variable {I : Type} {X : I → Tree} {m : I → ℕ} [∀ i, NeZero (m i)]
  {F O J : I → Type} [∀ i, Pack (F i)] [∀ i, Pack (O i)] [∀ i, Pack (J i)]
  [∀ i, FaithfulPack (F i)] [∀ i, FaithfulPack (O i)]
  [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (O i)]
  {R : ∀ i, J i → (F i ⊕ O i) → ZMod (m i)}
  {rows : ∀ i, List (J i)} {fs : ∀ i, List (F i)} {ops : ∀ i, List (O i)}

namespace CachedMatrix

theorem keysP (hfs : P X fs) (hops : P X ops) :
    P X (fun i => keys (fs i) (ops i)) := by
  unfold keys BinaryHecke.OddSolve.columns
  apply P.dedup
  apply P.append
  · apply hfs.map
    intro J Y σ _ x _ hx
    exact hx.inl
  · apply hops.map
    intro J Y σ _ x _ hx
    exact hx.inr

theorem pickP {cs : ∀ i, List (F i ⊕ O i)}
    {xs : ∀ i, List (Column (m i) (F i ⊕ O i) × O i)}
    (hm : P X m) (hcs : P X cs) (hxs : P X xs) :
    P X (fun i => pick (cs i) (xs i)) := by
  have hz : P X (fun i => save (cs i) (0 : Vec (m i) (F i ⊕ O i))) := by
    apply saveP hcs
    intro L Y σ h _ _
    exact hm.zzero.pull h
  refine (hxs.foldr (f := fun _ => selectNext) (hm.pair hz) ?_ ?_).congr
    (fun _ => foldr_selectNext _ _)
  · intro L Y σ h p t hp ht
    have hn := hm.pull h
    have hk := remainP hn ht.fst (readP hn hp.fst hp.snd.inr)
    exact hk.pair (patchP hn (ht.fst.ndiv hk) ht.snd hp.fst)
  · obtain ⟨k, hk⟩ := (hm.width.add (small_capacity hm hcs.width)).succ
    refine ⟨k, fun i j _ => ?_⟩
    rw [foldr_selectNext]
    exact (width_pick _ _).trans (hk i)

/-- The full materialized column can be reused for all subsequent lookups. -/
theorem projectionP (hm : P X m) (hr : PF₂ X R)
    (hrows : P X rows) (hfs : P X fs) (hops : P X ops) :
    P X (fun i =>
      let cs := keys (fs i) (ops i)
      let vs := Cached.process (R i) cs (standard (m i) cs) (rows i)
      pick cs (vs.product (ops i))) := by
  have hc := keysP hfs hops
  exact pickP hm hc ((processP hm hr hrows hc).product hops)

end CachedMatrix

/-- Uniform access to the actual cached solver, including repeated or
empty label lists and arbitrary positive composite moduli. -/
theorem cachedSolve (hm : P X m) (hr : PF₂ X R)
    (hrows : P X rows) (hfs : P X fs) (hops : P X ops) :
    PF X (fun i => Cached.solve (R i) (rows i) (fs i) (ops i)) := by
  have ht := CachedMatrix.projectionP hm hr hrows hfs hops
  intro L Y σ h j hj
  exact CachedMatrix.readP (hm.pull h) (ht.snd.pull h) hj.inr

end BinaryPT
