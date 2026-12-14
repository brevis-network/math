import BinaryPT.MatrixBounds
import BinaryPT.FitLookup
import BinaryPT.ListMapZip

/-!
# Programs for stored columns over a composite residue ring

A column has the same code as its list of labelled entries. Materializing
a row needs just the queries at the supplied labels. All later scans of that
row work on the stored lists.
-/

namespace BinaryPT.CachedMatrix

open BinaryLog.Linear
open BinaryCircle.Stream

variable {I : Type} {X : I → Tree} {m : I → ℕ} {C : I → Type} [∀ i, Pack (C i)]
  {cs : ∀ i, List (C i)} {row u v : ∀ i, Column (m i) (C i)}
  {vs : ∀ i, List (Column (m i) (C i))}

theorem entriesP (hv : P X v) : P X (fun i => (v i).entries) := hv

theorem saveP {r : ∀ i, Vec (m i) (C i)} (hcs : P X cs) (hr : PF X r) :
    P X (fun i => save (cs i) (r i)) := by
  change P X (fun i => (cs i).map fun c => (c, r i c))
  apply hcs.map
  intro J Y σ h c _ hc
  exact hc.pair (hr h hc)

section Lookup

variable [∀ i, FaithfulPack (C i)] [∀ i, DecidableEq (C i)]

theorem readP {j : ∀ i, C i} (hm : P X m) (hv : P X v) (hj : P X j) :
    P X (fun i => (v i).read (j i)) :=
  ((entriesP hv).lookup hj).getD hm.zzero

theorem standardP (hm : P X m) (hcs : P X cs) :
    P X (fun i => standard (m i) (cs i)) := by
  unfold standard
  apply hcs.map
  intro J Y σ h x _ hx
  apply saveP (hcs.pull h)
  intro L Z τ g y hy
  have hn := hm.pull (h.trans g)
  exact ((hy.eq (hx.pull g)).ite hn.zone hn.zzero).congr fun j => by
    simp [Pi.single_apply, eq_comm]

end Lookup

theorem strideP {z : ∀ i, ZMod (m i)} (hm : P X m) (hz : P X z) :
    P X (fun i => stride (z i)) :=
  hm.znatCast (hm.ndiv (hm.gcd hz.zval))

variable [∀ i, NeZero (m i)]

theorem dotP (hm : P X m) (hr : P X row) (hv : P X v) :
    P X (fun i => Cached.dot (row i) (v i)) := by
  unfold Cached.dot
  apply hm.zsum
  apply (entriesP hr).zipWith (entriesP hv)
  intro J Y σ h a b ha hb
  have hn := hm.pull h
  exact (ha.snd.eq hn.zzero).ite hn.zzero (hn.zmul ha.snd hb.snd)

theorem combineP {a b : ∀ i, ZMod (m i)} (hm : P X m)
    (ha : P X a) (hb : P X b) (hu : P X u) (hv : P X v) :
    P X (fun i => combine (a i) (b i) (u i) (v i)) := by
  change P X (fun i => (combine (a i) (b i) (u i) (v i)).entries)
  simp only [combine]
  apply (entriesP hu).zipWith (entriesP hv)
  intro J Y σ h x y hx hy
  have hn := hm.pull h
  exact hx.fst.pair (hn.zadd (hn.zmul (ha.pull h) hx.snd) (hn.zmul (hb.pull h) hy.snd))

/-- The zero gcd branch keeps the identity change of parameters. The
other branch uses the two signed extended gcd coefficients and the
two exact quotients, all cast back into the same residue ring. -/
theorem mixP {a b : I → ℕ} (hm : P X m)
    (ha : P X a) (hb : P X b) (hu : P X u) (hv : P X v) :
    P X (fun i =>
      let M := mix (a i) (b i)
      (combine M.a M.b (u i) (v i), combine M.c M.d (u i) (v i))) := by
  have hg := ha.gcd hb
  have hi := (combineP hm hm.zone hm.zzero hu hv).pair (combineP hm hm.zzero hm.zone hu hv)
  have h₁ := combineP hm (hm.zintCast (ha.gcdA hb)) (hm.zintCast (ha.gcdB hb)) hu hv
  have h₂ := combineP hm (hm.zintCast (hb.ndiv hg).intCast.ineg)
    (hm.zintCast (ha.ndiv hg).intCast) hu hv
  apply ((hg.eq (P.const X 0)).ite hi (h₁.pair h₂)).congr
  intro i
  by_cases h : (a i).gcd (b i) = 0 <;> simp [mix, h]

theorem pairP (hm : P X m) (hr : P X row) (hu : P X u) (hv : P X v) :
    P X (fun i => Cached.pair (row i) (u i) (v i)) :=
  mixP hm (dotP hm hr hu).zval (dotP hm hr hv).zval hu hv

theorem activeP (hm : P X m) (hr : P X row) (hvs : P X vs) :
    P X (fun i => Cached.active (row i) (vs i)) := by
  unfold Cached.active
  apply hvs.any
  intro J Y σ h v _ hv
  have hn := hm.pull h
  exact ((dotP hn (hr.pull h) hv).eq hn.zzero).bnot.congr fun _ => by simp

theorem projectorP {n : I → ℕ} (hm : P X m) (hn : P X n) :
    P X (fun i => projector (m i) (n i)) :=
  hm.zmul (hm.znatCast (hm.ndiv hn)) (hm.zintCast ((hm.ndiv hn).gcdA hn))

theorem patchP {n : I → ℕ} (hm : P X m) (hn : P X n) (hu : P X u) (hv : P X v) :
    P X (fun i => patch (n i) (u i) (v i)) := by
  have hp := projectorP hm hn
  exact (hn.eq (P.const X 1)).ite hu (combineP hm (hm.zsub hm.zone hp) hp hu hv)

theorem remainP {k : I → ℕ} {b : ∀ i, ZMod (m i)}
    (hm : P X m) (hk : P X k) (hb : P X b) :
    P X (fun i => remain (k i) (b i)) :=
  hk.gcd (hm.zpow hb hm.log2.succ).zval

end BinaryPT.CachedMatrix
