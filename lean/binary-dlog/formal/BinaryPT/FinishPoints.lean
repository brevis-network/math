import BinaryPT.TraceGram
import BinaryPT.ListMap
import BinaryPT.WithValue
import BinaryHermite.Family

/-!
# Computing the positions for the ratio decoder

The filter traverses the embedded base-field enumeration. On this list,
testing membership in the embedded group of units reduces to testing for
a nonzero coordinate. The other condition is a binary trace test.
-/

namespace BinaryPT.Finish

open BinaryHermite BinaryHecke BinaryLog

private theorem position_iff {K F : Type} [Field K] [Field F] [DecidableEq K]
    [DecidableEq F] {q : ℕ} (e : F →+* K) (idx : F ≃ Fin q) (A c z : K)
    (hz : z ∈ (Search.elements idx).map e) :
    z ∈ Family.positions q (Family.units e idx) A c ↔
      z ≠ 0 ∧ Orbit.tr q.log2 A + Orbit.tr q.log2 (z + c/z) = 1 := by
  rw [Family.positions, Mask.omega, Finset.mem_filter]
  refine and_congr_left' ⟨(Family.units_spec e idx).nz z, ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
  intro h
  exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr
    ⟨fun h₀ => h (by rw [h₀, map_zero]), List.mem_toFinset.mpr hu⟩, rfl⟩

variable {I : Type} {X : I → Tree} {q : I → ℕ}
  {K F : I → Type} [∀ i, Field (K i)] [∀ i, Field (F i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (F i)]
  [∀ i, Pack (K i)] [∀ i, Pack (F i)]
  {A c : ∀ i, K i}

/-- Compute the exact order of positions used by the public decoder,
including the first position used to form the denominator. -/
theorem points (e : ∀ i, F i →+* K i) (idx : ∀ i, F i ≃ Fin (q i))
    (hK : PField X K) (hq : P X q) (hA : P X A) (hc : P X c)
    (he : PF X (fun i u => e i u))
    (hidx : P X (fun i => Search.elements (idx i))) :
    P X (fun i => Family.points (e i) (idx i) (A i) (c i)) := by
  have htr := hK.binaryTrace hq.log2 hq.small_log2 hA
  have hall : P X (fun i => (Search.elements (idx i)).map (e i)) :=
    hidx.map (he.onList (fun i => Search.elements (idx i)))
  unfold Family.points
  apply (htr.pair hc).withValue
  intro Z hZ hcurve
  apply (hall.pull hZ).filter
  intro J Y σ hs z hm hz
  have h := hZ.trans hs
  have hF := hK.pull h
  have harg := hF.add hz (hF.div (hcurve.snd.pull hs) hz)
  have ht := hF.binaryTrace (hq.log2.pull h) (hq.small_log2.pull h) harg
  have htest := hF.eq (hF.add (hcurve.fst.pull hs) ht) hF.one
  apply ((hF.isZero hz).bnot.band htest).congr
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  exact (position_iff _ _ _ _ _ (hm j)).symm

end BinaryPT.Finish
