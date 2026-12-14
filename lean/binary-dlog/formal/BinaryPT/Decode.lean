import BinaryPT.DecodeProbe
import BinaryPT.DecodeRadix
import BinaryPT.DecodeRows
import BinaryPT.Fit
import BinaryTwo.FastDirect

/-!
# Polynomial-time recovery from a list of samples

The two interpolations use the same ordered matrix solver. The first
pair of order vectors determines the centering shift, and the second
pair recovers the shifted exponent. All field powers use binary
exponents, including the adjustment at each sample.
-/

namespace BinaryPT.Decode

open BinaryTwo

variable {I : Type} {X : I → Tree} {K : I → Type}
  [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, Pack (K i)]
  {d s : I → ℕ} {zs : ∀ i, List (K i)} {β : ∀ i, K i} {R : ∀ i, K i → K i}

theorem particular (hK : PField X K) (hd : P X d) (hd' : Small X d)
    (hs : P X s) (hs' : Small X s) (hzs : P X zs) (hR : PFOnList X zs R) :
    PF X (fun i => Fit.particular (d i) (s i) (zs i) (R i)) := by
  exact hK.solve (A := fun i => Fit.matrix (d i) (s i) (zs i) (R i))
    (b := fun i => Fit.rhs (K := K i) (zs i).length)
    (matrix d hK hs hzs hR) (rhs (fun i => (zs i).length) hK)
    (rows hzs.length hzs.length_small) (cols hd hd' hs hs') (fun _ => Fit.mem_cols)

theorem probe {b : ∀ i, Fin (d i) → K i} (hK : PField X K) (hd : P X d)
    (hd' : Small X d) (hs : P X s) (hs' : Small X s) (hzs : P X zs)
    (hb : PF X b) (hR : PFOnList X zs R) :
    PF X (fun i => (BinaryTwo.probe (b i) (s i) (zs i) (R i)).1) ∧
    PF X (fun i => (BinaryTwo.probe (b i) (s i) (zs i) (R i)).2) :=
  probe_of_particular hK hd hd' hs hs' hb (particular hK hd hd' hs hs' hzs hR)

/-- Only queries on the supplied positions are used. -/
theorem directOnList (hK : PField X K) (hd : P X d) (hd' : Small X d)
    (hs : P X s) (hs' : Small X s) (hzs : P X zs) (hβ : P X β)
    (hR : PFOnList X zs R) :
    P X (fun i => Fast.direct (d i) (s i) (zs i) (β i) (R i)) := by
  let b := fun i => BinaryHermite.Power.orbit (s i * s i) (d i) (β i)
  have hb : PF X b := orbit hK hd' hs hβ
  let first := fun i => BinaryTwo.probe (b i) (s i) (zs i) (R i)
  obtain ⟨hD, hA⟩ := probe (b := b) (R := R) hK hd hd' hs hs' hzs hb hR
  let t := fun i => BinaryTwo.movement (s i) (first i).1 (first i).2
  have ht : P X t := movement (ν := fun i => (first i).1) (μ := fun i => (first i).2)
    hd hd' hs hD hA
  let adjusted := fun i (z : K i) => R i z * (1 + β i * z) ^ t i
  have hg : PFOnList X zs adjusted := by
    intro J Y σ h z hz hp
    have k := hK.pull h
    have base := k.add k.one (k.mul (hβ.pull h) hp)
    exact k.mul (hR h hz hp) (k.pow base (ht.pull h))
  obtain ⟨hD', hA'⟩ := probe (b := b) (R := adjusted) hK hd hd' hs hs' hzs hb hg
  have ha := reassemble (v := fun i => BinaryTwo.probe (b i) (s i) (zs i) (adjusted i))
    hd hd' hs hD' hA'
  have hN := ((hs.nmul hs).npow hd hd').nsub (P.const X 1)
  refine (((ha.nadd hN).nsub ht).nmod hN).congr ?_
  intro i
  rw [Fast.direct_eq]
  rfl

/-- Uniform polynomial-time program for the exact cached decoder. -/
theorem direct (hK : PField X K) (hd : P X d) (hd' : Small X d)
    (hs : P X s) (hs' : Small X s) (hzs : P X zs) (hβ : P X β) (hR : PF X R) :
    P X (fun i => Fast.direct (d i) (s i) (zs i) (β i) (R i)) :=
  directOnList hK hd hd' hs hs' hzs hβ (hR.onList zs)

end BinaryPT.Decode
