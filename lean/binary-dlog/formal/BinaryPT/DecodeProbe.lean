import BinaryPT.DecodeSynthetic
import BinaryTwo.Recover

/-!
# Conjugate queries and the two order vectors

Each access to the conjugate table uses a radix power with a bounded
exponent, then a field power with a binary exponent. In each probe, the
particular solution splits into two coefficient lists in column order.
-/

namespace BinaryPT.Decode

open BinaryTwo

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {d s : I → ℕ} {β : ∀ i, K i}

theorem orbit (hK : PField X K) (hd' : Small X d) (hs : P X s) (hβ : P X β) :
    PF X (fun i => BinaryHermite.Power.orbit (s i * s i) (d i) (β i)) := by
  intro J Y σ h a ha
  have hv : Small Y (fun j => (a j).val) := (hd'.pull h).mono fun j => (a j).isLt.le
  exact (hK.pull h).pow (hβ.pull h) (((hs.nmul hs).pull h).npow ha.finVal hv)

variable [∀ i, DecidableEq (K i)] {zs : ∀ i, List (K i)} {R : ∀ i, K i → K i}
  {b : ∀ i, Fin (d i) → K i}

theorem probe_of_particular (hK : PField X K) (hd : P X d) (hd' : Small X d)
    (hs : P X s) (hs' : Small X s) (hb : PF X b)
    (hfit : PF X (fun i => Fit.particular (d i) (s i) (zs i) (R i))) :
    PF X (fun i => (BinaryTwo.probe (b i) (s i) (zs i) (R i)).1) ∧
    PF X (fun i => (BinaryTwo.probe (b i) (s i) (zs i) (R i)).2) := by
  simp only [BinaryTwo.probe, Cached.fit_eq, BinaryTwo.fit, Fit.decode]
  let left := fun i j => Fit.particular (d i) (s i) (zs i) (R i) (.inl j)
  let right := fun i j => Fit.particular (d i) (s i) (zs i) (R i) (.inr j)
  have hleft : PF X left := by
    intro J Y σ h a ha
    exact hfit h ha.inl
  have hright : PF X right := by
    intro J Y σ h a ha
    exact hfit h ha.inr
  have hn := hd.nmul hs
  have hn' := hd'.mul hs'
  constructor
  · intro J Y σ h a ha
    have k := hK.pull h
    exact read (v := fun j => left (σ j)) k (hn.pull h) (hn'.pull h) (hleft.pull h)
      (k.neg (k.inv (k.pow (hb h ha) (hs.pull h))))
  · intro J Y σ h a ha
    have k := hK.pull h
    exact read (v := fun j => right (σ j)) k (hn.pull h) (hn'.pull h) (hright.pull h)
      (k.neg (k.inv (hb h ha)))

end BinaryPT.Decode
