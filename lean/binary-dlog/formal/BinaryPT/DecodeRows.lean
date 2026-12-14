import BinaryPT.Field
import BinaryPT.ListMap
import BinaryPT.Range
import BinaryTwo.FitSystem

/-!
# Interpolation matrix used by the decoder

A row index is an optional position in the sample list. The extra row
normalizes one coefficient. Every other row needs a single sample query
and field arithmetic. The column enumeration preserves the elimination
order of the two-polynomial algorithm.
-/

namespace BinaryPT.Decode

open BinaryTwo

variable {I : Type} {X : I → Tree} {d s n : I → ℕ}

theorem rows (hn : P X n) (hn' : Small X n) :
    P X (fun i => Fit.rows (n i)) := by
  unfold Fit.rows
  refine (P.none X (fun i => Fin (n i))).cons ((hn.finRange hn').map ?_)
  intro J Y σ _ a _ ha
  exact ha.some

theorem cols (hd : P X d) (hd' : Small X d) (hs : P X s) (hs' : Small X s) :
    P X (fun i => Fit.cols (d i) (s i)) := by
  have hr := (hd.nmul hs).succ.finRange (hd'.mul hs').succ
  unfold Fit.cols
  refine (hr.map ?_).append (hr.map ?_)
  · intro J Y σ _ a _ ha
    exact ha.inl
  · intro J Y σ _ a _ ha
    exact ha.inr

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {z w a : ∀ i, K i} {zs : ∀ i, List (K i)} {R : ∀ i, K i → K i}

theorem line (hK : PField X K) (hz : P X z) (hw : P X w) (ha : P X a)
    {u : ∀ i, Fit.Col (d i) (s i)} (hu : P X u) :
    P X (fun i => Fit.line (d i) (s i) (z i) (w i) (a i) (u i)) := by
  apply hu.sumCases
  · intro J Y σ h j hj hp
    exact ((hK.pull h).pow (hz.pull h) hp.finVal).congr fun t => by rw [hj t]; rfl
  · intro J Y σ h j hj hp
    have k := hK.pull h
    exact (k.neg (k.mul (ha.pull h) (k.pow (hw.pull h) hp.finVal))).congr
      fun t => by rw [hj t]; rfl

theorem matrix (d : I → ℕ) (hK : PField X K) (hs : P X s) (hzs : P X zs)
    (hR : PFOnList X zs R) :
    PF₂ X (fun i r u => Fit.matrix (d i) (s i) (zs i) (R i) r u) := by
  intro J Y σ h r u hr hu
  apply hr.optionCases
  · intro T Z τ g hr₀
    have k := hK.pull (h.trans g)
    exact (line k k.zero k.zero k.zero (hu.pull g)).congr fun t => by rw [hr₀ t]; rfl
  · intro T Z τ g j hrj hj
    have hg := h.trans g
    have k := hK.pull hg
    have hz := (hzs.pull hg).listGet hj
    have hv := hR hg (fun t => (zs (σ (τ t))).get_mem (j t)) hz
    exact (line k (k.pow hz (hs.pull hg)) hz hv (hu.pull g)).congr
      fun t => by rw [hrj t]; rfl

theorem rhs (n : I → ℕ) (hK : PField X K) :
    PF X (fun i => Fit.rhs (K := K i) (n i)) := by
  intro J Y σ h r hr
  apply hr.optionCases
  · intro T Z τ g hr₀
    exact (hK.one.pull (h.trans g)).congr fun t => by rw [hr₀ t]; rfl
  · intro T Z τ g j hrj _
    exact (hK.zero.pull (h.trans g)).congr fun t => by rw [hrj t]; rfl

end BinaryPT.Decode
