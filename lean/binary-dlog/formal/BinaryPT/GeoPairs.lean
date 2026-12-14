import BinaryPT.GeoInput
import BinaryPT.ListMapDedup

/-!
# Ordered representatives of unordered pairs

The representative orientation matters for the plane queries.  Testing
equality of unordered pairs in the original double reversal and filter
retains that orientation, including for pairs on the diagonal.
-/

namespace BinaryPT.P

open BinaryCircle

variable {I : Type} {X : I → Tree} {T Γ : I → Type}
  [∀ i, Pack (Γ i)] [∀ i, DecidableEq (Γ i)] [∀ i, FaithfulPack (Γ i)] [∀ i, Pack (T i)]

private theorem unequalPairs {x y : ∀ i, Γ i × Γ i} (hx : P X x) (hy : P X y) :
    P X (fun i => decide (Geometry.unordered (x i) ≠ Geometry.unordered (y i))) := by
  have hs := hx.eq hy
  have hr := hx.eq (hy.snd.pair hy.fst)
  refine (hs.bor hr).bnot.congr ?_
  intro i
  rw [Bool.eq_iff_iff]
  simp [Geometry.unordered, Prod.swap]

variable [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (Γ i)]
  [∀ i, DecidableEq (T i)] [∀ i, FaithfulPack (T i)]
  {B : ∀ i, PointChoices (T i) (Γ i)} {t : ∀ i, T i}

theorem pairList (hscalar : P X (fun i => (B i).scalar))
    (hquad : P X (fun i => (B i).quadratic))
    (htr : PF X (fun i => ⇑(B i).geometry.tr))
    (hincl : PF X (fun i => ⇑(B i).geometry.ι))
    (hsub : PF₂ X (fun i (u v : Γ i) => u - v))
    (ht : P X t) :
    P X (fun i => (B i).geometry.pairList (B i).scalar (B i).quadratic (t i)) := by
  have htags : P X (fun i =>
      (B i).geometry.tagList (B i).scalar (B i).quadratic (t i)) := by
    unfold Geometry.tagList
    apply P.append
    · apply hscalar.map
      intro J Y σ _ x _ hx
      exact hx.inl
    · apply P.map
      · apply hquad.filter
        intro J Y σ hs z _ hz
        exact (htr hs hz).eq (ht.pull hs)
      · intro J Y σ _ z _ hz
        exact hz.inr
  have hpairs : P X (fun i =>
      ((B i).geometry.tagList (B i).scalar (B i).quadratic (t i)).map
        ((B i).geometry.ordered (t i))) := by
    apply htags.map
    intro J Y σ hs a _ ha
    have hz : P Y (fun j => Sum.elim (B (σ j)).geometry.ι id (a j)) := by
      apply ha.sumElim
      · intro L Z τ ht' x hx
        exact hincl (hs.trans ht') hx
      · intro L Z τ _ z hz
        exact hz
    exact hz.pair (hsub hs (hincl hs (ht.pull hs)) hz)
  unfold Geometry.pairList
  apply P.reverse
  apply hpairs.reverse.pwFilter
  intro J Y σ _ x y hx hy
  exact unequalPairs hx hy

end BinaryPT.P
