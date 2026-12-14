import BinaryPT.GeoPairs

/-!
# Computing representatives, centers and half-points

Only the supplied lists are searched.  The conclusions hold with the same
defaults as the finite plan even when a requested preimage does not exist.
-/

namespace BinaryPT

open BinaryCircle

variable {I : Type} {X : I → Tree} {T Γ : I → Type}
  [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (Γ i)]
  [∀ i, Pack (T i)] [∀ i, Pack (Γ i)]
  [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (Γ i)]
  [∀ i, FaithfulPack (T i)] [∀ i, FaithfulPack (Γ i)]
  {B : ∀ i, PointChoices (T i) (Γ i)}

omit [∀ i, DecidableEq (Γ i)] [∀ i, FaithfulPack (Γ i)] [∀ i, Pack (Γ i)] in
private theorem computeRepresentative (hscalar : P X (fun i => (B i).scalar))
    (hz : P X (fun i => (0 : T i))) (ha : PF₂ X (fun i (u v : T i) => u + v)) :
    PF X (fun i => (B i).representative) := by
  have ht : P X (fun i =>
      (B i).scalar.find? (fun c => !Representatives.principal (B i).scalar c)) := by
    apply hscalar.find?
    intro J Y σ hs c _ hc
    apply P.bnot
    unfold Representatives.principal
    apply (hscalar.pull hs).any
    intro L Z τ ht t _ hu
    have h2 := ha (hs.trans ht) hu hu
    exact (ha (hs.trans ht) (hc.pull ht)
      (h2.congr fun _ => (two_nsmul _).symm)).eq (hz.pull (hs.trans ht))
  intro J Y σ hs j hj
  exact hj.bite ((ht.getD hz).pull hs) (hz.pull hs)

omit [∀ i, DecidableEq (Γ i)] [∀ i, FaithfulPack (Γ i)] in
private theorem computeCenter (hquad : P X (fun i => (B i).quadratic))
    (hz : P X (fun i => (0 : Γ i)))
    (htr : PF X (fun i => ⇑(B i).geometry.tr))
    (hb : PF X (fun i => (B i).representative)) :
    PF X (fun i => (B i).center) := by
  intro J Y σ hs j hj
  unfold PointChoices.center PointChoices.preimage
  apply P.getD _ (hz.pull hs)
  apply (hquad.pull hs).find?
  intro L Z τ ht z _ hu
  exact (htr (hs.trans ht) hu).eq ((hb hs hj).pull ht)

omit [∀ i, FaithfulPack (T i)] in
private theorem computeHalf (hquad : P X (fun i => (B i).quadratic))
    (hz : P X (fun i => (0 : Γ i)))
    (ha : PF₂ X (fun i (u v : Γ i) => u + v))
    (hsub : PF₂ X (fun i (u v : Γ i) => u - v))
    (hmark : P X (fun i => (B i).marked))
    (hincl : PF X (fun i => ⇑(B i).geometry.ι))
    (hb : PF X (fun i => (B i).representative))
    (hc : PF X (fun i => (B i).center)) :
    PF X (fun i => (B i).half) := by
  have h2 : PF X (fun i (z : Γ i) => 2 • z) :=
    fun {_ _ _} hs {_} hu => (ha hs hu hu).congr fun _ => (two_nsmul _).symm
  intro J Y σ hs j hj
  have haxis := hsub hs (ha hs (hincl hs (hb hs hj)) (hmark.pull hs)) (h2 hs (hc hs hj))
  unfold PointChoices.half PointChoices.preimage
  apply P.getD _ (hz.pull hs)
  apply (hquad.pull hs).find?
  intro L Z τ ht z _ hu
  exact (h2 (hs.trans ht) hu).eq (haxis.pull ht)

/-- Convert a finite group presentation and four point tables into point
queries. Neither a finiteness witness nor the surjectivity of the trace
is used in the running-time proof. -/
theorem PChoices.of_lists (q : I → ℕ)
    (hz : P X (fun i => (0 : T i)))
    (ha : PF₂ X (fun i (u v : T i) => u + v))
    (hn : PF X (fun i (u : T i) => -u))
    (hz' : P X (fun i => (0 : Γ i)))
    (ha' : PF₂ X (fun i (u v : Γ i) => u + v))
    (hsub : PF₂ X (fun i (u v : Γ i) => u - v))
    (hmark : P X (fun i => (B i).marked))
    (himages : P X (fun i => (B i).images))
    (hscalar : P X (fun i => (B i).scalar))
    (hquad : P X (fun i => (B i).quadratic))
    (hincl : PF X (fun i => ⇑(B i).geometry.ι))
    (hsigma : PF X (fun i => ⇑(B i).geometry.σ))
    (htr : PF X (fun i => ⇑(B i).geometry.tr)) :
    PChoices X B q := by
  have hb : PF X (fun i => (B i).representative) :=
    computeRepresentative hscalar hz ha
  have hc : PF X (fun i => (B i).center) := computeCenter hquad hz' htr hb
  refine ⟨hz, ha, ?_, hn, hmark, himages, hscalar, hquad, hincl, hsigma, htr, hb, hc,
    computeHalf hquad hz' ha' hsub hmark hincl hb hc, ?_, ?_⟩
  · intro J Y σ hs a b hu hv
    exact (ha hs hu (hn hs hv)).congr fun _ => (sub_eq_add_neg _ _).symm
  · intro J Y σ hs a m hu hm
    have hpair := P.pairList (B := fun j => B (σ j)) (hscalar.pull hs)
      (hquad.pull hs) (htr.pull hs) (hincl.pull hs) (hsub.pull hs) hu
    exact hpair.listGetD hm.finVal ((hz'.pair hz').pull hs)
  · intro J Y σ hs j z hj hu
    exact hsub hs (ha' hs (hincl hs (hb hs hj)) (hmark.pull hs)) hu

end BinaryPT
