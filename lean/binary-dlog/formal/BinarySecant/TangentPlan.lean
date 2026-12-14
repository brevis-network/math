import BinarySecant.TangentBasic
import BinaryCircle.ChartLabels
import BinaryCircle.ChoiceTotal

/-!
# The geometric cofactor chart of the actual secant rows

The finite labels use translated horizontal maps. Relabeling by the
geometric point group preserves both involutions, the conjugate
coordinates and the four jet conditions. Thus the only additional
input to the tangent section is the support of a nonzero plane.
-/

noncomputable section

namespace BinaryCircle

open BinaryHecke BinaryHecke.Model BinaryHermite Plane

namespace Plane.Covers

variable {Γ G K : Type*} [Field K] [DecidableEq Γ] [DecidableEq G]

theorem relabel_four (D : Covers Γ K) (e : Γ ≃ G) {B : Raw K} (x y z w : Γ)
    (h : D.Vanishes B (four x y z w)) :
    (D.relabel e).Vanishes B (four (e x) (e y) (e z) (e w)) := by
  intro t n hn
  obtain ⟨t,rfl⟩ := e.surjective t
  rw [D.relabel_row]
  exact h _ _ (by simpa [four,Multiset.count_cons,Multiset.count_singleton,e.injective.eq_iff] using hn)

/-- A support condition formulated on the four jet rows. -/
def FullSupport (U : Covers Γ K) : Prop :=
  ∀ {x y z w : Γ} {B : Raw K}, B.Nonzero → U.Vanishes B (four x y z w) →
    ∀ t, hit B (U.row t 0) = 0 → t=x ∨ t=y ∨ t=z ∨ t=w

end Plane.Covers

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}
  [CharP k 2] [CharP J 2] [CharP L 2] [IsAlgClosed L]

namespace ChoicePlan.Tracks

variable {T : Type*} [AddCommGroup T] [DecidableEq T]
  {S : Nu.Extension L D n}
  {B : ChoicePlan D T (Point J A S.R.C₁) (Option J) (Fin (q+1))}
  (e : B.Tracks S) (P : Square n a q d)

omit [Algebra J L] [IsScalarTower k J L] in
theorem chart_mates (hg : ∀ z, z ∈ B.quadratic) (j : Bool) (t : S.Quadratic) :
    let D' := (e.geometric P).data
    ((e.incidenceCharts j).left.mate t = D'.ι (D'.b j) + D'.A - t) ∧
    ((e.incidenceCharts j).right.mate t = D'.ι (D'.b j) - D'.A - t) := by
  have h := e.toAlignment.half_spec hg j
  rw [PointChoices.axis,two_nsmul,two_nsmul] at h
  let w := B.center j
  let u := B.half j
  have hs : (w+u)+(w+u) = B.geometry.ι (B.representative j)+B.marked := by
    rw [add_add_add_comm]
    exact (add_eq_of_eq_sub' h)
  have hs' : (w+u-B.marked)+(w+u-B.marked) =
      B.geometry.ι (B.representative j)-B.marked := by
    rw [sub_add_sub_comm,hs]
    abel
  change e.β ((w+u)+(w+u)-e.β.symm t) =
      Nu.inclT _ (e.α (B.representative j)) + Nu.mark S.R.Z - t ∧
    e.β ((w+u-B.marked)+(w+u-B.marked)-e.β.symm t) =
      Nu.inclT _ (e.α (B.representative j)) - Nu.mark S.R.Z - t
  rw [hs,hs',map_sub,map_sub,map_add,map_sub,e.β.apply_symm_apply,e.incl,e.mark]
  exact ⟨rfl,rfl⟩

theorem second_label (hk : Fintype.card k = q) (hg : ∀ z, z ∈ B.quadratic)
    (he : ∀ z, (e.β z).val = Model.extend J L A S.R.C₁ z)
    (hl : B.label = B.toPointChoices.coverLabel S.R.ne)
    (j : Bool) (t : S.Quadratic) :
    let D' := (e.geometric P).data
    direction (((e.incidenceCharts j).right.jet t).value) = frob q (D'.label j (D'.σ t)) := by
  obtain ⟨_,ht⟩ := B.toPointChoices.charts_twist S.R.ne hk j (e.toAlignment.sigma_eq he)
    e.toAlignment.marked_distinct e.toAlignment.marked_anti
    (e.toAlignment.trace_center hg j) (e.toAlignment.half_spec hg j)
  let x := e.β.symm t
  have hu := (ht (B.geometry.σ x)).direction_eq
  have hq : q ≠ 0 := P.q_pos.ne'
  rw [B.geometry.invol] at hu
  simp only [Jet.flip,Jet.conj,direction_bar hq] at hu
  change direction (((B.toPointChoices.charts S.R.ne j e.toAlignment.marked_distinct).right.jet x).value)
    = frob q (B.label j (e.β.symm (Nu.sigma S.R.Z.π' t)))
  have hσ : e.β.symm (Nu.sigma S.R.Z.π' t) = B.geometry.σ x := by
    apply e.β.injective
    rw [e.β.apply_symm_apply,e.sigma,show e.β x = t from e.β.apply_symm_apply t]
  rw [hu,hσ,hl,PointChoices.charts,translated_left]
  rfl

omit [Algebra J L] [IsScalarTower k J L] in
theorem through_vanishes (hk : Fintype.card k = q) (ht : ∀ t, t ∈ B.scalar)
    (hg : ∀ z, z ∈ B.quadratic) (hp : B.pair = B.toPointChoices.divisor q)
    (j : Bool) (t : S.Twist) (i r : Fin (q+1)) :
    let D' := (e.geometric P).data
    let U := e.incidenceCharts j
    let p := D'.pair (D'.b j-t) i
    let p' := D'.pair (D'.b j+t) r
    U.Vanishes (U.through p.1 p.2 p'.1) (four p.1 p.2 p'.1 p'.2) := by
  let U := B.toPointChoices.charts S.R.ne j e.toAlignment.marked_distinct
  let p := B.pair (e.α.symm (e.α (B.representative j)-t)) i
  let p' := B.pair (e.α.symm (e.α (B.representative j)+t)) r
  have h : U.Vanishes (U.through p.1 p.2 p'.1) (four p.1 p.2 p'.1 p'.2) := by
    dsimp only [p,p']
    rw [hp,map_sub,map_add,e.α.symm_apply_apply]
    exact e.toAlignment.plane_vanishes S.R.ne hk ht hg j (e.α.symm t) i r
  change (U.relabel e.β.toEquiv).Vanishes
    ((U.relabel e.β.toEquiv).through (e.β.toEquiv p.1) (e.β.toEquiv p.2) (e.β.toEquiv p'.1))
    (four (e.β.toEquiv p.1) (e.β.toEquiv p.2) (e.β.toEquiv p'.1) (e.β.toEquiv p'.2))
  rw [U.relabel_through]
  exact U.relabel_four _ _ _ _ _ h


theorem tangent (hk : Fintype.card k = q) (ht : ∀ t, t ∈ B.scalar) (hg : ∀ z, z ∈ B.quadratic)
    (he : ∀ z, (e.β z).val = Model.extend J L A S.R.C₁ z)
    (hl : B.label = B.toPointChoices.coverLabel S.R.ne)
    (hp : B.pair = B.toPointChoices.divisor q)
    (hm : B.mult = B.toPointChoices.multiplicities S.R.ne q)
    (hsup : (e.incidenceCharts true).FullSupport) :
    BinarySecant.Tangent.Section (e.geometric P).data q (e.incidenceCharts true) where
  left t := (e.chart_mates P hg true t).1
  right t := (e.chart_mates P hg true t).2
  first := (e.incidence_labels P hl).left true
  second := e.second_label P hk hg he hl true
  computed := e.computed P hp hm true
  vanish := e.through_vanishes P hk ht hg hp true
  support := hsup

end ChoicePlan.Tracks

namespace Nu.Extension

variable [Fintype J] [DecidableEq k]
  (S : Extension L D n) (P : Square n a q d) (base : k ≃ Fin q)
  (enc : J ≃ Fin (q^2)) (ι : J →+* K)
  (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)

/-- All entries of the tangent section except geometric support are
obtained from the two finite field enumerations and the quotient. -/
theorem tangent_section
    (hsup : (S.geometricCharts P base enc ι hι hc true).FullSupport) :
    BinarySecant.Tangent.Section (S.geometricPlan P base enc ι hι hc).data q
      (S.geometricCharts P base enc ι hι hc true) := by
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  have h := FinitePlan.rows_spec base enc ι hc S.R.ne hk hJ D
  exact ChoicePlan.Tracks.tangent (J:=J) (D:=D) (S:=S)
    (T:=Nu.T (π J A S.R.C₁))
    (B:=FinitePlan.rows base enc ι D hc S.R.ne hk hJ)
    (S.frame P base enc ι hι hc) P hk
    (NuImages.scalar_cover base enc ι D hc S.R.ne hk hJ)
    (NuImages.quadratic_cover base enc ι D hc S.R.ne hk hJ)
    (S.β_val hk hJ) h.1 h.2.1 h.2.2 hsup

end Nu.Extension
end BinaryCircle
