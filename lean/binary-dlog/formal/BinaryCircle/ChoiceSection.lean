import BinaryCircle.ChoiceCharts
import BinaryCircle.ChoiceTotal

/-!
# A normalized plane form for each computed row

The normalized form over the quadratic field gives the computed
multiplicities. Over the geometric field its section contains the two
selected degree-two divisors with their full multiplicities. The
translation by the chosen center puts both points and jets in the
coordinates of the geometric double cover.
-/

namespace BinaryCircle

open BinaryHecke BinaryHecke.Model BinaryHermite

namespace Plane

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [Fintype k]
    [DecidableEq L] [CharP L 2] {A C : k}

def originCharts (hc : C ≠ 0) (H R : Point L A C) (hr : R ≠ -R) :
    Covers (Point L A C) L :=
  translated ((map_ne_zero_iff _ (algebraMap k L).injective).mpr hc)
    (coverMatrix H hc) H 0 R hr

theorem originCharts_left (hc : C ≠ 0) (H R : Point L A C) (hr : R ≠ -R) (U : Point L A C) :
    direction (((originCharts hc H R hr).left.jet U).value) =
      cover (coverMatrix H hc) H U := by
  rw [originCharts, translated_left, sub_zero]

theorem originCharts_right (hc : C ≠ 0) (H R : Point L A C) (hr : R ≠ -R) (U : Point L A C) :
    direction (((originCharts hc H R hr).right.jet U).value) =
      cover (coverMatrix H hc) H (U+R) := by
  rw [originCharts, translated_right, sub_zero]

theorem originCharts_congr (hc : C ≠ 0) {H R H' R' : Point L A C}
    (hr : R ≠ -R) (hr' : R' ≠ -R') (hh : H = H') (he : R = R') :
    originCharts hc H R hr = originCharts hc H' R' hr' := by
  subst H' R'
  rfl

theorem recenter (hc : C ≠ 0) (H ω R : Point L A C) (hr : R ≠ -R) :
    let D := translated ((map_ne_zero_iff _ (algebraMap k L).injective).mpr hc)
      (coverMatrix H hc) H ω R hr
    D.BaseChange (originCharts hc H R hr) (RingHom.id L) (fun U => U-ω) := by
  intro D
  have hm (u : Jet L) : u.map (RingHom.id L) = u := by
    cases u
    rfl
  refine ⟨fun _ _ h => sub_left_inj.mp h, fun U => ?_, fun U => ?_⟩
  · rw [hm]
    simp only [D, originCharts, translated, centered, zero_add, sub_add_eq_sub_sub]
  · rw [hm]
    simp only [D, originCharts, translated, centered, zero_add,
      show U-ω-(H-R) = U-(ω+H-R) by abel]

end Plane

open Plane

variable {k K J L : Type} {T : Type*} [AddCommGroup T] [DecidableEq T]
    [Field k] [Field K] [Field J] [Field L]
    [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
    [IsScalarTower k K L] [IsScalarTower k J L] [Fintype k] [Fintype J]
    [DecidableEq K] [DecidableEq J] [DecidableEq L]
    [CharP k 2] [CharP J 2] [CharP L 2] [IsAlgClosed L]
    {A C : k} {q d n : ℕ} {D₀ : Elliptic.Data q d (Point K A C) K}
    {S : Nu.Extension L D₀ n}

namespace PointChoices.Alignment

variable {B : PointChoices T (Point J A S.R.C₁)} (e : B.Alignment S)

theorem section_form (hk : Fintype.card k = q) (hJ : Fintype.card J = q^2)
    (he : ∀ z, (e.β z).val = Model.extend J L A S.R.C₁ z)
    (hT : ∀ t, t ∈ B.scalar) (hΓ : ∀ z, z ∈ B.quadratic)
    (j : Bool) (a : T) (i l : Fin (q+1)) :
    let p := B.divisor q (B.representative j-a) i
    let r := B.divisor q (B.representative j+a) l
    let f := fun z => (e.β z).val - (e.β (B.center j)).val
    let E := originCharts S.R.ne (e.β (B.half j)).val (Nu.mark S.R.Z).val
      (fun h => Nu.mark_distinct S.R.Z (Subtype.ext h))
    ∃ F : Form q J, (∀ x, B.multiplicities S.R.ne q j a i l x = F.mult x) ∧
      E.Vanishes (F.raw.map (algebraMap J L)) (four (f p.1) (f p.2) (f r.1) (f r.2)) := by
  intro p r f E
  obtain ⟨m,_,hm⟩ := FiniteField.card k 2
  have hp : ∃ m, q = 2^m := ⟨m,hk.symm.trans hm⟩
  let D := B.charts S.R.ne j e.marked_distinct
  let U := D.through p.1 p.2 r.1
  have hn : U.Nonzero := D.through_ne p.1 p.2 r.1
  have hc : U.Compatible q := e.plane_compatible S.R.ne hk hT hΓ j a i l (e.sigma_eq he)
  let F := U.normalize hp hJ hn hc
  refine ⟨F, fun x => ?_, ?_⟩
  · rw [B.multiplicities_eq S.R.ne q j a i l e.marked_distinct]
    exact (U.normalize_mult hp hJ hn hc x).symm
  have hv : D.Vanishes F.raw (four p.1 p.2 r.1 r.2) := by
    obtain ⟨c,_,hs⟩ := U.normalize_scale hp hJ hn hc
    change D.Vanishes (U.normalize hp hJ hn hc).raw _
    rw [hs]
    exact (e.plane_vanishes S.R.ne hk hT hΓ j a i l).scale c
  let g := Model.extend J L A S.R.C₁
  have hv' := ((B.charts_baseChange (L := L) S.R.ne j e.marked_distinct).map_vanishes
    F.raw (four p.1 p.2 r.1 r.2)).mpr hv
  have hb := recenter S.R.ne (g (B.half j)) (g (B.center j)) (g B.marked)
    (distinct_extend e.marked_distinct)
  have hv'' := (hb.map_vanishes (F.raw.map (algebraMap J L))
    ((four p.1 p.2 r.1 r.2).map g)).mpr hv'
  have hg : g B.marked = (Nu.mark S.R.Z).val :=
    (he B.marked).symm.trans (congrArg Subtype.val e.mark)
  have hE : E = originCharts S.R.ne (g (B.half j)) (g B.marked)
      (distinct_extend e.marked_distinct) :=
    originCharts_congr S.R.ne _ _ (he _) hg.symm
  rw [hE]
  simp only [f, he]
  simp only [four, Multiset.map_cons, Multiset.map_singleton] at hv''
  exact hv''

end PointChoices.Alignment

namespace ChoicePlan.Tracks

variable {B : ChoicePlan D₀ T (Point J A S.R.C₁) (Option J) (Fin (q+1))}
    (e : B.Tracks S) {a : ℕ} (P : Square n a q d)

theorem section_form (hk : Fintype.card k = q) (hJ : Fintype.card J = q^2)
    (he : ∀ z, (e.β z).val = Model.extend J L A S.R.C₁ z)
    (hT : ∀ t, t ∈ B.scalar) (hΓ : ∀ z, z ∈ B.quadratic)
    (hp : B.pair = B.toPointChoices.divisor q)
    (hm : B.mult = B.toPointChoices.multiplicities S.R.ne q)
    (j : Bool) (t : S.Twist) (i l : Fin (q+1)) :
    let D := (e.geometric P).data
    let p := D.pair (D.b j-t) i
    let r := D.pair (D.b j+t) l
    let f := fun z : S.Quadratic => z.val - (e.center j).val
    let E := originCharts S.R.ne (e.half j) D.A.val
      (fun h => Nu.mark_distinct S.R.Z (Subtype.ext h))
    ∃ F : Form q J, (∀ x, D.mult j t i l x = F.mult x) ∧
      E.Vanishes (F.raw.map (algebraMap J L)) (four (f p.1) (f p.2) (f r.1) (f r.2)) := by
  intro D p r f E
  obtain ⟨F,hx,hv⟩ := e.toAlignment.section_form hk hJ he hT hΓ j (e.α.symm t) i l
  refine ⟨F, fun x => ?_, ?_⟩
  · change B.mult j (e.α.symm t) i l x = _
    rw [hm]
    exact hx x
  have hleft : p =
      let u := B.toPointChoices.divisor q (B.representative j-e.α.symm t) i
      (e.β u.1, e.β u.2) := by
    change (e.β (B.pair (e.α.symm (e.α (B.representative j)-t)) i).1,
      e.β (B.pair (e.α.symm (e.α (B.representative j)-t)) i).2) = _
    rw [hp, map_sub, e.α.symm_apply_apply]
  have hright : r =
      let u := B.toPointChoices.divisor q (B.representative j+e.α.symm t) l
      (e.β u.1, e.β u.2) := by
    change (e.β (B.pair (e.α.symm (e.α (B.representative j)+t)) l).1,
      e.β (B.pair (e.α.symm (e.α (B.representative j)+t)) l).2) = _
    rw [hp, map_add, e.α.symm_apply_apply]
  rw [hleft, hright]
  exact hv

end ChoicePlan.Tracks
end BinaryCircle
