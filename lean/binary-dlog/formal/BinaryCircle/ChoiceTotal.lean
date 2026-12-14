import BinaryCircle.ChoicePlane
import BinaryCircle.PlaneExists

/-!
# Certification of all finite circle rows

The selected degree-two divisors give the quartic section with the
correct point sum. This removes the auxiliary section-existence premise
from the compatibility calculation. In particular every circle produced
by the finite plan has total multiplicity exactly `q+1`.
-/

namespace BinaryCircle

open BinaryHecke BinaryHecke.Model Plane

namespace Plane

open Nu

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Fintype k] [DecidableEq K]
  [CharP k 2] [CharP K 2] {A C : k}
  {H ω R : Gamma (π K A C)}

/-- Compatibility on the embedded quadratic labels in an algebraic closure. -/
theorem translatedGamma_compatible [IsAlgClosed K]
    (xs : List (T (π K A C))) (ys : List (Gamma (π K A C)))
    (hx : ∀ t, t ∈ xs) (hy : ∀ z, z ∈ ys)
    (a : T (π K A C)) (i j : Fin (Fintype.card k+1))
    (hc : C ≠ 0) (hr : R ≠ -R) (hR : π K A C R.val = R.val)
    (hH : 2 • H.val = R.val-(ω.val+π K A C ω.val)) :
    let D := translated ((map_ne_zero_iff _ (algebraMap k K).injective).mpr hc)
      (coverMatrix H.val hc) H.val ω.val R.val (fun he => hr (Subtype.ext he))
    let b := tr (π K A C) ω
    let pair := (geometry (π K A C)).pair xs ys (model_pairList_length hc xs ys hx hy)
    let p := pair (b-a) i
    let r := pair (b+a) j
    (D.through p.1.val p.2.val r.1.val).Compatible (Fintype.card k) := by
  let len := model_pairList_length hc xs ys hx hy
  obtain ⟨L,_,hl,_⟩ := exists_cover hc R.val hR
  apply translatedGamma_pair_compatible xs ys len a i j hc hr hR hH
  exact exists_through_zero ((map_ne_zero_iff _ (algebraMap k K).injective).mpr hc)
    (coverMatrix H.val hc) H.val ω.val R.val L (fun he => hr (Subtype.ext he)) hl _ _ _ _
    (translatedGamma_pair_sum xs ys len a i j hH)

end Plane

namespace PointChoices.Alignment

variable {k K J L : Type} {T : Type*} [AddCommGroup T] [DecidableEq T]
    [Field k] [Field K] [Field J] [Field L]
    [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Fintype k] [DecidableEq K] [DecidableEq J] [DecidableEq L]
    {A C C₁ : k} {q d n : ℕ} {D₀ : Elliptic.Data q d (Point K A C) K}
    {S : Nu.Extension L D₀ n}

section Finite

variable {B : PointChoices T (Point J A C₁)} (e : B.Alignment S)
    [CharP k 2] [CharP L 2] [CharP J 2] [IsAlgClosed L]
    (hc : C₁ ≠ 0) (hk : Fintype.card k = q)
    (hT : ∀ t, t ∈ B.scalar) (hΓ : ∀ z, z ∈ B.quadratic)
    (j : Bool) (a : T) (i l : Fin (q+1))

include hk hT hΓ in
theorem plane_exists :
    let D := B.charts hc j e.marked_distinct
    let p := B.divisor q (B.representative j-a) i
    let r := B.divisor q (B.representative j+a) l
    ∃ F : Raw J, F.Nonzero ∧ D.Vanishes F (four p.1 p.2 r.1 r.2) := by
  intro D p r
  obtain ⟨U,hU⟩ := e.half_marked
  exact exists_through_zero ((map_ne_zero_iff _ (algebraMap k J).injective).mpr hc)
    (coverMatrix (B.half j) hc) (B.half j) (B.center j) B.marked U e.marked_distinct hU
    p.1 p.2 r.1 r.2 (B.divisor_four_sum (e.pairList_length_q hk hT hΓ) j a i l (e.half_spec hΓ j))

include hk hT hΓ in
theorem plane_vanishes :
    let D := B.charts hc j e.marked_distinct
    let p := B.divisor q (B.representative j-a) i
    let r := B.divisor q (B.representative j+a) l
    D.Vanishes (D.through p.1 p.2 r.1) (four p.1 p.2 r.1 r.2) := by
  intro D p r
  exact D.through_vanishes p.1 p.2 r.1 r.2 (e.plane_exists hc hk hT hΓ j a i l)

include hk hT hΓ in
theorem plane_compatible (hσ : ∀ z, B.geometry.σ z = -π J A C₁ z) :
    let D := B.charts hc j e.marked_distinct
    let p := B.divisor q (B.representative j-a) i
    let r := B.divisor q (B.representative j+a) l
    (D.through p.1 p.2 r.1).Compatible q :=
  B.plane_compatible hc hk hσ e.marked_distinct e.marked_anti (e.pairList_length_q hk hT hΓ)
    j a i l (e.trace_center hΓ j) (e.half_spec hΓ j) (e.plane_exists hc hk hT hΓ j a i l)

include e hk hT hΓ in
theorem multiplicities_total_of_sigma [Fintype J] (hJ : Fintype.card J = q^2)
    (hσ : ∀ z, B.geometry.σ z = -π J A C₁ z) :
    (∑ z, B.multiplicities hc q j a i l z) = q+1 :=
  B.multiplicities_total_of_compatible hc hk hJ e.marked_distinct j a i l
    (e.plane_compatible hc hk hT hΓ j a i l hσ)

end Finite

section Extended

variable [Algebra J L] [IsScalarTower k J L]
    {B : PointChoices T (Point J A S.R.C₁)} (e : B.Alignment S)

omit [DecidableEq T] in
theorem sigma_eq (he : ∀ z, (e.β z).val = Model.extend J L A S.R.C₁ z)
    (z : Point J A S.R.C₁) : B.geometry.σ z = -π J A S.R.C₁ z := by
  apply Model.extend_injective (L := L)
  calc
    _ = (e.β (B.geometry.σ z)).val := (he _).symm
    _ = -S.R.Z.π' (e.β z).val := by rw [e.sigma,Nu.sigma_val]
    _ = -π L A S.R.C₁ (e.β z).val := by rw [← S.R.target_frob]
    _ = _ := by rw [he,extend_comm,map_neg]

variable [CharP k 2] [CharP L 2] [CharP J 2] [IsAlgClosed L] [Fintype J]

/-- All geometric premises now come from the alignment, the field
sizes and the two exhaustive point lists. -/
theorem multiplicities_total (hk : Fintype.card k = q) (hJ : Fintype.card J = q^2)
    (he : ∀ z, (e.β z).val = Model.extend J L A S.R.C₁ z)
    (hT : ∀ t, t ∈ B.scalar) (hΓ : ∀ z, z ∈ B.quadratic)
    (j : Bool) (a : T) (i l : Fin (q+1)) :
    (∑ z, B.multiplicities S.R.ne q j a i l z) = q+1 :=
  e.multiplicities_total_of_sigma S.R.ne hk hT hΓ j a i l hJ (e.sigma_eq he)

end Extended

end PointChoices.Alignment

end BinaryCircle

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryCircle.NuImages

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra J L] [Algebra K L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [Fintype J] [DecidableEq k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  [CharP k 2] [CharP L 2] [CharP J 2] [IsAlgClosed L] {A C : k} {q d n : ℕ}
  {D₀ : Elliptic.Data q d (Point K A C) K}
  (S : Extension L D₀ n) (hk : Fintype.card k=q) (hJ : Fintype.card J=q^2)
  (enc : J ≃ Fin (q^2)) (ι : J →+* K) (hι : ∀ z, algebraMap K L (ι z)=algebraMap J L z)
  (he : d=2*n) (base : k ≃ Fin q) (hc : C ≠ 0)

include hι he in
/-- For the concrete enumeration, no coverage or alignment hypotheses
remain. The cardinalities count all multiplicities, including roots at infinity. -/
theorem choice_rows (j : Bool) (a : T (π J A S.R.C₁)) (i l : Fin (q+1)) :
    let B := choices base enc ι D₀ hc S.R.ne hk hJ
    (B.geometry.pairList B.scalar B.quadratic a).length = q+1 ∧
    (∑ z, B.multiplicities S.R.ne q j a i l z) = q+1 := by
  let e := S.alignment hk hJ enc ι hι he base hc S.R.ne
  have ht := scalar_cover base enc ι D₀ hc S.R.ne hk hJ
  have hg := quadratic_cover base enc ι D₀ hc S.R.ne hk hJ
  exact ⟨e.pairList_length_q hk ht hg a,
    e.multiplicities_total hk hJ (S.β_val hk hJ) ht hg j a i l⟩

end BinaryCircle.Nu.Extension
