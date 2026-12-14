import BinaryCircle.RowDivisor

/-!
# The computed plan has the required section comparisons

The normalized form produced by the finite choices supplies the two
functions, the full section divisors and all four lift evaluations.
The remaining function data here are on the source curve and in the
ground-field cover norm. No plane or graph identities are assumed.
-/

noncomputable section

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryHermite Weight Weight.Divisors Weierstrass
open FreeAbelianGroup
open scoped WeierstrassCurve.Affine

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
    [CharP k 2] [CharP J 2] [CharP L 2]
    [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
    [IsScalarTower k K L] [IsScalarTower k J L]
    [Fintype k] [Fintype J] [DecidableEq k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    [IsAlgClosed L]
    {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}
    (S : Extension L D n) (P : Square n a q d)
    (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
    (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)
    (hd : 4 < d) (σ : L ≃+* L)
    (hw : ((curve A S.R.C₁)⁄L).map σ.toRingHom = (curve A S.R.C₁)⁄L)
    (hσ : ∀ z : L, σ z = z^q)

variable {Z F F₁ A₁ : Type} [AddCommGroup Z] [CommGroup A₁]
    {pt : Point L A C → Z} {div : F → Z} {div₁ : F₁ → FreeAbelianGroup (Point L A S.R.C₁)}
    {eval : F → Kˣ}

include base hσ in
omit [CharP k 2] [CharP J 2] [CharP L 2] [Algebra k J] [Algebra J L]
    [IsScalarTower k J L] [Fintype J] [DecidableEq J] [DecidableEq k] [IsAlgClosed L] in
theorem target_point (x y : L) (h : ((curve A S.R.C₁)⁄L).Nonsingular x y) :
    ∃ h' : ((curve A S.R.C₁)⁄L).Nonsingular (σ x) (σ y),
      S.R.Z.π' (.some x y h) = .some _ _ h' := by
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have he (z : L) : σ z = z ^ Fintype.card k := by rw [hk,hσ]
  rw [he,he,S.R.target_frob,π,WeierstrassCurve.Affine.Point.map_some]
  exact ⟨_,rfl⟩

include hσ hd in
theorem sections_of_ground [Fintype S.Lifts]
    (src : Source S.R.D.π S.R.D.Q pt div eval q (Nat.card (G S.R.D.π)))
    (cover : Cover src S.R.Z.π' (ν S.R.Z S.onto) of (Divisors.conjugate S.R.Z.π')
      div₁ S.Lifts.subtype A₁ Lˣ)
    (ground : ∀ g : Ground S.R.Z.π' (action σ hw), ∃ t, div₁ t = g.divisor ∧
      ∀ i, cover.eval₁ (cover.tr i (cover.inc t)) =
        At.value (ev (S.normFibre hc i) (ne_zero_of_away (S.normFibre_away hc hd i))) g.fn)
    (line : ∀ U : D.twist, U ≠ 0 → ∃ f,
      div f = pt (extendSource L D U) + pt (-extendSource L D U) - 2 • pt 0 ∧
      algebraMap K L (eval f).val = S.R.D.alpha + S.R.D.x (extendSource L D U)) :
    (S.geometricPlan P base enc ι hι hc).Sections P.residueUnit := by
  let _ : NeZero d := ⟨P.N_pos.ne'⟩
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  let G₀ := geometricOfGround σ hw (S.normFibre hc) (S.normFibre_away hc hd) cover ground
    (S.target_point base σ hσ)
  refine S.geometric_sections P base enc ι hι hc src cover G₀.quadratic
    (fun z => z.val) Units.val_injective ?_ line
  intro j t i l
  refine section_of_row (S.rowCover P base enc ι hι hc) S.R.ne j G₀ σ hw hσ
    (S.normFibre hc) (S.normFibre_away hc hd) rfl (fun _ _ => rfl) rfl hk hJ
    ⟨2*a,P.q_power⟩ S.R.target_frob (S.geometric_valid P base enc ι hι hc) ?_
    (S.normFibre_shift hc) (S.rowCover_label P base enc ι hι hc)
    (S.rowHalf P base enc ι hι hc) (S.rowHalf_twice P base enc ι hι hc)
    (S.rowCover_proj P base enc ι hι hc)
    (fun h => Nu.mark_distinct S.R.Z (Subtype.ext h)) t i l
    (S.geometric_form P base enc ι hι hc j t i l)
  intro z
  change S.R.Z.π' z.val = -(sigma S.R.Z.π' z).val
  rw [sigma_val,neg_neg]

include hσ hd in
theorem plan_sections [Fintype S.Lifts]
    (src : Source S.R.D.π S.R.D.Q pt div eval q (Nat.card (G S.R.D.π)))
    (cover : Cover src S.R.Z.π' (ν S.R.Z S.onto) of (Divisors.conjugate S.R.Z.π')
      (Ground.divisor (π₁ := S.R.Z.π') (act := action σ hw)) S.Lifts.subtype A₁ Lˣ)
    (he : ∀ g i, cover.eval₁ (cover.tr i (cover.inc g)) =
      At.value (ev (S.normFibre hc i) (ne_zero_of_away (S.normFibre_away hc hd i))) g.fn)
    (line : ∀ U : D.twist, U ≠ 0 → ∃ f,
      div f = pt (extendSource L D U) + pt (-extendSource L D U) - 2 • pt 0 ∧
      algebraMap K L (eval f).val = S.R.D.alpha + S.R.D.x (extendSource L D U)) :
    (S.geometricPlan P base enc ι hι hc).Sections P.residueUnit :=
  S.sections_of_ground P base enc ι hι hc hd σ hw hσ src cover (fun g => ⟨g,rfl,he g⟩) line

include hσ hd in
private theorem sections_card [Fintype S.Lifts] {m : ℕ} (hm : m = Nat.card (G S.R.D.π))
    (src : Source S.R.D.π S.R.D.Q pt div eval q m)
    (cover : Cover src S.R.Z.π' (ν S.R.Z S.onto) of (Divisors.conjugate S.R.Z.π')
      (Ground.divisor (π₁ := S.R.Z.π') (act := action σ hw)) S.Lifts.subtype A₁ Lˣ)
    (he : ∀ g i, cover.eval₁ (cover.tr i (cover.inc g)) =
      At.value (ev (S.normFibre hc i) (ne_zero_of_away (S.normFibre_away hc hd i))) g.fn)
    (line : ∀ U : D.twist, U ≠ 0 → ∃ f,
      div f = pt (extendSource L D U) + pt (-extendSource L D U) - 2 • pt 0 ∧
      algebraMap K L (eval f).val = S.R.D.alpha + S.R.D.x (extendSource L D U)) :
    (S.geometricPlan P base enc ι hι hc).Sections P.residueUnit := by
  subst m
  exact S.plan_sections P base enc ι hι hc hd σ hw hσ src cover he line

include hσ hd in
theorem finite_sections [Fintype S.Lifts] [Fintype (G S.R.D.π)]
    (src : Source S.R.D.π S.R.D.Q pt div eval q (Fintype.card (G S.R.D.π)))
    (cover : Cover src S.R.Z.π' (ν S.R.Z S.onto) of (Divisors.conjugate S.R.Z.π')
      (Ground.divisor (π₁ := S.R.Z.π') (act := action σ hw)) S.Lifts.subtype A₁ Lˣ)
    (he : ∀ g i, cover.eval₁ (cover.tr i (cover.inc g)) =
      At.value (ev (S.normFibre hc i) (ne_zero_of_away (S.normFibre_away hc hd i))) g.fn)
    (line : ∀ U : D.twist, U ≠ 0 → ∃ f,
      div f = pt (extendSource L D U) + pt (-extendSource L D U) - 2 • pt 0 ∧
      algebraMap K L (eval f).val = S.R.D.alpha + S.R.D.x (extendSource L D U)) :
    (S.geometricPlan P base enc ι hι hc).Sections P.residueUnit :=
  S.sections_card P base enc ι hι hc hd σ hw hσ Nat.card_eq_fintype_card.symm src cover he line

end BinaryCircle.Nu.Extension
