import BinaryCircle.ChoiceSection
import BinaryCircle.GeometricPlan

/-!
# The double cover and plane forms of the computed geometric plan

For each row we obtain the normalized form over the quadratic field
and its full four-point vanishing condition in the coordinates of the
lifted double cover. The same double cover is used for all rows.
-/

noncomputable section

namespace BinaryCircle

open BinaryHecke BinaryHecke.Model BinaryHermite Weight Plane

/-- The normalized quadratic form of a row with its vanishing conditions
at all four points. -/
def RowForm {k J L T Γ I R : Type} [Field k] [Field J] [Field L]
    [Algebra k L] [Algebra J L] [Fintype k] [DecidableEq J] [DecidableEq L]
    [CharP L 2] [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
    {A C : k} {q : ℕ} {π' : Point L A C →+ Point L A C}
    {emb : Γ →+ Point L A C} {D : Data T Γ (Option J) I R}
    (B : DoubleCover D emb π' L q) (hc : C ≠ 0) (H R' : Point L A C) (hr : R' ≠ -R')
    (j : Bool) (t : T) (i l : I) : Prop :=
  let p := D.pair (D.b j-t) i
  let r := D.pair (D.b j+t) l
  let f := fun z => emb z - emb (B.center j)
  let E := originCharts hc H R' hr
  ∃ F : Form q J, (∀ x, D.mult j t i l x = F.mult x) ∧
    E.Vanishes (F.raw.map (algebraMap J L)) (four (f p.1) (f p.2) (f r.1) (f r.2))

namespace ChoicePlan.Tracks

variable {k K J L T : Type} [AddCommGroup T] [DecidableEq T]
    [Field k] [Field K] [Field J] [Field L]
    [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
    [IsScalarTower k K L] [IsScalarTower k J L] [Fintype k] [Fintype J]
    [DecidableEq K] [DecidableEq J] [DecidableEq L]
    [CharP k 2] [CharP J 2] [CharP L 2] [IsAlgClosed L]
    {A C : k} {q d n a : ℕ} {D₀ : Elliptic.Data q d (Point K A C) K}
    {S : Nu.Extension L D₀ n}
    {B : ChoicePlan D₀ T (Point J A S.R.C₁) (Option J) (Fin (q+1))}
    (e : B.Tracks S) (P : Square n a q d)

theorem rowForm (hk : Fintype.card k = q) (hJ : Fintype.card J = q^2)
    (he : ∀ z, (e.β z).val = Model.extend J L A S.R.C₁ z)
    (hT : ∀ t, t ∈ B.scalar) (hΓ : ∀ z, z ∈ B.quadratic)
    (hl : B.label = B.toPointChoices.coverLabel S.R.ne)
    (hp : B.pair = B.toPointChoices.divisor q)
    (hm : B.mult = B.toPointChoices.multiplicities S.R.ne q)
    (j : Bool) (t : S.Twist) (i l : Fin (q+1)) :
    RowForm (e.finiteCover P hΓ hk he hl) S.R.ne (e.half j) (Nu.mark S.R.Z).val
      (fun h => Nu.mark_distinct S.R.Z (Subtype.ext h)) j t i l :=
  e.section_form P hk hJ he hT hΓ hp hm j t i l

end ChoicePlan.Tracks
end BinaryCircle

namespace BinaryCircle.FinitePlan
open BinaryHecke BinaryHecke.Model

variable {k K J : Type} [Field k] [Field K] [Field J] [CharP k 2] [CharP J 2]
    [Algebra k K] [Algebra k J] [Fintype k] [Fintype J] [DecidableEq J] [DecidableEq K]
    {A C C₁ : k} {q d : ℕ}
    (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
    (hc : C ≠ 0) (hc₁ : C₁ ≠ 0) (hk : Fintype.card k = q) (hJ : Fintype.card J = q^2)

theorem rows_spec (D : Elliptic.Data q d (Point K A C) K) :
    let B := rows base enc ι D hc hc₁ hk hJ
    B.label = B.toPointChoices.coverLabel hc₁ ∧
    B.pair = B.toPointChoices.divisor q ∧
    B.mult = B.toPointChoices.multiplicities hc₁ q := by
  simp only [rows, NuImages.withRows, and_self]

end BinaryCircle.FinitePlan

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryHermite Weight Plane

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
    [CharP k 2] [CharP J 2] [CharP L 2]
    [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
    [IsScalarTower k K L] [IsScalarTower k J L]
    [Fintype k] [Fintype J] [DecidableEq k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}
    (S : Extension L D n) (P : Square n a q d)
    (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
    (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)

def rowHalf : Bool → Point L A S.R.C₁ := (S.frame P base enc ι hι hc).half

variable [IsAlgClosed L]

def rowCover :
    DoubleCover (S.geometricPlan P base enc ι hι hc).data S.Quadratic.subtype S.R.Z.π' L q := by
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  exact (S.frame P base enc ι hι hc).finiteCover P
    (NuImages.quadratic_cover base enc ι D hc S.R.ne hk hJ) hk (fun _ => rfl) rfl

theorem rowCover_label (x : Option J) :
    (S.rowCover P base enc ι hι hc).label x = x.map (algebraMap J L) := rfl

theorem rowCover_proj (j : Bool) (U : Point L A S.R.C₁) :
    let H := S.rowHalf P base enc ι hι hc j
    (S.rowCover P base enc ι hι hc).proj j U = Plane.cover (coverMatrix H S.R.ne) H U := rfl

theorem rowHalf_twice (j : Bool) :
    let B := S.rowCover P base enc ι hι hc
    let D' := (S.geometricPlan P base enc ι hι hc).data
    2 • S.rowHalf P base enc ι hι hc j = branch D' S.Quadratic.subtype (B.center j) j := by
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  exact (S.frame P base enc ι hι hc).twice_half P
    (NuImages.quadratic_cover base enc ι D hc S.R.ne hk hJ) j

theorem rowHalf_fixed (j : Bool) :
    π L A S.R.C₁ (2 • S.rowHalf P base enc ι hι hc j) = 2 • S.rowHalf P base enc ι hι hc j := by
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  exact (S.frame P base enc ι hι hc).half_fixed
    (NuImages.quadratic_cover base enc ι D hc S.R.ne hk hJ) j

theorem geometric_form (j : Bool) (t : S.Twist) (i l : Fin (q+1)) :
    RowForm (S.rowCover P base enc ι hι hc) S.R.ne (S.rowHalf P base enc ι hι hc j)
      (Nu.mark S.R.Z).val (fun h => Nu.mark_distinct S.R.Z (Subtype.ext h)) j t i l := by
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  let e := S.frame P base enc ι hι hc
  have ht := NuImages.scalar_cover base enc ι D hc S.R.ne hk hJ
  have hg := NuImages.quadratic_cover base enc ι D hc S.R.ne hk hJ
  have hβ : ∀ z, (e.β z).val = Model.extend J L A S.R.C₁ z := fun _ => rfl
  have spec := FinitePlan.rows_spec base enc ι hc S.R.ne hk hJ D
  exact e.rowForm P hk hJ hβ ht hg spec.1 spec.2.1 spec.2.2 j t i l

variable {Z Z₁ M F F₁ F₂ A₁ : Type} [AddCommGroup Z] [AddCommGroup Z₁]
    [CommGroup M] [CommGroup A₁]
    {pt : Point L A C → Z} {pt₁ : Point L A S.R.C₁ → Z₁} {conjugate : Z₁ → Z₁}
    {div : F → Z} {div₁ : F₁ → Z₁} {ev : F → Kˣ}

/-- The section criterion with the actual computed row system and the
original input field as the evaluation field. -/
theorem geometric_sections [Fintype S.Lifts]
    (src : Source S.R.D.π S.R.D.Q pt div ev q (Nat.card (G S.R.D.π)))
    (cover : Cover src S.R.Z.π' (ν S.R.Z S.onto) pt₁ conjugate div₁ S.Lifts.subtype A₁ M)
    (V : QuadraticFunctions cover F₂)
    (inc : M → L) (hinj : Function.Injective inc)
    (raw : ∀ j t i l, SectionData V (S.rowCover P base enc ι hι hc)
      (S.normFibre hc) inc j t i l)
    (line : ∀ U : D.twist, U ≠ 0 → ∃ f,
      div f = pt (extendSource L D U) + pt (-extendSource L D U) - 2 • pt 0 ∧
      algebraMap K L (ev f).val = S.R.D.alpha + S.R.D.x (extendSource L D U)) :
    (S.geometricPlan P base enc ι hι hc).Sections P.residueUnit := by
  let _ : NeZero d := ⟨P.N_pos.ne'⟩
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  exact S.sections _ _ _ _ _ _ _ _ _ P.residueUnit_period hc hk src cover V
    (S.rowCover P base enc ι hι hc) inc hinj raw (RingEquiv.refl K) (algebraMap K L)
    (fun _ => rfl) line

end BinaryCircle.Nu.Extension
