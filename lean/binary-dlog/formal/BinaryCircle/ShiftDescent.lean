import BinaryCircle.ShiftRegular
import BinaryCircle.CoverOnto

/-!
# The computed coordinate functions are defined over the base field

On the complement of the points over the fourth extension, the
translated coordinates are regular and the projective values are
finite. Their Frobenius identity at each such point proves that
coefficient Frobenius fixes the rational functions.
-/

noncomputable section

namespace BinaryCircle.Plane.Local

open BinaryHecke.Model BinaryCircle.Weight.Divisors.Weierstrass
open scoped WeierstrassCurve.Affine

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [Fintype k]
    [DecidableEq L] {A C : k}

theorem off_fourth_infinite [CharP k 2] [IsAlgClosed L] (A : k) (hc : C ≠ 0) :
    {U : Point L A C | π L A C (π L A C (π L A C (π L A C U))) ≠ U}.Infinite := by
  let q := Fintype.card k
  let p : Polynomial L := Polynomial.X^(q^4)-Polynomial.X
  have hn : p ≠ 0 := by
    intro he
    have h := congrArg Polynomial.natDegree (sub_eq_zero.mp he)
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h
    exact (one_lt_pow₀ (show 1 < q from Fintype.one_lt_card)
      (by decide : (4:ℕ) ≠ 0)).ne' h
  apply Set.Infinite.of_image (f := fun U : Point L A C => x U)
  refine ((Polynomial.finite_setOfPred_isRoot hn).infinite_compl).mono ?_
  intro z hz
  obtain ⟨w,hw⟩ := ordinate (algebraMap k L A) (algebraMap k L C) z
  obtain ⟨U,_,hx,_⟩ := realize hc z w hw
  refine ⟨U,?_,hx⟩
  intro he
  apply hz
  have he' := congrArg (fun V : Point L A C => x V) he
  simp only [x_frob, hx, ← pow_mul] at he'
  change p.eval z = 0
  unfold p
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
  simpa only [q, pow_succ, pow_zero, one_mul] using he'

theorem frob_injective : Function.Injective (π L A C) :=
  WeierstrassCurve.Affine.Point.map_injective (W' := curve A C)
    (FiniteField.frobeniusAlgHom k L)

theorem away_next {U : Point L A C} (hu : π L A C (π L A C (π L A C (π L A C U))) ≠ U) :
    π L A C (π L A C (π L A C (π L A C (π L A C U)))) ≠ π L A C U :=
  fun he => hu (frob_injective he)

theorem cover_finite_away (H U : Point L A C) (M : Mobius L)
    (hh : π L A C (2 • H) = 2 • H)
    (hf : ∀ V, cover M H (π L A C V) = frob (Fintype.card k) (cover M H V))
    (hu : π L A C (π L A C (π L A C (π L A C U))) ≠ U) :
    ∃ c, cover M H U = some c := by
  cases he : cover M H U with
  | some c => exact ⟨c,rfl⟩
  | none =>
    have he' : cover M H U = cover M H (π L A C U) := by rw [hf,he]; rfl
    have h₂ : π L A C (π L A C U) = U := by
      rcases (cover_fiber M H U (π L A C U) rfl).mp he' with h | h
      · rw [h, h]
      · rw [h, map_sub, hh, h, sub_sub_cancel]
    exact (hu (by rw [h₂,h₂])).elim

variable [CharP k 2] [CharP L 2] [IsAlgClosed L]
    (σ : L ≃+* L) (hw : ((curve A C)⁄L).map σ.toRingHom = (curve A C)⁄L)
    (hσ : ∀ z, σ z = z ^ Fintype.card k)

omit [DecidableEq L] [CharP L 2] [IsAlgClosed L] [Fintype k] in
theorem elliptic_extension (A : k) (hc : C ≠ 0) : ((curve A C)⁄L).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  change IsUnit (((curve A C).map (algebraMap k L)).Δ)
  rw [WeierstrassCurve.map_Δ, discriminant, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (algebraMap k L).injective).mpr (pow_ne_zero _ hc)

include hσ in
theorem coordFunction_fixed (hc : C ≠ 0) (H : Point L A C) (M : Mobius L)
    (hh : π L A C (2 • H) = 2 • H)
    (hf : ∀ V, cover M H (π L A C V) = frob (Fintype.card k) (cover M H V)) :
    coefficientAction σ hw (coordFunction M H) = coordFunction M H := by
  let _ := elliptic_extension (L := L) A hc
  have hπ : ∀ z w (h : ((curve A C)⁄L).Nonsingular z w),
      ∃ h' : ((curve A C)⁄L).Nonsingular (σ z) (σ w),
        π L A C (.some z w h) = .some _ _ h' := by
    intro z w h
    rw [hσ, hσ, π, WeierstrassCurve.Affine.Point.map_some]
    exact ⟨_,rfl⟩
  apply fixed_of_regular σ hw hπ (off_fourth_infinite A hc) frob_injective
  intro U hu
  obtain ⟨c,hc'⟩ := cover_finite_away H U M hh hf hu
  have hq := half_quadratic H hh
  refine ⟨ne_zero_of_away hu, ne_zero_of_away (away_next hu), c,
    coordFunction_regular hu hq M hc', coordFunction_regular (away_next hu) hq M ?_⟩
  rw [hf, hc', hσ]
  rfl

include hσ in
theorem coordFunction_shift_fixed (hc : C ≠ 0) (H R : Point L A C)
    (hh : π L A C (2 • H) = 2 • H) (hr : π L A C R = R) :
    coefficientAction σ hw (coordFunction (coverMatrix H hc) (H-R)) =
      coordFunction (coverMatrix H hc) (H-R) := by
  apply coordFunction_fixed σ hw hσ hc
  · rw [smul_sub, map_sub, hh, map_nsmul, hr]
  · intro V
    rw [cover_shift, cover_shift, ← hr, ← map_add]
    rw [hr]
    exact (coverMatrix_spec H hc hh).2 _

end BinaryCircle.Plane.Local
