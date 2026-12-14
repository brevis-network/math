import BinaryCircle.ChoiceCover
import BinaryCircle.ChoiceLabels
import BinaryCircle.NuTrace

/-!
# Scalar extension for the computed projective labels

Both the choice of the descent matrix and its projective evaluation
commute with scalar extension. This identifies the finite labels with
the geometric covers, including the fiber at infinity.
-/

namespace BinaryCircle.Plane

open BinaryHecke BinaryHecke.Model

variable {k J L : Type*} [Field k] [Field J] [Field L]
    [DecidableEq J] [DecidableEq L]

theorem direction_map (f : J →+* L) (v : J × J) :
    direction (f v.1, f v.2) = Option.map f (direction v) := by
  by_cases h : v.2 = 0
  · simp [direction, h]
  · simp [direction, h, (map_ne_zero_iff _ f.injective).mpr h]

variable [Algebra k J] [Algebra k L] [Algebra J L] [IsScalarTower k J L] {A C : k}

theorem abscissa_extend (P : Point J A C) :
    abscissa (Model.extend J L A C P) =
      (algebraMap J L (abscissa P).1, algebraMap J L (abscissa P).2) := by
  by_cases h : P = 0
  · simp [h]
  · rw [abscissa_of_ne_zero ((map_ne_zero_iff _ Model.extend_injective).mpr h),
      abscissa_of_ne_zero h, Nu.extend_x]
    simp

variable [Fintype k]

theorem parameter_extend (H : Point J A C) :
    parameter (Model.extend J L A C H) = algebraMap J L (parameter H) := by
  unfold parameter
  simp only [Nu.extend_x, Nu.extend_y, ← map_pow, (algebraMap J L).injective.eq_iff]
  split <;> rfl

theorem coverMatrix_apply_extend (H : Point J A C) (hc : C ≠ 0) (v : J × J) :
    (coverMatrix (Model.extend J L A C H) hc).apply
        (algebraMap J L v.1, algebraMap J L v.2) =
      (algebraMap J L ((coverMatrix H hc).apply v).1,
       algebraMap J L ((coverMatrix H hc).apply v).2) := by
  have hfix : parameter (Model.extend J L A C H) ^ Fintype.card k =
      parameter (Model.extend J L A C H) ↔
      parameter H ^ Fintype.card k = parameter H := by
    rw [parameter_extend, ← map_pow, (algebraMap J L).injective.eq_iff]
  by_cases h : parameter H ^ Fintype.card k = parameter H
  · rw [coverMatrix, dif_pos (hfix.mpr h), coverMatrix, dif_pos h]
    simp
  · rw [coverMatrix, dif_neg (mt hfix.mp h), coverMatrix, dif_neg h]
    simp only [Mobius.apply, Mobius.descent, map_add, map_mul, map_one, map_pow,
      parameter_extend, ← IsScalarTower.algebraMap_apply k J L]

theorem cover_extend (H U : Point J A C) (hc : C ≠ 0) :
    cover (coverMatrix (Model.extend J L A C H) hc)
        (Model.extend J L A C H) (Model.extend J L A C U) =
      Option.map (algebraMap J L) (cover (coverMatrix H hc) H U) := by
  rw [cover, ← map_sub, abscissa_extend, coverMatrix_apply_extend, direction_map]
  rfl

end BinaryCircle.Plane

namespace BinaryCircle.ChoicePlan.Tracks

open BinaryHecke BinaryHecke.Model BinaryHermite Weight

variable {k K J L I : Type} {T : Type*} [AddCommGroup T] [DecidableEq T]
    [Field k] [Field K] [Field J] [Field L]
    [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
    [IsScalarTower k K L] [IsScalarTower k J L] [Fintype k]
    [DecidableEq K] [DecidableEq J] [DecidableEq L]
    {A C : k} {q d n a : ℕ} {D₀ : Elliptic.Data q d (Point K A C) K}
    {S : Nu.Extension L D₀ n} {B : ChoicePlan D₀ T (Point J A S.R.C₁) (Option J) I}
    (e : B.Tracks S)

theorem projection_eq (he : ∀ z, (e.β z).val = Model.extend J L A S.R.C₁ z)
    (hl : B.label = B.toPointChoices.coverLabel S.R.ne)
    (j : Bool) (z : Point J A S.R.C₁) :
    e.projection j z = Option.map (algebraMap J L) (B.label j z) := by
  rw [projection, half, he, he, hl, PointChoices.coverLabel]
  exact Plane.cover_extend _ _ _

variable (P : Square n a q d) [CharP k 2] [CharP L 2] [IsAlgClosed L]

/-- The cover obtained by evaluating the projective label in the quadratic field. -/
noncomputable def finiteCover (hg : ∀ z, z ∈ B.quadratic) (hk : Fintype.card k = q)
    (he : ∀ z, (e.β z).val = Model.extend J L A S.R.C₁ z)
    (hl : B.label = B.toPointChoices.coverLabel S.R.ne) :
    DoubleCover (e.geometric P).data S.Quadratic.subtype S.R.Z.π' L q :=
  e.cover P hg hk (Option.map (algebraMap J L)) none rfl (e.projection_eq he hl)

theorem finite_valid (hg : ∀ z, z ∈ B.quadratic) (hk : Fintype.card k = q)
    (he : ∀ z, (e.β z).val = Model.extend J L A S.R.C₁ z)
    (hl : B.label = B.toPointChoices.coverLabel S.R.ne)
    (hp : ∀ t i, (B.pair t i).1 + (B.pair t i).2 = B.geometry.ι t) :
    (e.geometric P).data.Valid q P.residueUnit :=
  e.cover_valid P hg hk (Option.map (algebraMap J L))
    (Option.map_injective (algebraMap J L).injective)
    none rfl (e.projection_eq he hl) hp

end BinaryCircle.ChoicePlan.Tracks
