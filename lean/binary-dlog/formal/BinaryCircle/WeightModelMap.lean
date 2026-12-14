import BinaryCircle.ShiftDescent
import BinaryCircle.TranslationRegular
import BinaryCircle.WeightGeneric

/-!
# A function field homomorphism from its affine coordinate formulas

Regular coordinate formulas on a set with infinite image satisfy the
target curve equation in the function field. They define a nonconstant
point and therefore a pullback of fractions preserving the regular
values at each point of the set.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open BinaryHecke BinaryHecke.Model Plane.Local
open scoped WeierstrassCurve.Affine

theorem infinite_image_of_cofinite {α β : Type*} [Infinite β] {f : α → β}
    (hf : Function.Surjective f) {s : Set α} (hs : sᶜ.Finite) : (f '' s).Infinite := by
  apply (hs.image f).infinite_compl.mono
  intro y hy
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨x, by_contra fun h => hy ⟨x,h,rfl⟩, rfl⟩

variable {k L : Type*} [Field k] [Field L] [Algebra k L]
    [CharP k 2] [IsAlgClosed L] [DecidableEq L] {A C C₁ : k}

local notation "W" => ((curve A C)⁄L)
local notation "V" => ((curve A C₁)⁄L)
local notation "FF" => WeierstrassCurve.Affine.FunctionField ((curve A C)⁄L)

/-- Regular values on an infinite set of points detect the curve equation
as an identity of fractions. -/
theorem field_of_regular (hc : C ≠ 0) (hc₁ : C₁ ≠ 0)
    (φ : Point L A C → Point L A C₁) (s : Set (Point L A C))
    (hi : (φ '' s).Infinite) (hf : ∀ P ∈ s, P ≠ 0 ∧ φ P ≠ 0)
    (X Y : FF)
    (hx : ∀ P (h : P ∈ s), Regular (ev P (hf P h).1) X (x (φ P)))
    (hy : ∀ P (h : P ∈ s), Regular (ev P (hf P h).1) Y (y (φ P))) :
    ∃ ρ : (V).FunctionField →+* FF,
      (∀ a, ρ (coefficient V a) = coefficient W a) ∧
      ρ (fieldX V) = X ∧ ρ (fieldY V) = Y ∧
      ∀ P (h : P ∈ s) f a, Regular (ev (φ P) (hf P h).2) f a →
        Regular (ev P (hf P h).1) (ρ f) a := by
  let _ := elliptic_extension (L := L) A hc
  let _ := elliptic_extension (L := L) A hc₁
  have he : Kloosterman.eqn (coefficient W (algebraMap k L A))
      (coefficient W (algebraMap k L C₁)) X Y := by
    unfold Kloosterman.eqn
    by_contra hne
    apply Set.Infinite.of_image φ hi
    apply (finite_regular_zeros (sub_ne_zero.mpr hne)).subset
    intro P hP
    have hp := (hf P hP).1
    have ha := regular_coeff hp (algebraMap k L A)
    have hc' := regular_coeff hp (algebraMap k L C₁)
    have hu := hx P hP
    have hv := hy P hP
    have hh := ((hv.power 2).add (hu.mul hv)).sub
      (((hu.power 3).add (ha.mul (hu.power 2))).add (hc'.power 2))
    have hg := Model.affine _ (hf P hP).2
    unfold Kloosterman.eqn at hg
    rw [hg, sub_self] at hh
    exact ⟨hp,hh⟩
  have he' : Y^2 + (algebraMap L FF (V).a₁*X + algebraMap L FF (V).a₃)*Y =
      X^3 + algebraMap L FF (V).a₂*X^2 + algebraMap L FF (V).a₄*X + algebraMap L FF (V).a₆ := by
    change Y^2 + (algebraMap L FF (algebraMap k L 1)*X + algebraMap L FF (algebraMap k L 0))*Y =
      X^3 + algebraMap L FF (algebraMap k L A)*X^2 +
        algebraMap L FF (algebraMap k L 0)*X + algebraMap L FF (algebraMap k L (C₁^2))
    simp only [map_one, map_zero, one_mul, add_zero, zero_mul, map_pow]
    simpa only [Kloosterman.eqn, Generic.coeff_alg] using he
  have hn : ∀ z w : L, (V).Nonsingular z w → X = algebraMap L FF z →
      Y = algebraMap L FF w → False := by
    intro z w hw hX hY
    apply hi
    apply (Set.finite_singleton (WeierstrassCurve.Affine.Point.some z w hw)).subset
    rintro _ ⟨P,hP,rfl⟩
    obtain ⟨hp,hp'⟩ := hf P hP
    have hu := hx P hP
    have hv := hy P hP
    rw [hX, ← Generic.coeff_alg] at hu
    rw [hY, ← Generic.coeff_alg] at hv
    have h₁ := hu.unique (regular_coeff hp z)
    have h₂ := hv.unique (regular_coeff hp w)
    change φ P = .some z w hw
    generalize φ P = Q at h₁ h₂ hp' ⊢
    cases Q with
    | zero => exact (hp' rfl).elim
    | some => rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨h₁,h₂⟩
  let ρ := Generic.field V X Y he' hn
  have hρ : ∀ a, ρ (coefficient V a) = coefficient W a :=
    fun a => (Generic.on_constant _ _ _ _ _ a).trans (Generic.coeff_alg W a).symm
  have h₁ : ρ (fieldX V) = X := Generic.on_X _ _ _ _ _
  have h₂ : ρ (fieldY V) = Y := Generic.on_Y _ _ _ _ _
  refine ⟨ρ,hρ,h₁,h₂,fun P hP f a h => ?_⟩
  apply pullback_regular (hf P hP).1 (hf P hP).2 ρ hρ _ _ h
  · rw [h₁]
    exact hx P hP
  · rw [h₂]
    exact hy P hP

end BinaryCircle.Weight.Divisors.Weierstrass
