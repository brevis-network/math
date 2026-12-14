import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Scalar-valued derivations at a character

The target algebra can be the base ring or any of its quotients.
-/

namespace BinaryHecke.Duality

variable {R T A : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [CommRing A] [Algebra R A]

/-- The Leibniz identity at the character `χ`. -/
def IsDerivation (χ : T →ₐ[R] A) (δ : T →ₗ[R] A) : Prop :=
  ∀ x y : T, δ (x*y) = χ x * δ y + χ y * δ x

/-- The module of scalar-valued derivations. -/
def derivations (χ : T →ₐ[R] A) : Submodule A (T →ₗ[R] A) where
  carrier := {δ | IsDerivation χ δ}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro δ ε hδ hε x y
    simp only [LinearMap.add_apply, hδ x y, hε x y, mul_add]
    ac_rfl
  smul_mem' := by
    intro a δ hδ x y
    simp only [LinearMap.smul_apply, smul_eq_mul, hδ x y, mul_add]
    ac_rfl

@[simp] theorem mem_derivations {χ : T →ₐ[R] A} {δ : T →ₗ[R] A} :
    δ ∈ derivations χ ↔ IsDerivation χ δ := Iff.rfl

theorem IsDerivation.map_one_eq_zero {χ : T →ₐ[R] A} {δ : T →ₗ[R] A}
    (h : IsDerivation χ δ) : δ 1 = 0 := by
  have h₁ := h 1 1
  simp only [one_mul, map_one] at h₁
  exact add_left_cancel (h₁.symm.trans (add_zero _).symm)

/-- A derivation is zero as soon as it vanishes on algebra generators. -/
theorem derivation_eq_zero {I : Type*} {χ : T →ₐ[R] A} (v : I → T)
    (hv : Algebra.adjoin R (Set.range v) = ⊤) (δ : derivations χ)
    (h : ∀ i, δ.val (v i) = 0) : δ = 0 := by
  have hd := mem_derivations.mp δ.property
  apply Subtype.ext
  apply LinearMap.ext
  intro t
  change δ.val t = 0
  have ht : t ∈ Algebra.adjoin R (Set.range v) := by rw [hv]; trivial
  refine Algebra.adjoin_induction (p := fun x _ => δ.val x = 0) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨i,rfl⟩
    exact h i
  · intro r
    rw [← mul_one (algebraMap R T r), ← Algebra.smul_def, map_smul,
      hd.map_one_eq_zero, smul_zero]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, zero_add]
  · intro x y _ _ hx hy
    rw [hd x y, hx, hy, mul_zero, mul_zero, zero_add]

/-- Evaluating derivations on a set of generators is injective. -/
theorem derivation_ext {I : Type*} {χ : T →ₐ[R] A} (v : I → T)
    (hv : Algebra.adjoin R (Set.range v) = ⊤) {δ ε : derivations χ}
    (h : ∀ i, δ.val (v i) = ε.val (v i)) : δ = ε := by
  apply sub_eq_zero.mp
  apply derivation_eq_zero v hv
  intro i
  exact sub_eq_zero.mpr (h i)

end BinaryHecke.Duality
