import BinaryHecke.Derivations

/-!
# Changing the coefficients of a scalar derivation

The augmentation is integral. Both coefficient algebras see the character
obtained by composing this augmentation with their structure maps.
-/

namespace BinaryHecke.RankOne

open BinaryHecke.Duality

variable {R T A B : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {aug : T →ₐ[R] R}

/-- Postcomposition of a derivation with the coefficient map. -/
def reduce (red : A →ₐ[R] B) (δ : derivations ((Algebra.ofId R A).comp aug)) :
    derivations ((Algebra.ofId R B).comp aug) := by
  refine ⟨red.toLinearMap.comp δ.val, ?_⟩
  intro x y
  have h := mem_derivations.mp δ.property x y
  change red (δ.val (x * y)) = algebraMap R B (aug x) * red (δ.val y) +
    algebraMap R B (aug y) * red (δ.val x)
  change δ.val (x * y) = algebraMap R A (aug x) * δ.val y +
    algebraMap R A (aug y) * δ.val x at h
  rw [h, map_add, map_mul, map_mul, red.commutes, red.commutes]

@[simp] theorem reduce_apply (red : A →ₐ[R] B)
    (δ : derivations ((Algebra.ofId R A).comp aug)) (x : T) :
    (reduce red δ).val x = red (δ.val x) := rfl

theorem reduce_ne_zero (red : A →ₐ[R] B)
    (δ : derivations ((Algebra.ofId R A).comp aug))
    (h : ∃ x : T, aug x = 0 ∧ red (δ.val x) ≠ 0) :
    reduce red δ ≠ 0 := by
  obtain ⟨x, _, hx⟩ := h
  intro hδ
  apply hx
  rw [← reduce_apply, hδ]
  rfl

end BinaryHecke.RankOne
