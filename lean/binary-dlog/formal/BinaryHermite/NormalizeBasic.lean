import BinaryHermite.Basic

/-! # The power recovery interface with an unknown common multiplier -/

namespace BinaryHermite.Normalize

variable {K : Type*} [Field K] {Ω : Finset K} {β : K} {N : ℕ} {recover : (K → K) → ℕ}

/-- The only property of the Hermite decoder used at this stage. -/
def RecoverSpec (Ω : Finset K) (β : K) (N : ℕ) (recover : (K → K) → ℕ) : Prop :=
  ∀ x < N, ∀ u : K, u ≠ 0 → ∀ R : K → K,
    (∀ z ∈ Ω, R z = u * (1 + β*z)^x) → recover R = x

/-- Equality of the samples up to a common nonzero scalar determines
the complete exponent in the ambient range. -/
def Separates (Ω : Finset K) (β : K) (N : ℕ) : Prop :=
  ∀ x < N, ∀ y < N, ∀ u v : K, u ≠ 0 → v ≠ 0 →
    (∀ z ∈ Ω, u * (1 + β*z)^x = v * (1 + β*z)^y) → x = y

theorem RecoverSpec.separates (h : RecoverSpec Ω β N recover) : Separates Ω β N := by
  intro x hx y hy u v hu hv he
  let R := fun z => u * (1 + β*z)^x
  exact (h x hx u hu R (fun _ _ => rfl)).symm.trans (h y hy v hv R he)

end BinaryHermite.Normalize
