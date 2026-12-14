import BinaryKummer.MatrixBasic

/-!
# Input identities and simultaneous eigenvector systems for the rank argument
-/

namespace BinaryKummer.Tensor

open Matrix

variable {F U R S : Type*} [Field F] [Fintype F] [DecidableEq F] [CommGroup U]
  [Fintype U] [DecidableEq U] [CommRing R] [CommRing S]

/-- The hypotheses that arise from the four-index counts and the two
one-variable sums. The character-sum and sign identities are separate. -/
structure Hyp (P N : Matrix U U R) (T : Fˣ → Matrix U U R)
    (q : ℕ) (c : Fˣ) (χ : F →*₀ R) : Prop where
  card : Fintype.card F = q
  diff : c ≠ c⁻¹
  Tc : T c = 1
  Tinv : T c⁻¹ = J U R
  sum_inv : (∑ t : Fˣ, χ (t⁻¹).val • T t) = -P - N * J U R
  sum_pos : (∑ t : Fˣ, χ t.val • T t) = -N - P * J U R
  corr : ∀ i j a b, correlation P N T q i j a b = correlation P N T q i j b a

/-- The system reduced by a ring homomorphism. Both the precision-e vector
of actual logarithms and the precision-one competitor use this definition. -/
structure Solution (P N : Matrix U U R) (T : Fˣ → Matrix U U R)
    (q : ℕ) (c : Fˣ) (χ : F →*₀ R) (h ε : R)
    (φ : R →+* S) (x : U → S) : Prop where
  parity : (J U R).map φ *ᵥ x = φ ε • x
  left : P.map φ *ᵥ x = φ h • x
  right : N.map φ *ᵥ x = φ (ε * h) • x
  circles (t : Fˣ) : (M T q c t).map φ *ᵥ x = φ (μ χ h ε t) • x

end BinaryKummer.Tensor
