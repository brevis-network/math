import BinaryCircle.Basic

/-!
# Weights on the curve and quotient

The source divisor group may be restricted to fourth-extension points,
with its point map set to zero elsewhere. The quotient divisor group
may contain all geometric points. Its evaluation uses the pushforward
followed by restriction to the fourth extension. The final two identities
apply to functions whose divisors have the prescribed support.
-/

namespace BinaryCircle.Weight

variable {E E₁ D D₁ R K F F₁ : Type*}
  [AddCommGroup E] [AddCommGroup E₁] [AddCommGroup D] [AddCommGroup D₁] [CommRing R]

structure Laws (π : E →+ E) (π₁ : E₁ →+ E₁) (ν : E₁ →+ E) (Q : E) (q : Rˣ)
    (pt : E → D) (pt₁ : E₁ → D₁) (conjugate : D₁ → D₁)
    (div : F → D) (div₁ : F₁ → D₁) (eval : F → K) (normEval : F₁ → K) (L : K → R) where
  W : D →+ R
  W₁ : D₁ →+ R
  hpush : ∀ U, W₁ (pt₁ U) = W (pt (ν U))
  hfrob : ∀ U, W (pt (π U)) = W (pt U)
  htrans : ∀ U, W (pt (U+Q)) = (q⁻¹).val * W (pt U)
  hfrob₁ : ∀ U, W₁ (pt₁ (π₁ U)) = W₁ (pt₁ U)
  hshift₁ : ∀ U V (j : ℕ), ν V = j • Q → W₁ (pt₁ (U+V)) = (q⁻¹).val^j * W₁ (pt₁ U)
  hconj : ∀ Z, W₁ (conjugate Z) = W₁ Z
  hev : ∀ f, W (div f) = L (eval f)
  hnorm : ∀ g, W₁ (div₁ g) = L (normEval g)

end BinaryCircle.Weight
