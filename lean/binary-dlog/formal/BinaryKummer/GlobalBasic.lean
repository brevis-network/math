import BinaryKummer.LiftBasic

/-!
# Character data at the composite modulus

The sign in the composite ring is a square root of one. Its local signs
at the distinct prime powers are allowed to differ.
-/

namespace BinaryKummer.Global

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The data used to construct the relation matrix modulo `L`. -/
structure Data (L q d : ℕ) (g c : Fˣ) where
  ε : ZMod L
  χ : F →*₀ ZMod L
  sign_eq : ε = (q : ZMod L)^d
  char_eq : χ (g:F) * (q : ZMod L) = ε
  sign_sq : ε^2 = 1
  square : χ ((c⁻¹ : Fˣ) : F)^2 = ε * (q : ZMod L)
  unit_const : IsUnit ((q : ZMod L)^2 - 1)
  unit_q : IsUnit (q : ZMod L)
  sum_char : (∑ a : Fˣ, χ (a : F)) = 0
  sum_sq : (∑ a : Fˣ, χ (a : F)^2) = 0
  card : Fintype.card F = d+1
  gen : orderOf g = d

/-- The scalar entering the quadratic relations. -/
abbrev Data.h {L q d : ℕ} {g c : Fˣ} (D : Data L q d g c) : ZMod L :=
  D.χ ((c⁻¹ : Fˣ) : F)

end BinaryKummer.Global
