import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# One-digit lift for the binary Kummer model

The two reduction maps are ring homomorphisms from the ring of precision
`e+1`. The powers in `Data` are taken in this larger ring unless an explicit
reduction map occurs.
-/

namespace BinaryKummer.Lift

abbrev O (ℓ e : ℕ) := ZMod (ℓ^(e+1))

/-- Reduction to the original precision. -/
abbrev red (ℓ e : ℕ) : O ℓ e →+* ZMod (ℓ^e) :=
  ZMod.castHom (Nat.pow_dvd_pow ℓ (Nat.le_succ e)) (ZMod (ℓ^e))

/-- Reduction to the residue field. -/
abbrev modPrime (ℓ e : ℕ) : O ℓ e →+* ZMod ℓ :=
  ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero e)) (ZMod ℓ)


section Reduction

variable {ℓ e : ℕ}

theorem red_surjective (ℓ e : ℕ) : Function.Surjective (red ℓ e) :=
  ZMod.castHom_surjective _

theorem modPrime_surjective (ℓ e : ℕ) : Function.Surjective (modPrime ℓ e) :=
  ZMod.castHom_surjective _

variable [Fact ℓ.Prime]

/-- Reduction to the residue field factors through any positive precision. -/
theorem modPrime_of_red (he : 0 < e) (x : O ℓ e) :
    ZMod.castHom (dvd_pow_self ℓ he.ne') (ZMod ℓ) (red ℓ e x) = modPrime ℓ e x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]

theorem modPrime_eq_of_red (he : 0 < e) {x y : O ℓ e} (h : red ℓ e x = red ℓ e y) :
    modPrime ℓ e x = modPrime ℓ e y := by
  rw [← modPrime_of_red he x, ← modPrime_of_red he y, h]

/-- One factor vanishes at precision e, the other at precision one. -/
theorem redPrime_mul {x y : O ℓ e} (hx : red ℓ e x = 0) (hy : modPrime ℓ e y = 0) :
    x*y = 0 := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff] at hy
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  exact (pow_succ ℓ e).dvd.trans (Nat.mul_dvd_mul hx hy)

theorem unit_iff_modPrime (x : O ℓ e) : IsUnit x ↔ modPrime ℓ e x ≠ 0 := by
  rw [← ZMod.natCast_zmod_val x, map_natCast,
    ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : ℓ.Prime) (Nat.succ_pos _),
    ne_eq, ZMod.natCast_eq_zero_iff]

/-- Every nonzero member of the last nontrivial ideal has annihilator
precisely the maximal ideal. -/
theorem annihilator {x : O ℓ e} (hx : red ℓ e x = 0) (hne : x ≠ 0) (y : O ℓ e) :
    x*y = 0 ↔ modPrime ℓ e y = 0 := by
  refine ⟨fun h => ?_, redPrime_mul hx⟩
  by_contra hw
  apply hne
  apply ((unit_iff_modPrime _).mpr hw).mul_right_cancel
  rw [h, zero_mul]

end Reduction

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The sign and the multiplicative character at one extra digit of precision. -/
structure Data (ℓ e q d : ℕ) (g c : Fˣ) where
  ε : O ℓ e
  χ : F →*₀ O ℓ e
  sign : ε = 1 ∨ ε = -1
  sign_red : red ℓ e ε = (q : ZMod (ℓ^e)) ^ d
  char_red : red ℓ e (χ (g : F) * (q : O ℓ e)) = red ℓ e ε
  square_red : red ℓ e (χ ((c⁻¹ : Fˣ) : F) ^ 2) = red ℓ e ε * (q : ZMod (ℓ^e))
  sum_char : (∑ a : Fˣ, χ (a : F)) = 0
  sum_sq : (∑ a : Fˣ, χ (a : F) ^ 2) = 0
  unit_factor : IsUnit ((2 : O ℓ e) * ((q : O ℓ e) - 1))
  unit_two : IsUnit (2 : O ℓ e)
  unit_q : IsUnit (q : O ℓ e)
  valuation : ∀ x : O ℓ e, ((q : O ℓ e) - ε * χ ((c⁻¹ : Fˣ) : F) ^ 2) * x = 0 ↔
    modPrime ℓ e x = 0

/-- The scalar that occurs in the matrix equations. -/
abbrev Data.h {ℓ e q d : ℕ} {g c : Fˣ} (D : Data ℓ e q d g c) :=
  D.χ ((c⁻¹ : Fˣ) : F)

theorem Data.sign_sq {ℓ e q d : ℕ} {g c : Fˣ} (D : Data ℓ e q d g c) :
    D.ε ^ 2 = 1 := by
  rcases D.sign with h|h <;> simp [h]

end BinaryKummer.Lift
