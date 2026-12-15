import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# One integral coefficient ring for every sufficiently large auxiliary prime

For an integer threshold m, the localization of ℤ obtained by inverting m!
embeds into ℚ and reduces to every prime field of characteristic greater
than m. The factorial only defines a ring for a proof. No factorization or
computation with its elements is required by the algorithm.
-/

noncomputable section

namespace ECIdentity.IntegralBase

def denom (m : ℕ) : ℤ := m.factorial
abbrev Base (m : ℕ) := Localization.Away (denom m)

variable {m ℓ : ℕ}

theorem small_unit (m : ℕ) (n : ℕ) (hn : 0 < n) (h : n ≤ m) :
    IsUnit (n : Base m) := by
  have hs : (n : ℤ) ∣ denom m := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hn h)
  simpa only [map_natCast] using
    (IsLocalization.Away.isUnit_of_dvd (S := Base m) (denom m) hs)

theorem rational_unit (m : ℕ) : IsUnit (Int.castRingHom ℚ (denom m)) := by
  simp only [denom, Int.coe_castRingHom, Int.cast_natCast]
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

def toRat (m : ℕ) : Base m →+* ℚ :=
  IsLocalization.Away.lift (denom m) (rational_unit m)

theorem rational_injective (m : ℕ) : Function.Injective (toRat m) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (denom m)) (toRat m)).mpr
  refine fun a b => ⟨congrArg _,?_⟩
  intro h
  rw [toRat, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h
  exact congrArg _ (Int.cast_injective (α := ℚ) h)

instance (m : ℕ) : Nontrivial (Base m) :=
  ⟨⟨0,1,fun h => zero_ne_one (α := ℚ)
    (by simpa only [map_zero,map_one] using congrArg (toRat m) h)⟩⟩

theorem series_injective (m : ℕ) :
    Function.Injective (PowerSeries.map (toRat m)) :=
  PowerSeries.map_injective _ (rational_injective m)

theorem prime_unit (hp : ℓ.Prime) (h : m < ℓ) :
    IsUnit (Int.castRingHom (ZMod ℓ) (denom m)) := by
  letI : Fact ℓ.Prime := ⟨hp⟩
  rw [isUnit_iff_ne_zero]
  simp only [denom, Int.coe_castRingHom, Int.cast_natCast, Ne,
    ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
  exact Nat.not_le.mpr h

def reduce (hp : ℓ.Prime) (h : m < ℓ) : Base m →+* ZMod ℓ :=
  IsLocalization.Away.lift (denom m) (prime_unit hp h)

theorem unit_image {R : Type*} [CommRing R] (f : Base m →+* R) (n : ℕ)
    (hn : 0 < n) (h : n ≤ m) : IsUnit (n : R) := by
  simpa only [map_natCast] using (small_unit m n hn h).map f

theorem transfer {V W : PowerSeries (Base m)}
    (hQ : PowerSeries.map (toRat m) V = PowerSeries.map (toRat m) W)
    (hp : ℓ.Prime) (h : m < ℓ) :
    PowerSeries.map (reduce hp h) V = PowerSeries.map (reduce hp h) W :=
  congrArg _ (series_injective m hQ)

end ECIdentity.IntegralBase

#print axioms ECIdentity.IntegralBase.small_unit
#print axioms ECIdentity.IntegralBase.rational_unit
#print axioms ECIdentity.IntegralBase.rational_injective
#print axioms ECIdentity.IntegralBase.series_injective
#print axioms ECIdentity.IntegralBase.prime_unit
#print axioms ECIdentity.IntegralBase.unit_image
#print axioms ECIdentity.IntegralBase.transfer

