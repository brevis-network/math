import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Lifting a simple root through the square of a composite modulus

The correction uses one square-zero expansion. The modulus is never
factored. The two level-raising factors and their unit cofactors are
kept in the same ring.
-/

namespace BinaryHermite.Square

variable {L d s q : ℕ}

/-- Reduction from the square modulus to the original modulus. -/
abbrev reduce (L : ℕ) : ZMod (L^2) →+* ZMod L :=
  ZMod.castHom (dvd_pow_self L (by decide : (2:ℕ) ≠ 0)) (ZMod L)

/-- A lifted degree-d character with the precise old-line factors and
the two nonresonance conditions used by the spherical pairing. -/
structure Lift (L d s q : ℕ) where
  u : (ZMod (L^2))ˣ
  period : u^d = 1
  red : reduce L u.val = (s:ZMod L)
  first : ∃ v : ZMod (L^2), IsUnit v ∧ (q:ZMod (L^2))-u.val^2 = (L:ZMod (L^2))*v
  second : IsUnit ((q:ZMod (L^2))-(u⁻¹).val^2)
  two : IsUnit (u.val^2 - 1)
  four : IsUnit (u.val^4 - 1)

theorem unit_iff_reduce (hL : 0 < L) (x : ZMod (L^2)) :
    IsUnit x ↔ IsUnit (reduce L x) := by
  let : NeZero (L^2) := ⟨pow_ne_zero _ hL.ne'⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.isUnit_iff_coprime,
    ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by decide : 0 < 2)]

theorem unit_sq {n : ℕ} (hn : Nat.Coprime n L) : IsUnit (n:ZMod (L^2)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr (hn.pow_right 2)

/-- First-order Taylor expansion at a square-zero correction. -/
theorem pow_sub_nil {R : Type*} [CommRing R] (x y : R) (hy : y^2 = 0) (m : ℕ) :
    (x-y)^m = x^m - (m:R)*x^(m-1)*y := by
  cases m with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (x-y) (n+1), ih]
      calc
        _ = x^(n+1+1) - ((n+1+1:ℕ):R)*x^(n+1)*y +
            ((n+1:ℕ):R)*x^n*y^2 := by push_cast; ring
        _ = _ := by rw [hy, mul_zero, add_zero]

/-- Coefficient of L in the Newton correction. The exact quotient is
computed as a natural number before reduction. -/
def coefficient (L d s : ℕ) : ZMod (L^2) :=
  (((s^d-1)/L:ℕ):ZMod (L^2)) * ((d:ZMod (L^2))*(s:ZMod (L^2))^(d-1))⁻¹

def root (L d s : ℕ) : ZMod (L^2) :=
  (s:ZMod (L^2)) - (L:ZMod (L^2))*coefficient L d s

theorem root_reduce (L d s : ℕ) : reduce L (root L d s) = (s:ZMod L) := by
  rw [root, map_sub, map_mul, map_natCast, map_natCast,
    ZMod.natCast_self, zero_mul, sub_zero]

theorem coefficient_unit (hds : Nat.Coprime d L) (hss : Nat.Coprime s L)
    (hi : Nat.Coprime ((s^d-1)/L) L) : IsUnit (coefficient L d s) := by
  have hden := (unit_sq hds).mul ((unit_sq hss).pow (d-1))
  exact (unit_sq hi).mul
    (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (ZMod.mul_inv_of_unit _ hden)))

theorem root_period (hs : 0 < s) (hds : Nat.Coprime d L) (hss : Nat.Coprime s L)
    (hdiv : L ∣ s^d-1) : root L d s ^ d = 1 := by
  have hden := (unit_sq hds).mul ((unit_sq hss).pow (d-1))
  have hnil : ((L:ZMod (L^2))*coefficient L d s)^2 = 0 := by
    rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have hcoeff : (d:ZMod (L^2)) * (s:ZMod (L^2))^(d-1) * coefficient L d s =
      (((s^d-1)/L:ℕ):ZMod (L^2)) := by
    rw [coefficient, mul_left_comm, ZMod.mul_inv_of_unit _ hden, mul_one]
  rw [root, pow_sub_nil _ _ hnil, mul_left_comm _ (L:ZMod (L^2)), hcoeff,
    ← Nat.cast_mul, Nat.mul_div_cancel' hdiv, Nat.cast_sub (Nat.one_le_pow _ _ hs),
    Nat.cast_pow, Nat.cast_one, sub_sub_cancel]

/-- Root with inverse given by the period, independent of any choice
of a unit representative. -/
def rootUnit (hd : 0 < d) (hs : 0 < s) (hds : Nat.Coprime d L)
    (hss : Nat.Coprime s L) (hdiv : L ∣ s^d-1) : (ZMod (L^2))ˣ where
  val := root L d s
  inv := root L d s ^ (d-1)
  val_inv := by
    rw [← pow_succ', Nat.sub_add_cancel hd, root_period hs hds hss hdiv]
  inv_val := by
    rw [← pow_succ, Nat.sub_add_cancel hd, root_period hs hds hss hdiv]

theorem first_factor (hL : 0 < L) (hq : s^2 = q)
    (h₂ : Nat.Coprime 2 L) (hds : Nat.Coprime d L) (hss : Nat.Coprime s L)
    (hi : Nat.Coprime ((s^d-1)/L) L) :
    ∃ v : ZMod (L^2), IsUnit v ∧ (q:ZMod (L^2)) - root L d s ^ 2 =
      (L:ZMod (L^2)) * v := by
  have hsum : IsUnit ((s:ZMod (L^2)) + root L d s) := by
    rw [unit_iff_reduce hL, map_add, root_reduce, map_natCast, ← two_mul]
    simpa only [Nat.cast_ofNat] using
      ((ZMod.isUnit_iff_coprime _ _).mpr h₂).mul ((ZMod.isUnit_iff_coprime _ _).mpr hss)
  refine ⟨_, hsum.mul (coefficient_unit hds hss hi), ?_⟩
  rw [← hq, Nat.cast_pow, sq_sub_sq, show (s:ZMod (L^2))-root L d s =
    (L:ZMod (L^2))*coefficient L d s by rw [root, sub_sub_cancel], mul_left_comm]

theorem other_factors (hL : 0 < L) (hq : s^2 = q) {u : (ZMod (L^2))ˣ}
    (hr : reduce L u.val = (s:ZMod L))
    (hm : IsUnit ((q:ZMod L)-1)) (hp : IsUnit ((q:ZMod L)+1)) :
    IsUnit ((q:ZMod (L^2))-(u⁻¹).val^2) ∧ IsUnit (u.val^2-1) ∧ IsUnit (u.val^4-1) := by
  have hs : reduce L u.val ^ 2 = (q:ZMod L) := by rw [hr, ← Nat.cast_pow, hq]
  have hq₂ : IsUnit ((q:ZMod L)^2-1) := by
    have he := hp.mul hm
    rwa [← sq_sub_sq, one_pow] at he
  refine ⟨?_, ?_, ?_⟩
  · suffices h : IsUnit (((q:ZMod (L^2))-(u⁻¹).val^2) * u.val^2) from (IsUnit.mul_iff.mp h).1
    rw [sub_mul, ← mul_pow, Units.inv_mul, one_pow, unit_iff_reduce hL, map_sub, map_mul,
      map_pow, map_natCast, map_one, hs, ← sq]
    exact hq₂
  · rw [unit_iff_reduce hL, map_sub, map_pow, map_one, hs]
    exact hm
  · rw [unit_iff_reduce hL, map_sub, map_pow, map_one, show 4=(2:ℕ)*2 by decide,
      pow_mul, hs]
    exact hq₂

/-- Construct all the lifted parameters from ordinary integer
divisibility and coprimality tests. -/
def construct (hL : 0 < L) (hd : 0 < d) (hs : 0 < s) (hq : s^2 = q)
    (h₂ : Nat.Coprime 2 L) (hds : Nat.Coprime d L) (hss : Nat.Coprime s L)
    (hdiv : L ∣ s^d-1) (hi : Nat.Coprime ((s^d-1)/L) L)
    (hm : IsUnit ((q:ZMod L)-1)) (hp : IsUnit ((q:ZMod L)+1)) :
    Lift L d s q := by
  let u := rootUnit hd hs hds hss hdiv
  have hr : reduce L u.val = (s:ZMod L) := root_reduce L d s
  have ht := other_factors hL hq hr hm hp
  refine ⟨u, ?_, hr, first_factor hL hq h₂ hds hss hi, ht.1, ht.2.1, ht.2.2⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact root_period hs hds hss hdiv

/-- Among roots whose reductions are fixed, the derivative being a
unit forces equality already in the square modulus. -/
theorem unique_root (hL : 0 < L) (hds : Nat.Coprime d L) (hss : Nat.Coprime s L)
    {x y : ZMod (L^2)} (hx : x^d = 1) (hy : y^d = 1)
    (hr : reduce L x = (s:ZMod L)) (hr' : reduce L y = (s:ZMod L)) : x = y := by
  have hu : IsUnit (∑ i ∈ Finset.range d, x^i*y^(d-1-i)) := by
    rw [unit_iff_reduce hL, map_sum]
    simp only [map_mul, map_pow, hr, hr', geom_sum₂_self]
    exact ((ZMod.isUnit_iff_coprime _ _).mpr hds).mul
      (((ZMod.isUnit_iff_coprime _ _).mpr hss).pow _)
  rw [← sub_eq_zero, ← hu.mul_right_eq_zero, geom_sum₂_mul, hx, hy, sub_self]

theorem Lift.unique (v w : Lift L d s q) (hL : 0 < L)
    (hds : Nat.Coprime d L) (hss : Nat.Coprime s L) : v.u = w.u := by
  apply Units.ext
  exact unique_root hL hds hss (by rw [← Units.val_pow_eq_pow_val, v.period, Units.val_one])
    (by rw [← Units.val_pow_eq_pow_val, w.period, Units.val_one]) v.red w.red

theorem Lift.reduced_square (v : Lift L d s q) (hq : s^2 = q) :
    reduce L (v.u.val ^ 2) = (q:ZMod L) := by rw [map_pow, v.red, ← Nat.cast_pow, hq]

end BinaryHermite.Square
