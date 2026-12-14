import BinaryKummer.LiftBasic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring

/-!
# Lifting the scalar character by one digit

All computations needed to define the lifted character take place in the
ring of integers modulo ℓ^(e+1). The kernel of reduction modulo ℓ^e is
square-zero for e ≥ 1, so one linear correction gives the desired d-th
root of unity and also proves its uniqueness.
-/

namespace BinaryKummer.Lift

section Sign

variable {ℓ e q d : ℕ}

theorem pow_cast_one_iff (m : ℕ) (hq : 0 < q) (n : ℕ) :
    (q : ZMod m) ^ n = 1 ↔ m ∣ q^n - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow n q hq),
    Nat.cast_pow, Nat.cast_one, sub_eq_zero]

variable [Fact ℓ.Prime]

theorem two_unit (hℓ : ℓ ≠ 2) : IsUnit (2 : O ℓ e) := by
  rw [← Nat.cast_two, ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : ℓ.Prime) (Nat.succ_pos _)]
  exact fun h => ((Nat.dvd_prime Nat.prime_two).mp h).elim
    (Fact.out : ℓ.Prime).ne_one hℓ

theorem d_unit (hqd : q = d + 1) (hnear : ¬ ℓ ∣ q^2 - 1) :
    IsUnit (d : O ℓ e) := by
  have hm : q-1 ∣ q^2-1 := by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one q (show 1 ∣ 2 by decide)
  rw [hqd, Nat.add_sub_cancel] at hm
  rw [hqd] at hnear
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : ℓ.Prime) (Nat.succ_pos _)]
  exact fun h => hnear (h.trans hm)

theorem q_unit (he : 0 < e) (hq : 2 ≤ q) (hd : 0 < d) (hlo : ℓ^e ∣ q^(2*d)-1) :
    IsUnit (q : O ℓ e) := by
  have hv : (q : ZMod ℓ)^(2*d) = 1 :=
    (pow_cast_one_iff ℓ (by omega : 0 < q) _).mpr ((dvd_pow_self ℓ he.ne').trans hlo)
  rw [unit_iff_modPrime, map_natCast]
  intro h
  rw [h, zero_pow (Nat.mul_pos (by decide : 0 < 2) hd).ne'] at hv
  exact zero_ne_one hv

/-- There are only two square roots of one at the old precision.
The selected sign is represented at the new precision. -/
theorem existsUnique_sign (he : 0 < e) (hℓ : ℓ ≠ 2) (hq : 2 ≤ q)
    (hlo : ℓ^e ∣ q^(2*d)-1) :
    ∃! ε : O ℓ e, (ε = 1 ∨ ε = -1) ∧ red ℓ e ε = (q : ZMod (ℓ^e))^d := by
  let a := (q : O ℓ e)^d
  have h2 : IsUnit (2 : O ℓ e) := two_unit hℓ
  have hA : red ℓ e a = (q : ZMod (ℓ^e))^d := by rw [map_pow, map_natCast]
  have hprod : red ℓ e (a-1) * red ℓ e (a+1) = 0 := by
    rw [← map_mul, show (a-1)*(a+1) = a^2-1 by ring, map_sub, map_pow,
      hA, ← pow_mul, Nat.mul_comm d 2, map_one,
      (pow_cast_one_iff (ℓ^e) (by omega : 0 < q) _).mpr hlo, sub_self]
  have hnon : modPrime ℓ e (2 : O ℓ e) ≠ 0 := (unit_iff_modPrime _).mp h2
  have hsign : ∃ ε : O ℓ e, (ε = 1 ∨ ε = -1) ∧ red ℓ e ε = red ℓ e a := by
    by_cases h : modPrime ℓ e (a-1) = 0
    · have hu : IsUnit (a+1) := (unit_iff_modPrime _).mpr (by
        rw [show a+1=(a-1)+2 by ring, map_add, h, zero_add]
        exact hnon)
      have hh : red ℓ e (a-1) = 0 := (hu.map (red ℓ e)).mul_right_cancel (by
        rw [hprod, zero_mul])
      rw [map_sub, sub_eq_zero] at hh
      exact ⟨1, Or.inl rfl, hh.symm⟩
    · have hu : IsUnit (a-1) := (unit_iff_modPrime _).mpr h
      have hh : red ℓ e (a+1) = 0 := (hu.map (red ℓ e)).mul_left_cancel (by
        rw [hprod, mul_zero])
      rw [map_add] at hh
      exact ⟨-1, Or.inr rfl, by rw [map_neg, neg_eq_of_add_eq_zero_left hh]⟩
  obtain ⟨ε, hs, hr⟩ := hsign
  refine ⟨ε, ⟨hs, hr.trans hA⟩, ?_⟩
  intro b hb
  have heq := modPrime_eq_of_red he (hb.2.trans (hr.trans hA).symm)
  have hneq : modPrime ℓ e (1 : O ℓ e) ≠ modPrime ℓ e (-1 : O ℓ e) := by
    intro h
    apply hnon
    rw [show (2 : O ℓ e) = 1 - (-1) by ring, map_sub, h, sub_self]
  rcases hb.1 with rfl|rfl <;> rcases hs with rfl|rfl
  · rfl
  · exact (hneq heq).elim
  · exact (hneq heq.symm).elim
  · rfl

end Sign

section LiftRoot

variable {ℓ e d : ℕ} [Fact ℓ.Prime]

/-- A first-order calculation in the square-zero kernel of reduction. -/
theorem linear_power (he : 0 < e) {x : O ℓ e} (hx : red ℓ e x = 0) (n : ℕ) :
    (1+x)^n = 1 + (n : O ℓ e) * x := by
  have h0 : modPrime ℓ e x = 0 := by rw [← modPrime_of_red he, hx, map_zero]
  have hxx := redPrime_mul hx h0
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      _ = 1 + ((n : O ℓ e)+1)*x + n*(x*x) := by ring
      _ = _ := by rw [hxx, mul_zero, add_zero]

private theorem power_of_lift (he : 0 < e) {Y : O ℓ e} (hY : red ℓ e Y = 1) (n : ℕ) :
    Y ^ n = 1 + (n : O ℓ e) * (Y-1) := by
  have hz : red ℓ e (Y-1) = 0 := by rw [map_sub, hY, map_one, sub_self]
  rw [← linear_power he hz, add_sub_cancel]

/-- Hensel lifting of the inverse of Y in the d-th roots of unity. -/
theorem existsUnique_lift (he : 0 < e) (hd : IsUnit (d : O ℓ e))
    (Y : O ℓ e) (hu : IsUnit Y) (hY : red ℓ e (Y^d) = 1) :
    ∃! w : O ℓ e, w^d = 1 ∧ red ℓ e (w*Y) = 1 := by
  obtain ⟨a, ha⟩ := hd.exists_right_inv
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  let t := a * (Y^d - 1)
  let w := (1+t) * b
  have ht : red ℓ e t = 0 := by
    unfold t
    rw [map_mul, map_sub, hY, map_one, sub_self, mul_zero]
  have hw : w * Y = 1 + t := by rw [show w = (1+t) * b by rfl, mul_assoc, hb, mul_one]
  have hdw : (d : O ℓ e) * t = Y^d-1 := by unfold t; rw [← mul_assoc, ha, one_mul]
  have hr : red ℓ e (w*Y) = 1 := by rw [hw, map_add, map_one, ht, add_zero]
  have hw1 : w^d = 1 := by
    apply (hu.pow d).mul_right_cancel
    rw [← mul_pow, hw, linear_power he ht, hdw, one_mul, add_sub_cancel]
  refine ⟨w, ⟨hw1,hr⟩, ?_⟩
  intro z hz
  have eq : (z * Y)^d = (w * Y)^d := by rw [mul_pow, mul_pow, hz.1, hw1]
  rw [power_of_lift he hz.2, power_of_lift he hr, add_right_inj] at eq
  exact hu.mul_right_cancel (sub_left_inj.mp (hd.mul_left_cancel eq))

/-- The root at the lifted precision has the required value ε/q at
the original precision. -/
theorem exists_character_value {q : ℕ} (he : 0 < e) (hd : IsUnit (d : O ℓ e))
    (hodd : Odd d) (hu : IsUnit (q : O ℓ e))
    (ε : O ℓ e) (hs : ε = 1 ∨ ε = -1) (hr : red ℓ e ε = (q : ZMod (ℓ^e)) ^ d) :
    ∃ w : O ℓ e, w^d = 1 ∧ red ℓ e (w*(q:O ℓ e)) = red ℓ e ε := by
  have hε : IsUnit ε := by rcases hs with rfl|rfl <;> simp
  have hεd : ε^d = ε := by rcases hs with rfl|rfl <;> simp [hodd.neg_one_pow]
  have hε2 : ε*ε = 1 := by rcases hs with rfl|rfl <;> simp
  have hY : red ℓ e ((ε*q)^d) = 1 := by
    rw [mul_pow, hεd, map_mul, map_pow, map_natCast, ← hr, ← map_mul, hε2, map_one]
  obtain ⟨w, hw, _⟩ := existsUnique_lift he hd _ (hε.mul hu) hY
  refine ⟨w, hw.1, ?_⟩
  calc
    _ = red ℓ e (w * (ε*q) * ε) := by rw [mul_assoc w (ε*q), mul_right_comm ε, hε2, one_mul]
    _ = _ := by rw [map_mul, hw.2, one_mul]

end LiftRoot

section Character

variable {F : Type*} [Field F] [Fintype F] {R : Type*} [CommRing R]

/-- Extend a value assigned to a generator of the finite multiplicative
group to a multiplicative character, normalized to be zero at zero. -/
theorem exists_character {d : ℕ} (g : Fˣ) (hcard : Fintype.card F = d+1)
    (hg : orderOf g = d) (w : R) (hw : w ^ d = 1) :
    ∃ χ : F →*₀ R, χ (g : F) = w := by
  classical
  have hd : 0 < d := by have := Fintype.one_lt_card (α := F); omega
  let _ : NeZero d := ⟨hd.ne'⟩
  have ho : orderOf (g : F) = d := orderOf_units.trans hg
  have hf : IsOfFinOrder (g : F) := orderOf_pos_iff.mp (by rw [ho]; exact hd)
  have hprim : IsPrimitiveRoot (g : F) d := IsPrimitiveRoot.iff_orderOf.mpr ho
  have hall : ∀ z : Fˣ, ∃ i < d, (g : F)^i = (z : F) := by
    intro z
    apply hprim.eq_pow_of_pow_eq_one
    simpa [hcard] using (FiniteField.pow_card_sub_one_eq_one (z : F) z.ne_zero)
  choose ix _ hix using hall
  let f : F → R := fun z => if h : z = 0 then 0 else w ^ ix (Units.mk0 z h)
  have hf0 : f 0 = 0 := by simp [f]
  have hp (z : F) (n : ℕ) (hn : (g : F) ^ n = z) : f z = w ^ n := by
    have hz : z ≠ 0 := hn ▸ pow_ne_zero _ g.ne_zero
    have hpow : (g : F) ^ ix (Units.mk0 z hz) = (g : F)^n := (hix _).trans hn.symm
    have hmod := hf.pow_eq_pow_iff_modEq.mp hpow
    rw [ho] at hmod
    unfold f
    rw [dif_neg hz]
    exact pow_eq_pow_of_modEq hmod hw
  have hf1 : f 1 = 1 := by rw [hp 1 0 (pow_zero _), pow_zero]
  have hfm : ∀ z t, f (z*t) = f z * f t := by
    intro z t
    by_cases hz : z = 0
    · simp [hz,hf0]
    by_cases ht : t = 0
    · simp [ht,hf0]
    have ez : (g:F) ^ ix (Units.mk0 z hz) = z := hix _
    have et : (g:F) ^ ix (Units.mk0 t ht) = t := hix _
    rw [hp z _ ez, hp t _ et, ← pow_add]
    exact hp _ _ (by rw [pow_add, ez, et])
  refine ⟨{ toFun := f, map_zero' := hf0, map_one' := hf1, map_mul' := hfm }, ?_⟩
  change f (g : F) = w
  rw [hp _ 1 (pow_one _), pow_one]

/-- Orthogonality over a ring with zero divisors. The difference at one
group element must be invertible. -/
theorem sum_char_power [DecidableEq F] (χ : F →*₀ R) (g : Fˣ) (n : ℕ)
    (hu : IsUnit (χ (g:F)^n - 1)) :
    (∑ a : Fˣ, χ (a : F)^n) = 0 := by
  apply hu.mul_left_cancel
  rw [mul_zero, sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun a => ?_)
  change χ (g : F)^n * χ (a : F)^n = χ ((g*a : Fˣ) : F)^n
  rw [Units.val_mul, map_mul, mul_pow]

end Character

section Valuation

variable {ℓ e q d : ℕ} [Fact ℓ.Prime]

theorem square_difference_unit (he : 0 < e) (hq : 2 ≤ q) (hnear : ¬ ℓ ∣ q^2-1)
    {w ε : O ℓ e} (hs : ε^2 = 1) (hr : red ℓ e (w*q) = red ℓ e ε) :
    IsUnit (w^2 - 1) := by
  have hmod := modPrime_eq_of_red he hr
  rw [unit_iff_modPrime, map_sub, map_pow, map_one]
  intro hz
  have hw := sub_eq_zero.mp hz
  apply hnear
  apply (pow_cast_one_iff ℓ (by omega : 0 < q) 2).mp
  have hp := congrArg (fun a => a ^ 2) hmod
  change modPrime ℓ e (w * q) ^ 2 = modPrime ℓ e ε ^ 2 at hp
  rw [map_mul, map_natCast, mul_pow, hw, one_mul, ← map_pow, hs, map_one] at hp
  exact hp

omit [Fact ℓ.Prime] in
theorem inverse_square_reduction {w ε h : O ℓ e} (hs : ε^2 = 1)
    (hr : red ℓ e (w*q) = red ℓ e ε) (hi : h^2*w = 1) :
    red ℓ e (h^2) = red ℓ e ε * (q : ZMod (ℓ^e)) := by
  have hε : red ℓ e ε * red ℓ e ε = 1 := by
    rw [← map_mul, ← sq, hs, map_one]
  have heq : red ℓ e (h^2) * red ℓ e ε = (q : ZMod (ℓ^e)) := by
    rw [← hr, ← map_mul, ← mul_assoc, hi, one_mul, map_natCast]
  rw [← heq, mul_left_comm, hε, mul_one]

/-- The residue of q equals ε h² at precision e but not at precision e+1.
The strict inequality follows from the 2d-th powers. -/
theorem valuation_exact (hq : 2 ≤ q) (hhi : ¬ ℓ^(e+1) ∣ q^(2*d)-1)
    {ε h : O ℓ e} (hs : ε^2 = 1) (hh : h^d = 1)
    (hsq : red ℓ e (h^2) = red ℓ e ε * (q : ZMod (ℓ^e))) (x : O ℓ e) :
    ((q : O ℓ e) - ε*h^2)*x = 0 ↔ modPrime ℓ e x = 0 := by
  apply annihilator
  · rw [map_sub, map_natCast, map_mul, hsq, ← mul_assoc, ← map_mul, ← sq, hs, map_one,
      one_mul, sub_self]
  · intro hz
    apply hhi
    apply (pow_cast_one_iff (ℓ^(e+1)) (by omega : 0 < q) _).mp
    rw [sub_eq_zero] at hz
    rw [hz, mul_pow, pow_mul ε 2 d, hs, one_pow, one_mul, Nat.mul_comm 2 d,
      pow_mul, pow_right_comm h 2 d, hh, one_pow, one_pow]

end Valuation

section Construction

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ℓ e q d : ℕ} [Fact ℓ.Prime]

/-- Construct the lifted sign and character given the exact ℓ-power
divisibility and the generator of the base field. The construction does
not require that the complementary part of the group order be factored. -/
theorem exists_data (he : 0 < e) (hℓ : ℓ ≠ 2) (hq : 2 ≤ q)
    (hqd : q = d+1) (hodd : Odd d) (hnear : ¬ ℓ ∣ q^2-1)
    (hlo : ℓ^e ∣ q^(2*d)-1) (hhi : ¬ ℓ^(e+1) ∣ q^(2*d)-1)
    (hcard : Fintype.card F = q) (g c : Fˣ) (hg : orderOf g = d) (hc : c^2 = g) :
    Nonempty (Data ℓ e q d g c) := by
  have huq : IsUnit (q : O ℓ e) := q_unit he hq (by omega) hlo
  have hud : IsUnit (d : O ℓ e) := d_unit hqd hnear
  have hu2 : IsUnit (2 : O ℓ e) := two_unit hℓ
  have hum : IsUnit ((q : O ℓ e) - 1) := by
    rw [hqd, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact hud
  obtain ⟨ε, ⟨hs,hr⟩, _⟩ := existsUnique_sign he hℓ hq hlo
  have hs2 : ε^2 = 1 := by rcases hs with rfl|rfl <;> simp
  obtain ⟨w, hw, hwr⟩ := exists_character_value he hud hodd huq ε hs hr
  obtain ⟨χ,hχ⟩ := exists_character g (hcard.trans hqd) hg w hw
  have hu_sq := square_difference_unit he hq hnear hs2 hwr
  have hu_one : IsUnit (w-1) := by
    rw [show w^2-1=(w-1)*(w+1) by ring, IsUnit.mul_iff] at hu_sq
    exact hu_sq.1
  have hchar : red ℓ e (χ (g : F)*q) = red ℓ e ε := by rw [hχ, hwr]
  have hi : χ ((c⁻¹ : Fˣ) : F)^2 * χ (g : F) = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, inv_pow, hc, ← map_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hsq := inverse_square_reduction hs2 hchar hi
  have hd : χ ((c⁻¹ : Fˣ) : F)^d = 1 := by
    have hpow := FiniteField.pow_card_sub_one_eq_one ((c⁻¹ : Fˣ) : F) (c⁻¹).ne_zero
    rw [hcard, hqd, Nat.add_sub_cancel] at hpow
    rw [← map_pow, hpow, map_one]
  refine ⟨⟨ε, χ, hs, hr, hchar, hsq, ?_, ?_, hu2.mul hum, hu2, huq,
    valuation_exact hq hhi hs2 hd hsq⟩⟩
  · have hu : IsUnit (χ (g : F)^1 - 1) := by rw [hχ, pow_one]; exact hu_one
    simpa only [pow_one] using sum_char_power χ g 1 hu
  · exact sum_char_power χ g 2 (by rw [hχ]; exact hu_sq)

end Construction
end BinaryKummer.Lift
