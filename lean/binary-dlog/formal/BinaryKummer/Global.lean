import BinaryKummer.GlobalBasic
import BinaryKummer.Lift

/-!
# A single character over the composite modulus

The generator value `q^(d-1)` is a d-th root of unity modulo `L`.
It allows a construction prior to any choice of local lift. All reductions
of this character agree with the characters used in the local rank proof.
-/

namespace BinaryKummer.Global

variable {F : Type*} [Field F] [Fintype F] {L ℓ e q d : ℕ}

private theorem char_ext {R : Type*} [CommRing R] (g : Fˣ)
    (hc : Fintype.card F = d+1) (hg : orderOf g = d)
    (χ ψ : F →*₀ R) (he : χ (g : F) = ψ (g : F)) : χ = ψ := by
  have hd : 0 < d := by have := Fintype.one_lt_card (α := F); omega
  let _ : NeZero d := ⟨hd.ne'⟩
  have hprim : IsPrimitiveRoot (g:F) d :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_units.trans hg)
  apply MonoidWithZeroHom.ext
  intro z
  by_cases hz : z = 0
  · rw [hz, map_zero, map_zero]
  have hp : z ^ d = 1 := by simpa [hc] using FiniteField.pow_card_sub_one_eq_one z hz
  obtain ⟨i,_,rfl⟩ := hprim.eq_pow_of_pow_eq_one hp
  rw [map_pow, map_pow, he]

variable [DecidableEq F] {g c : Fˣ}

/-- Existence at the original modulus. A nontrivial factorization of
`L` is not required. -/
theorem exists_data (hq : 2 ≤ q) (hqd : q = d+1) (hodd : Odd d)
    (hlo : L ∣ q^(2*d)-1) (hnear : Nat.Coprime L (q^2-1))
    (hcard : Fintype.card F = q) (g c : Fˣ) (hg : orderOf g = d) (hc : c^2 = g) :
    Nonempty (Data L q d g c) := by
  have hd : 0 < d := by omega
  have hqpos : 0 < q := by omega
  have hp := (Lift.pow_cast_one_iff L hqpos _).mpr hlo
  have huq : IsUnit (q : ZMod L) := by
    have hu : IsUnit ((q : ZMod L)^(2*d)) := by rw [hp]; exact isUnit_one
    rw [← Nat.sub_add_cancel (show 1 ≤ 2*d by omega), pow_succ, IsUnit.mul_iff] at hu
    exact hu.2
  have hconst : IsUnit ((q : ZMod L)^2 - 1) := by
    have hu := (ZMod.isUnit_iff_coprime (q^2-1) L).mpr hnear.symm
    rwa [Nat.cast_sub (Nat.one_le_pow 2 q hqpos), Nat.cast_pow, Nat.cast_one] at hu
  let ε := (q : ZMod L)^d
  have hs : ε^2 = 1 := by
    rw [show ε = (q : ZMod L)^d from rfl, ← pow_mul, Nat.mul_comm]
    exact hp
  let w := (q : ZMod L)^(d-1)
  have hw : w ^ d = 1 := by
    obtain ⟨m,hm⟩ := hodd
    unfold w
    rw [← pow_mul, show (d-1)*d = (2*d)*m by rw [show d-1 = 2*m by omega]; ring,
      pow_mul, hp, one_pow]
  obtain ⟨χ,hχ⟩ := Lift.exists_character g (hcard.trans hqd) hg w hw
  have hgen : χ (g:F) * (q : ZMod L) = ε := by
    rw [hχ, show w = (q : ZMod L)^(d-1) from rfl, ← pow_succ, Nat.sub_add_cancel hd]
  have hi : χ ((c⁻¹ : Fˣ) : F)^2 * χ (g:F) = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, inv_pow, hc, ← map_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hsq : χ ((c⁻¹ : Fˣ) : F)^2 = ε * (q : ZMod L) := by
    have he : χ ((c⁻¹ : Fˣ) : F)^2 * ε = q := by
      rw [← hgen, ← mul_assoc, hi, one_mul]
    calc
      _ = ε * (χ ((c⁻¹ : Fˣ) : F)^2 * ε) := by rw [mul_left_comm, ← sq, hs, mul_one]
      _ = _ := by rw [he]
  have hu2 : IsUnit (χ (g:F)^2 - 1) := by
    have hh : (χ (g:F)^2 - 1) * (q : ZMod L)^2 = -((q : ZMod L)^2 - 1) := by
      rw [sub_mul, ← mul_pow, hgen, hs, one_mul, neg_sub]
    exact (IsUnit.mul_iff.mp (hh.symm ▸ hconst.neg : IsUnit
      ((χ (g:F)^2 - 1) * (q : ZMod L)^2))).1
  have hu1 : IsUnit (χ (g:F)^1 - 1) := by
    rw [show χ (g:F)^2 - 1 = (χ (g:F)-1)*(χ (g:F)+1) by ring, IsUnit.mul_iff] at hu2
    rw [pow_one]
    exact hu2.1
  refine ⟨⟨ε, χ, rfl, hgen, hs, hsq, hconst, huq, ?_, Lift.sum_char_power χ g 2 hu2,
    hcard.trans hqd, hg⟩⟩
  simpa only [pow_one] using Lift.sum_char_power χ g 1 hu1

namespace Data

variable (D : Data L q d g c)

theorem char_unique (χ' : F →*₀ ZMod L) (hχ' : χ' (g:F) * (q : ZMod L) = D.ε) :
    χ' = D.χ :=
  char_ext g D.card D.gen χ' D.χ (D.unit_q.mul_right_cancel (hχ'.trans D.char_eq.symm))

theorem sign_red (E : Lift.Data ℓ e q d g c) (hdvd : ℓ^e ∣ L) :
    ZMod.castHom hdvd (ZMod (ℓ^e)) D.ε = Lift.red ℓ e E.ε := by
  rw [D.sign_eq, map_pow, map_natCast, E.sign_red]

theorem char_red (E : Lift.Data ℓ e q d g c) (hdvd : ℓ^e ∣ L) :
    (ZMod.castHom hdvd (ZMod (ℓ^e))).toMonoidWithZeroHom.comp D.χ =
    (Lift.red ℓ e).toMonoidWithZeroHom.comp E.χ := by
  let r := ZMod.castHom hdvd (ZMod (ℓ^e))
  apply char_ext g D.card D.gen
  change r (D.χ (g:F)) = Lift.red ℓ e (E.χ (g:F))
  apply (D.unit_q.map r).mul_right_cancel
  rw [← map_mul, D.char_eq, map_natCast, ← map_natCast (Lift.red ℓ e), ← map_mul,
    E.char_red]
  exact D.sign_red E hdvd

theorem h_red (E : Lift.Data ℓ e q d g c) (hdvd : ℓ^e ∣ L) :
    ZMod.castHom hdvd (ZMod (ℓ^e)) D.h = Lift.red ℓ e E.h := by
  exact DFunLike.congr_fun (D.char_red E hdvd) ((c⁻¹ : Fˣ) : F)


/-- The generator fixes both fields of coefficient data uniquely. -/
instance : Subsingleton (Data L q d g c) where
  allEq A B := by
    have he : B.ε = A.ε := B.sign_eq.trans A.sign_eq.symm
    have hc : B.χ = A.χ := A.char_unique B.χ (B.char_eq.trans he)
    cases A
    cases B
    cases he
    cases hc
    rfl

section Prime
variable [Fact ℓ.Prime]

theorem sign_prime (E : Lift.Data ℓ e q d g c) (he : 0 < e) (hdvd : ℓ^e ∣ L) :
    ZMod.castHom ((dvd_pow_self ℓ he.ne').trans hdvd) (ZMod ℓ) D.ε = Lift.modPrime ℓ e E.ε := by
  rw [← ZMod.castHom_comp (dvd_pow_self ℓ he.ne') hdvd, RingHom.comp_apply,
    D.sign_red E hdvd, Lift.modPrime_of_red he]

theorem char_prime (E : Lift.Data ℓ e q d g c) (he : 0 < e) (hdvd : ℓ^e ∣ L) :
    (ZMod.castHom ((dvd_pow_self ℓ he.ne').trans hdvd) (ZMod ℓ)).toMonoidWithZeroHom.comp D.χ =
    (Lift.modPrime ℓ e).toMonoidWithZeroHom.comp E.χ := by
  apply MonoidWithZeroHom.ext
  intro x
  have hx : ZMod.castHom hdvd (ZMod (ℓ^e)) (D.χ x) = Lift.red ℓ e (E.χ x) :=
    DFunLike.congr_fun (D.char_red E hdvd) x
  change ZMod.castHom ((dvd_pow_self ℓ he.ne').trans hdvd) (ZMod ℓ) (D.χ x) = Lift.modPrime ℓ e (E.χ x)
  rw [← ZMod.castHom_comp (dvd_pow_self ℓ he.ne') hdvd, RingHom.comp_apply,
    hx, Lift.modPrime_of_red he]

theorem h_prime (E : Lift.Data ℓ e q d g c) (he : 0 < e) (hdvd : ℓ^e ∣ L) :
    ZMod.castHom ((dvd_pow_self ℓ he.ne').trans hdvd) (ZMod ℓ) D.h =
      Lift.modPrime ℓ e E.h := by
  exact DFunLike.congr_fun (D.char_prime E he hdvd) ((c⁻¹ : Fˣ) : F)

end Prime

end Data

end BinaryKummer.Global
