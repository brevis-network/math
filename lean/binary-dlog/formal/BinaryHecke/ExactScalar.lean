import BinaryHecke.LocalParameters
import BinaryHecke.Old

/-!
# Exact p-adic order of the level-raising scalar

At a retained prime the factor q − u⁻² is a unit. An extra digit of
divisibility for the other factor would force an extra digit for qᴺ − 1.
-/

namespace BinaryHecke.Parameters

variable {n a s q N C p e : ℕ} [Fact p.Prime]

/-- Reduction of a root preserving the prescribed positive precision. -/
theorem root_residue (he : 0 < e) {u : ℤ_[p]ˣ}
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4) :
    PadicInt.toZMod u.val = (s : ZMod p)^4 := by
  rw [← map_natCast (PadicInt.toZMod : ℤ_[p] →+* ZMod p), ← map_pow, ← sub_eq_zero, ← map_sub]
  exact toZMod_zero_of_pow he (by rw [map_sub, hu, map_pow, map_natCast, sub_self])

namespace Good

variable (h : Good n a s q N C)
include h

theorem padic_two (hp : p ∣ remaining n q C) : IsUnit (2:ℤ_[p]) := by
  have ht : 2 ≤ q^C := (show 2 ≤ q by have := h.q_large; omega).trans h.q_le
  simpa only [Nat.cast_ofNat] using h.padic_unit (by decide : 0 < 2) ht hp

theorem padic_q (hp : p ∣ remaining n q C) : IsUnit (q:ℤ_[p]) :=
  h.padic_unit h.q_pos h.q_le hp

theorem padic_double_degree (hp : p ∣ remaining n q C) : IsUnit ((2*N:ℕ):ℤ_[p]) :=
  h.padic_unit (Nat.mul_pos (by decide) h.N_pos) h.double_N_bound hp

theorem padic_sqrt (hp : p ∣ remaining n q C) : IsUnit ((s:ℤ_[p])^4) := by
  have hs : s ≤ q := by rw [h.q_eq]; exact Nat.le_self_pow (by decide) _
  exact (h.padic_unit (by have := h.s_large; omega : 0 < s) (hs.trans h.q_le) hp).pow 4

theorem padic_q_power (hp : p ∣ remaining n q C) {j : ℕ} (hj : 0 < j) (hj' : j ≤ C) :
    IsUnit ((q:ℤ_[p])^j - 1) := by
  apply isUnit_of_map_unit (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  rw [map_sub, map_pow, map_natCast, map_one]
  exact h.q_power_unit_at (ZMod.castHom hp (ZMod p)) hj hj'

theorem padic_root_power (he : 0 < e) (hd : p^e ∣ remaining n q C) {u : ℤ_[p]ˣ}
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4) {j : ℕ}
    (hj : 0 < j) (hj' : j ≤ C) :
    IsUnit (u.val^(2*j) - 1) := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have hr : (PadicInt.toZMod u.val)^2 = (q:ZMod p) := by
    rw [root_residue he hu, ← Nat.cast_pow, ← Nat.cast_pow, h.sqrt_sq]
  apply isUnit_of_map_unit (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  rw [map_sub, map_pow, map_one, pow_mul, hr]
  exact h.q_power_unit_at (ZMod.castHom hp (ZMod p)) hj hj'

theorem padic_root_difference (he : 0 < e) (hd : p^e ∣ remaining n q C) {u : ℤ_[p]ˣ}
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4) :
    IsUnit (u.val - (u⁻¹).val) := by
  suffices h' : IsUnit (u.val * (u.val - (u⁻¹).val)) from (IsUnit.mul_iff.mp h').2
  rw [mul_sub, Units.mul_inv, ← sq]
  exact h.padic_root_power he hd hu (by decide : 0 < 1) (by have := h.c_min; omega)

/-- The second level-raising factor is invertible already over the integers. -/
theorem second_factor_unit (he : 0 < e) (hd : p^e ∣ remaining n q C) {u : ℤ_[p]ˣ}
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4) :
    IsUnit ((q:ℤ_[p]) - (u⁻¹).val^2) := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have hr : (PadicInt.toZMod u.val)^2 = (q:ZMod p) := by
    rw [root_residue he hu, ← Nat.cast_pow, ← Nat.cast_pow, h.sqrt_sq]
  suffices h' : IsUnit (((q:ℤ_[p]) - (u⁻¹).val^2) * u.val^2) from (IsUnit.mul_iff.mp h').1
  rw [sub_mul, ← mul_pow, Units.inv_mul, one_pow]
  apply isUnit_of_map_unit (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  rw [map_sub, map_mul, map_natCast, map_pow, hr, map_one, ← sq]
  exact h.q_power_unit_at (ZMod.castHom hp (ZMod p)) (by decide) (by have := h.c_min; omega)

/-- Extra precision for the first factor forces the same precision in qᴺ − 1. -/
theorem first_factor_dvd {u : ℤ_[p]ˣ} (hn : u^N = 1)
    (hd : (p:ℤ_[p])^e ∣ (q:ℤ_[p]) - u.val^2) : p^e ∣ q^N - 1 := by
  have hx := hd.trans (sub_dvd_pow_sub_pow _ _ N)
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, hn, Units.val_one,
    one_pow, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    map_pow, map_natCast, map_one, sub_eq_zero] at hx
  exact (BinaryKummer.Lift.pow_cast_one_iff _ h.q_pos _).mp hx

theorem old_nondiv (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hhi : ¬p^(e+1) ∣ q^N-1) {u : ℤ_[p]ˣ} (hn : u^N = 1)
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4) :
    ¬(p:ℤ_[p])^(e+1) ∣ (q:ℤ_[p])^2 + 1 - eigen (q:ℤ_[p]) u 1 := by
  rw [eigen, Nat.mul_one, Old.raising_factor, (h.second_factor_unit he hd hu).dvd_mul_right]
  exact fun hdiv => hhi (h.first_factor_dvd hn hdiv)

/-- The level-raising scalar has exactly the full retained valuation. -/
theorem old_exact (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hhi : ¬p^(e+1) ∣ q^N-1) {u : ℤ_[p]ˣ} (hn : u^N = 1)
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4) :
    PadicInt.valuation ((q:ℤ_[p])^2 + 1 - eigen (q:ℤ_[p]) u 1) = e := by
  have h₁ := h.old_nondiv he hd hhi hn hu
  have h₀ := h.old_scalar hu
  have hne : (q:ℤ_[p])^2 + 1 - eigen (q:ℤ_[p]) u 1 ≠ 0 :=
    fun hz => h₁ (by rw [hz]; exact dvd_zero _)
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ hne] at h₀ h₁
  exact Nat.le_antisymm (Nat.le_of_not_lt h₁) h₀

theorem old_exact_at (ℓ : (remaining n q C).primeFactors)
    [Fact (ℓ:ℕ).Prime] {u : ℤ_[(ℓ:ℕ)]ˣ} (hn : u^N = 1)
    (hu : PadicInt.toZModPow ((remaining n q C).factorization (ℓ:ℕ)) u.val =
      (s : ZMod (CRT.modN ℓ))^4) :
    PadicInt.valuation ((q:ℤ_[(ℓ:ℕ)])^2 + 1 - eigen (q:ℤ_[(ℓ:ℕ)]) u 1) =
      (remaining n q C).factorization (ℓ:ℕ) :=
  h.old_exact (CRT.exp_pos ℓ) (Nat.ordProj_dvd _ _) (h.prime_power ℓ).2 hn hu

/-- The old scalar itself generates the full kernel of reduction. -/
theorem old_kernel (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hhi : ¬p^(e+1) ∣ q^N-1) {u : ℤ_[p]ˣ} (hn : u^N = 1)
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4) :
    RingHom.ker (PadicInt.toZModPow e : ℤ_[p] →+* ZMod (p^e)) =
      Ideal.span {(q:ℤ_[p])^2 + 1 - eigen (q:ℤ_[p]) u 1} := by
  have hne : (q:ℤ_[p])^2 + 1 - eigen (q:ℤ_[p]) u 1 ≠ 0 :=
    fun hz => h.old_nondiv he hd hhi hn hu (by rw [hz]; exact dvd_zero _)
  have hcoeff := PadicInt.unitCoeff_spec hne
  rw [h.old_exact he hd hhi hn hu] at hcoeff
  rw [PadicInt.ker_toZModPow, hcoeff,
    Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff hne).isUnit]

open scoped BinaryHecke.LocalParameters

/-- Scalar inputs of the old-line argument in the actual coefficient rings. -/
theorem local_old (he : 0 < e) (hd : p^e ∣ remaining n q C) {u : ℤ_[p]ˣ}
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4) :
    IsUnit (2:ℤ_[p]) ∧
    Function.Surjective (algebraMap ℤ_[p] (ZMod (p^e))) ∧
    algebraMap ℤ_[p] (ZMod (p^e)) (u.val^2) = algebraMap ℤ_[p] (ZMod (p^e)) q ∧
    IsUnit (algebraMap ℤ_[p] (ZMod (p^e)) q - 1) ∧
    IsUnit ((algebraMap ℤ_[p] (ZMod (p^e)) q)^5 - 1) := by
  have hp := (dvd_pow_self p he.ne').trans hd
  refine ⟨h.padic_two hp, LocalParameters.power_surjective p e, ?_, ?_, ?_⟩
  · rw [LocalParameters.power_eq, map_pow, map_natCast, hu,
      ← Nat.cast_pow, ← Nat.cast_pow, h.sqrt_sq]
  · rw [map_natCast]
    simpa only [pow_one] using
      h.q_power_unit_at (ZMod.castHom hd (ZMod (p^e))) (by decide : 0 < 1)
        (by have := h.c_min; omega)
  · rw [map_natCast]
    exact h.q_power_unit_at (ZMod.castHom hd (ZMod (p^e))) (by decide) h.c_min

/-- The image of q as a unit at the retained prime power. -/
noncomputable def local_q (h : Good n a s q N C) (hd : p^e ∣ remaining n q C) :
    (ZMod (p^e))ˣ :=
  (h.small_unit_at (ZMod.castHom hd (ZMod (p^e))) h.q_pos h.q_le).unit

omit [Fact p.Prime] in
theorem local_q_val (hd : p^e ∣ remaining n q C) :
    (h.local_q hd).val = (q : ZMod (p^e)) := rfl

theorem local_q_order (he : 0 < e) (hd : p^e ∣ remaining n q C) :
    4 < orderOf (LocalParameters.red p he (h.local_q hd).val) := by
  rw [h.local_q_val, map_natCast]
  exact lt_trans (by have := h.c_min; omega : 4 < C)
    (h.q_order (Fact.out : p.Prime) ((dvd_pow_self p he.ne').trans hd))

end Good
end BinaryHecke.Parameters
