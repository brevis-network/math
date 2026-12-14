import BinaryHecke.Parameters
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The dihedral root of unity and the two degree-two eigenvalues

A simple Hensel lift is used at each retained prime. The elementary
difference-of-powers identity upgrades the residue-field congruence to
the entire precision of the retained prime power.
-/

namespace BinaryHecke.Parameters

open Polynomial Finset

section Padic

variable {p e N : ℕ} [Fact p.Prime]

/-- Congruence at positive precision implies agreement in the residue field. -/
theorem toZMod_zero_of_pow (he : 0 < e) {x : ℤ_[p]} (h : PadicInt.toZModPow e x = 0) :
    PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  exact (dvd_pow_self _ he.ne').trans h

theorem norm_small_of_pow (he : 0 < e) {x : ℤ_[p]} (h : PadicInt.toZModPow e x = 0) :
    ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  rw [PadicInt.norm_lt_one_iff_dvd]
  exact (dvd_pow_self _ he.ne').trans h

private theorem power_cancel (x y : ℤ_[p]) (hy : IsUnit y)
    (hN : IsUnit (N : ℤ_[p])) (heq : ‖x-y‖ < 1)
    (hp : PadicInt.toZModPow e (x^N) = PadicInt.toZModPow e (y^N)) :
    PadicInt.toZModPow e x = PadicInt.toZModPow e y := by
  let S := ∑ i ∈ range N, x^i*y^(N-1-i)
  have hmod : PadicInt.toZMod x = PadicInt.toZMod y := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    exact (PadicInt.norm_lt_one_iff_dvd _).mp heq
  have hsum : PadicInt.toZMod S = (N : ZMod p) * PadicInt.toZMod y ^ (N-1) := by
    unfold S
    rw [map_sum]
    calc
      _ = ∑ _i ∈ range N, PadicInt.toZMod y ^ (N-1) := by
        refine sum_congr rfl fun i hi => ?_
        have hle : i ≤ N-1 := by rw [mem_range] at hi; omega
        rw [map_mul, map_pow, map_pow, hmod, ← pow_add, Nat.add_sub_of_le hle]
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hunit : IsUnit S := by
    apply isUnit_of_map_unit PadicInt.toZMod
    rw [hsum, ← map_natCast (PadicInt.toZMod : ℤ_[p] →+* ZMod p)]
    exact (hN.map _).mul ((hy.map _).pow _)
  apply (hunit.map (PadicInt.toZModPow e)).mul_left_cancel
  rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← map_mul]
  unfold S
  rw [geom_sum₂_mul, map_sub, hp, sub_self]

/-- A simple N-th root at precision e lifts uniquely to the p-adic integers,
preserving its full precision rather than just its residue modulo p. -/
theorem lift_unique (he : 0 < e) (x : ℤ_[p]) (hx : IsUnit x)
    (hN : IsUnit (N : ℤ_[p])) (hp : PadicInt.toZModPow e (x^N) = 1) :
    ∃! u : ℤ_[p], u^N = 1 ∧ PadicInt.toZModPow e u = PadicInt.toZModPow e x := by
  let f := (X^N - 1 : Polynomial ℤ_[p])
  have feval (t : ℤ_[p]) : aeval t f = t^N-1 := by simp [f]
  have hder : ‖aeval x (derivative f)‖ = 1 := by
    rw [← PadicInt.isUnit_iff]
    simp only [f, derivative_sub, derivative_X_pow, derivative_one, sub_zero,
      map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self_apply]
    exact hN.mul (hx.pow _)
  have hnorm : ‖aeval x f‖ < ‖aeval x (derivative f)‖ ^ 2 := by
    rw [hder, one_pow, feval]
    exact norm_small_of_pow he (by rw [map_sub, hp, map_one, sub_self])
  obtain ⟨u, hu, hdist, _, huniq⟩ := hensels_lemma hnorm
  rw [feval, sub_eq_zero] at hu
  rw [hder] at hdist
  refine ⟨u, ⟨hu, power_cancel u x hx hN hdist (by rw [hu, hp, map_one])⟩, ?_⟩
  intro y h
  apply huniq y
  · rw [feval, h.1, sub_self]
  · rw [hder]
    exact norm_small_of_pow he (by rw [map_sub, h.2, sub_self])

end Padic

section Eigenvalues

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Unnormalized degree-two spherical value for a translation of ±2j. -/
def eigen (Q : R) (u : Rˣ) (j : ℕ) : R := Q * (u.val^(2*j) + (u⁻¹).val^(2*j))

theorem map_eigen (φ : R →+* S) (Q : R) (u : Rˣ) (j : ℕ) :
    φ (eigen Q u j) = eigen (φ Q) (Units.map φ.toMonoidHom u) j := by
  simp only [eigen, map_mul, map_add, map_pow, ← map_inv, Units.coe_map]
  rfl

theorem eigen_one {Q : R} {u : Rˣ} (hu : u.val^2 = Q) :
    eigen Q u 1 = Q^2 + 1 := by
  subst Q
  rw [eigen, Nat.mul_one, mul_add, ← mul_pow u.val (u⁻¹).val 2, Units.mul_inv, one_pow, ← sq]

theorem eigen_difference_factor (Q : R) (u : Rˣ) :
    (eigen Q u 2-eigen Q u 3)*u.val^6 = -Q*(u.val^2-1)*(u.val^10-1) := by
  calc
    _ = Q*(u.val^10 + u.val^2*(u.val*(u⁻¹).val)^4 - u.val^12 -
        (u.val*(u⁻¹).val)^6) := by unfold eigen; ring
    _ = _ := by rw [Units.mul_inv]; ring

theorem eigen_difference_unit {Q : R} {u : Rˣ} (hu : u.val^2 = Q)
    (hq : IsUnit Q) (h1 : IsUnit (Q^1-1)) (h5 : IsUnit (Q^5-1)) :
    IsUnit (eigen Q u 2 - eigen Q u 3) := by
  suffices h : IsUnit ((eigen Q u 2-eigen Q u 3)*u.val^6) from (IsUnit.mul_iff.mp h).1
  rw [eigen_difference_factor, show u.val^10 = (u.val^2)^5 by rw [← pow_mul], hu]
  rw [pow_one] at h1
  exact (hq.neg.mul h1).mul h5

end Eigenvalues

section Choice

variable {n a s q N C p e : ℕ} [Fact p.Prime]

namespace Good

variable (h : Good n a s q N C)
include h

theorem padic_unit {t : ℕ} (ht : 0 < t) (ht' : t ≤ q^C) (hp : p ∣ remaining n q C) :
    IsUnit (t : ℤ_[p]) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
    (Nat.Coprime.of_dvd_left hp (h.small_coprime ht ht').symm))

/-- At each retained prime there is exactly one N-th root of unity
congruent to s⁴ modulo p^e. -/
theorem padic_root (he : 0 < e) (hd : p^e ∣ remaining n q C) :
    ∃! u : ℤ_[p]ˣ, u^N = 1 ∧ PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4 := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have hs : s ≤ q := by rw [h.q_eq]; exact Nat.le_self_pow (by decide) _
  have hs' : 0 < s := by have := h.s_large; omega
  have hN := h.padic_unit h.N_pos h.N_bound hp
  have hu := (h.padic_unit hs' (hs.trans h.q_le) hp).pow 4
  have hmod : PadicInt.toZModPow e (((s:ℤ_[p])^4) ^ N) = 1 := by
    simpa only [map_pow, map_natCast, map_one] using
      congrArg (ZMod.castHom hd (ZMod (p^e))) h.sqrt_period
  obtain ⟨x, ⟨hx, hx'⟩, hunique⟩ := lift_unique he _ hu hN hmod
  have hux : IsUnit x := IsUnit.of_mul_eq_one (x^(N-1)) (by
    rw [← pow_succ', Nat.sub_add_cancel h.N_pos, hx])
  rw [map_pow, map_natCast] at hx'
  refine ⟨hux.unit, ⟨?_, by rw [hux.unit_spec, hx']⟩, ?_⟩
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, hux.unit_spec, hx]
  · intro y hy
    apply Units.ext
    rw [hux.unit_spec]
    exact hunique y.val ⟨by rw [← Units.val_pow_eq_pow_val, hy.1, Units.val_one],
      by rw [hy.2, map_pow, map_natCast]⟩

theorem root_square_at {R : Type*} [CommRing R] {u : Rˣ}
    (hu : u.val = (s:R)^4) : u.val^2 = (q:R) := by
  rw [hu, ← Nat.cast_pow, ← Nat.cast_pow, h.sqrt_sq]

theorem old_congruence {u : ℤ_[p]ˣ}
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4) :
    PadicInt.toZModPow e (eigen (q:ℤ_[p]) u 1) = (q : ZMod (p^e))^2+1 := by
  rw [map_eigen, map_natCast]
  exact eigen_one (h.root_square_at hu)

/-- The old-line scalar vanishes at the entire local precision. -/
theorem old_scalar {u : ℤ_[p]ˣ}
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4) :
    (p : ℤ_[p])^e ∣ (q:ℤ_[p])^2+1-eigen (q:ℤ_[p]) u 1 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, h.old_congruence hu, map_add, map_pow, map_one, map_natCast, sub_self]

theorem kill_unit_mod {R : Type*} [CommRing R] (φ : ZMod (remaining n q C) →+* R)
    {u : Rˣ} (hu : u.val = (s:R)^4) :
    IsUnit (eigen (q:R) u 2 - eigen (q:R) u 3) :=
  eigen_difference_unit (h.root_square_at hu) (h.small_unit_at φ h.q_pos h.q_le)
    (h.q_power_unit_at φ (by decide) (by have := h.c_min; omega))
    (h.q_power_unit_at φ (by decide) h.c_min)

/-- The degree-two difference is invertible on this lifted eigensystem. -/
theorem kill_unit (he : 0 < e) (hd : p^e ∣ remaining n q C) {u : ℤ_[p]ˣ}
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4) :
    IsUnit (eigen (q:ℤ_[p]) u 2 - eigen (q:ℤ_[p]) u 3) := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have hu' : PadicInt.toZMod u.val = (s : ZMod p)^4 := by
    rw [← map_natCast (PadicInt.toZMod : ℤ_[p] →+* ZMod p), ← map_pow, ← sub_eq_zero, ← map_sub]
    exact toZMod_zero_of_pow he (by rw [map_sub, hu, map_pow, map_natCast, sub_self])
  apply isUnit_of_map_unit (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  rw [map_sub, map_eigen, map_eigen, map_natCast]
  exact h.kill_unit_mod (ZMod.castHom hp (ZMod p)) hu'

end Good

end Choice
end BinaryHecke.Parameters
