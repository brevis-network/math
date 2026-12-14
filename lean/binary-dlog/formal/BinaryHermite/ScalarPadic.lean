import BinaryHermite.Scalars
import BinaryHecke.ExactScalar

/-!
# Local scalars at the retained primes of the Hermite construction

We lift the square root 2^a to the unique d-th root of unity at each
retained prime. The integral level-raising scalar has valuation exactly
the exponent of that prime in the retained modulus.
-/

namespace BinaryHermite.Scalars

open BinaryHecke BinaryHecke.Parameters

variable {n a q d C p e : ℕ} [Fact p.Prime]

theorem root_residue (he : 0 < e) {u : ℤ_[p]ˣ}
    (hu : PadicInt.toZModPow e u.val = (2 : ZMod (p^e))^a) :
    PadicInt.toZMod u.val = (2 : ZMod p)^a := by
  have hv : PadicInt.toZModPow e (u.val-(2:ℤ_[p])^a) = 0 := by
    rw [map_sub,hu,map_pow,map_ofNat,sub_self]
  simpa only [map_sub,map_pow,map_ofNat,sub_eq_zero] using toZMod_zero_of_pow he hv

variable (s : Scalars n a q d C)
include s

theorem padic_unit {t : ℕ} (ht : 0 < t) (ht' : t ≤ q^C) (hp : p ∣ remaining n q C) :
    IsUnit (t : ℤ_[p]) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
    (Nat.Coprime.of_dvd_left hp (s.small_coprime ht ht').symm))

theorem padic_two (hp : p ∣ remaining n q C) : IsUnit (2:ℤ_[p]) := by
  have ht : 2 ≤ q^C := (show 2 ≤ q by have := s.q_large; omega).trans s.q_le
  simpa only [Nat.cast_ofNat] using s.padic_unit (by decide : 0 < 2) ht hp

theorem padic_q (hp : p ∣ remaining n q C) : IsUnit (q:ℤ_[p]) :=
  s.padic_unit s.q_pos s.q_le hp

theorem padic_double_degree (hp : p ∣ remaining n q C) : IsUnit ((2*d:ℕ):ℤ_[p]) :=
  s.padic_unit (Nat.mul_pos (by decide) s.N_pos) s.double_N_bound hp

theorem padic_sqrt (hp : p ∣ remaining n q C) : IsUnit ((2:ℤ_[p])^a) :=
  (s.padic_two hp).pow _

theorem padic_q_power (hp : p ∣ remaining n q C) {j : ℕ} (hj : 0 < j) (hj' : j ≤ C) :
    IsUnit ((q:ℤ_[p])^j - 1) := by
  apply isUnit_of_map_unit (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  rw [map_sub,map_pow,map_natCast,map_one]
  exact s.q_power_unit_at (ZMod.castHom hp (ZMod p)) hj hj'

theorem padic_root (he : 0 < e) (hd : p^e ∣ remaining n q C) :
    ∃! u : ℤ_[p]ˣ, u^d = 1 ∧ PadicInt.toZModPow e u.val = (2 : ZMod (p^e))^a := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have hN := s.padic_unit s.N_pos s.N_bound hp
  have hmod : PadicInt.toZModPow e (((2:ℤ_[p])^a)^d) = 1 := by
    simpa only [map_pow,map_ofNat,map_one] using
      congrArg (ZMod.castHom hd (ZMod (p^e))) s.sqrt_period
  obtain ⟨x,⟨hx,hx'⟩,hunique⟩ := lift_unique he _ (s.padic_sqrt hp) hN hmod
  have hux : IsUnit x := IsUnit.of_mul_eq_one (x^(d-1)) (by
    rw [← pow_succ',Nat.sub_add_cancel s.N_pos,hx])
  rw [map_pow,map_ofNat] at hx'
  refine ⟨hux.unit,⟨?_,by rw [hux.unit_spec,hx']⟩,?_⟩
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one,hux.unit_spec,hx]
  · intro y hy
    apply Units.ext
    rw [hux.unit_spec]
    exact hunique y.val ⟨by rw [← Units.val_pow_eq_pow_val,hy.1,Units.val_one],
      by rw [hy.2,map_pow,map_ofNat]⟩

theorem root_square_at {R : Type*} [CommRing R] {x : R} (hx : x=(2:R)^a) :
    x^2 = (q:R) := by
  rw [hx]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun u : ℕ => (u:R)) s.sqrt_sq

theorem old_scalar {u : ℤ_[p]ˣ}
    (hu : PadicInt.toZModPow e u.val = (2 : ZMod (p^e))^a) :
    (p : ℤ_[p])^e ∣ (q:ℤ_[p])^2+1-eigen (q:ℤ_[p]) u 1 := by
  have he : PadicInt.toZModPow e (eigen (q:ℤ_[p]) u 1) = (q : ZMod (p^e))^2+1 := by
    rw [map_eigen,map_natCast]
    exact eigen_one (s.root_square_at hu)
  rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
    map_sub,he,map_add,map_pow,map_one,map_natCast,sub_self]

theorem second_factor_unit (he : 0 < e) (hd : p^e ∣ remaining n q C) {u : ℤ_[p]ˣ}
    (hu : PadicInt.toZModPow e u.val = (2 : ZMod (p^e))^a) :
    IsUnit ((q:ℤ_[p]) - (u⁻¹).val^2) := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have hr := s.root_square_at (root_residue he hu)
  suffices IsUnit (((q:ℤ_[p]) - (u⁻¹).val^2)*u.val^2) from (IsUnit.mul_iff.mp this).1
  rw [sub_mul,← mul_pow,Units.inv_mul,one_pow]
  apply isUnit_of_map_unit (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  rw [map_sub,map_mul,map_natCast,map_pow,hr,map_one,← sq]
  exact s.q_power_unit_at (ZMod.castHom hp (ZMod p)) (by decide) (by have := s.c_min; omega)

theorem old_nondiv (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hhi : ¬p^(e+1) ∣ q^d-1) {u : ℤ_[p]ˣ} (hn : u^d=1)
    (hu : PadicInt.toZModPow e u.val = (2 : ZMod (p^e))^a) :
    ¬(p:ℤ_[p])^(e+1) ∣ (q:ℤ_[p])^2+1-eigen (q:ℤ_[p]) u 1 := by
  rw [eigen,Nat.mul_one,Old.raising_factor,(s.second_factor_unit he hd hu).dvd_mul_right]
  intro hdiv
  have hx := hdiv.trans (sub_dvd_pow_sub_pow _ _ d)
  rw [← pow_mul,Nat.mul_comm,pow_mul,← Units.val_pow_eq_pow_val,hn,Units.val_one,
    one_pow,← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,
    map_pow,map_natCast,map_one,sub_eq_zero] at hx
  exact hhi ((BinaryKummer.Lift.pow_cast_one_iff _ s.q_pos _).mp hx)

theorem old_exact (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hhi : ¬p^(e+1) ∣ q^d-1) {u : ℤ_[p]ˣ} (hn : u^d=1)
    (hu : PadicInt.toZModPow e u.val = (2 : ZMod (p^e))^a) :
    PadicInt.valuation ((q:ℤ_[p])^2+1-eigen (q:ℤ_[p]) u 1) = e := by
  have h₁ := s.old_nondiv he hd hhi hn hu
  have h₀ := s.old_scalar hu
  have hne : (q:ℤ_[p])^2+1-eigen (q:ℤ_[p]) u 1 ≠ 0 :=
    fun hz => h₁ (by rw [hz]; exact dvd_zero _)
  rw [← Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ hne] at h₀ h₁
  exact Nat.le_antisymm (Nat.le_of_not_lt h₁) h₀

theorem old_kernel (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hhi : ¬p^(e+1) ∣ q^d-1) {u : ℤ_[p]ˣ} (hn : u^d=1)
    (hu : PadicInt.toZModPow e u.val = (2 : ZMod (p^e))^a) :
    RingHom.ker (PadicInt.toZModPow e : ℤ_[p] →+* ZMod (p^e)) =
      Ideal.span {(q:ℤ_[p])^2+1-eigen (q:ℤ_[p]) u 1} := by
  have hne : (q:ℤ_[p])^2+1-eigen (q:ℤ_[p]) u 1 ≠ 0 :=
    fun hz => s.old_nondiv he hd hhi hn hu (by rw [hz]; exact dvd_zero _)
  have hcoeff := PadicInt.unitCoeff_spec hne
  rw [s.old_exact he hd hhi hn hu] at hcoeff
  rw [PadicInt.ker_toZModPow,hcoeff,
    Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff hne).isUnit]

end BinaryHermite.Scalars
