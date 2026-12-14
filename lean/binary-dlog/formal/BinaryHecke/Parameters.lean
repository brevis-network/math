import BinaryKummer.Cofactor
import BinaryHecke.CRTBasic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic parameters for the dihedral Hecke construction

The chosen size and congruence conditions are elementary. They supply
an integer in the Hasse interval but do not assert the existence or
cyclicity of an elliptic curve with that cardinality.
-/

namespace BinaryHecke.Parameters

open BinaryKummer.Cofactor

/-- The cofactor kept after removing all primes up to q^C. -/
def remaining (n q C : ℕ) : ℕ := stripped (2^n-1) (q^C).factorial n

/-- Exclude both signs of the traces induced from the quadratic subfield. -/
def Avoid (s q N : ℕ) : Prop :=
  ∀ u : ℤ, |u| ≤ 2*(s:ℤ)^2 →
    (q:ℤ)+1-(N:ℤ) ≠ u^2-2*(s:ℤ)^4 ∧ (q:ℤ)+1-(N:ℤ) ≠ -(u^2-2*(s:ℤ)^4)

/-- Sizes needed by the scalar calculations. -/
structure Good (n a s q N C : ℕ) : Prop where
  hn : 2 ≤ n
  s_eq : s = 2^a
  lower : 256*(16*n)^2 ≤ s
  upper : s ≤ 2*(256*(16*n)^2)
  q_eq : q = s^8
  N_eq : N = 2*n
  c_min : 5 ≤ C

variable {n a s q N C : ℕ}

private theorem large_s (hn : 2 ≤ n) (hs : 256*(16*n)^2 ≤ s) :
    16*n ≤ s ∧ 96 ≤ s := by
  have ht : 16*n ≤ (16*n)^2 := Nat.le_self_pow (by decide) _
  omega

/-- The number of candidate group orders exceeds the number of forbidden
traces. The argument also covers both signs and negative u. -/
private theorem avoid_count (s q : ℕ) (M : Fin (4*s^2+3) → ℕ)
    (hM : Function.Injective M) : ∃ i, Avoid s q (M i) := by
  let W := Fin (2*s^2+1) × Bool
  let trace : W → ℤ := fun v =>
    let t := ((v.1.val:ℤ)^2 - 2*(s:ℤ)^4)
    if v.2 then t else -t
  by_contra! h
  have hex (i : Fin (4*s^2+3)) : ∃ v : W, (q:ℤ)+1-(M i:ℤ) = trace v := by
    have hh := h i
    unfold Avoid at hh
    push Not at hh
    obtain ⟨u, hu, hu'⟩ := hh
    have hsize : u.natAbs ≤ 2*s^2 := by
      rw [← Int.natCast_natAbs] at hu
      exact_mod_cast hu
    let j : Fin (2*s^2+1) := ⟨u.natAbs, by omega⟩
    by_cases eq : (q:ℤ)+1-(M i:ℤ) = u^2 - 2*(s:ℤ)^4
    · exact ⟨(j,true), by simpa [trace,j,Int.natAbs_sq] using eq⟩
    · exact ⟨(j,false), by simpa [trace,j,Int.natAbs_sq] using hu' eq⟩
  choose v hv using hex
  have hcard : Fintype.card W < Fintype.card (Fin (4*s^2+3)) := by
    simp only [W, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt v hcard
  have ht := (hv i).trans ((congrArg trace he).trans (hv j).symm)
  exact hij (hM (by omega))

/-- A group order in the Hasse interval divisible by (2n)² and avoiding
the traces induced from the quadratic subfield. This order is independent
of the order 2n of the selected point. -/
theorem choose_interval (hn : 2 ≤ n) (hs : 256*(16*n)^2 ≤ s) (hqs : q = s^8) :
    ∃ H : ℕ, (2*n)^2 ∣ H ∧ 0 < H ∧ H ≤ 4*q ∧
      (q+1 ≤ H ∧ H ≤ q+1 + 2*s^4) ∧ Avoid s q H := by
  let w := (2*n)^2
  have hw₀ : 0 < w := Nat.pow_pos (by omega)
  have hw : 8*w ≤ s := by unfold w; nlinarith
  let M : Fin (4*s^2+3) → ℕ := fun i => w*(q/w+1+i.val)
  have hM : Function.Injective M := by
    intro i j h
    have he := Nat.mul_left_cancel hw₀ h
    exact Fin.ext (by omega)
  obtain ⟨i,hi⟩ := avoid_count s q M hM
  have h := Nat.lt_mul_div_succ q hw₀
  have h' := Nat.mul_div_le q w
  have hN : q+1 ≤ M i ∧ M i ≤ q+w*(1+i.val) := by
    unfold M
    rw [Nat.mul_add, Nat.mul_one] at h
    rw [Nat.mul_add w 1, Nat.mul_one, Nat.mul_add w (q/w+1), Nat.mul_add w (q/w), Nat.mul_one]
    omega
  have hs₀ := (large_s hn hs).2
  have hsq : s ≤ s^2 := Nat.le_self_pow (by decide) _
  have hb : w*(1+i.val) ≤ s^4 := by
    calc
      _ ≤ w*(8*s^2) := Nat.mul_le_mul_left _ (by omega)
      _ = 8*w*s^2 := by ring
      _ ≤ s*s^2 := Nat.mul_le_mul_right _ hw
      _ = s^3 := by ring
      _ ≤ s^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hh : s^4 ≤ q := by rw [hqs]; exact Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨M i, Nat.dvd_mul_right _ _, by omega, by omega, ⟨hN.1, by omega⟩, hi⟩

/-- Choose the least power of two above or equal to the threshold. -/
theorem exists_good (hn : 2 ≤ n) (hC : 5 ≤ C) :
    ∃ a s q, Good n a s q (2*n) C ∧ a = Nat.clog 2 (256*(16*n)^2) := by
  let t := 256*(16*n)^2
  let a := Nat.clog 2 t
  let s := 2^a
  let q := s^8
  have ht : 1 < t := by
    have ht' : 16*n ≤ (16*n)^2 := Nat.le_self_pow (by decide) _
    unfold t
    omega
  have ha : 0 < a := Nat.clog_pos (by decide) ht
  have hlow : t ≤ s := Nat.le_pow_clog (by decide) t
  have hup : s ≤ 2*t := by
    have hh : 2^a.pred < t := Nat.pow_pred_clog_lt_self (by decide) ht
    unfold s
    rw [← Nat.succ_pred_eq_of_pos ha, pow_succ']
    exact Nat.mul_le_mul_left _ hh.le
  exact ⟨a, s, q, ⟨hn, rfl, hlow, hup, rfl, rfl, hC⟩, rfl⟩

namespace Good

variable (h : Good n a s q N C)
include h

theorem s_large : 96 ≤ s := (large_s h.hn h.lower).2

theorem q_large : 96 ≤ q := by
  rw [h.q_eq]
  exact h.s_large.trans (Nat.le_self_pow (by decide) _)

theorem a_pos : 0 < a := by
  have ht := h.s_large
  rw [h.s_eq] at ht
  by_contra! ha
  rw [Nat.eq_zero_of_le_zero ha, pow_zero] at ht
  omega

theorem q_power : q = 2^(a*8) := by rw [h.q_eq, h.s_eq, pow_mul]

theorem q_bound : q ≤ (2*(256*16^2))^8 * n^16 := by
  rw [h.q_eq]
  calc
    _ ≤ (2*(256*(16*n)^2))^8 := Nat.pow_le_pow_left h.upper _
    _ = _ := by
      rw [show 2*(256*(16*n)^2) = 2*(256*16^2)*n^2 by ring, mul_pow, ← pow_mul]

theorem N_pos : 0 < N := by rw [h.N_eq]; have := h.hn; omega

theorem N_lim : N ≤ 4*q := by
  have ht := (large_s h.hn h.lower).1
  have hsq : s ≤ q := by rw [h.q_eq]; exact Nat.le_self_pow (by decide) _
  rw [h.N_eq]
  omega

theorem N_even : Even N := ⟨n, by rw [h.N_eq, two_mul]⟩

theorem choose_curve_card :
    ∃ H : ℕ, N^2 ∣ H ∧ 0 < H ∧ H ≤ 4*q ∧
      (q+1 ≤ H ∧ H ≤ q+1 + 2*s^4) ∧ Avoid s q H ∧
      Odd ((q:ℤ)+1-(H:ℤ)) := by
  obtain ⟨H, hd, hp, hlim, hi, hav⟩ := choose_interval h.hn h.lower h.q_eq
  have hd' : N^2 ∣ H := by rw [h.N_eq]; exact hd
  have he : Even q := by
    rw [h.q_power]
    exact even_two.pow_of_ne_zero (Nat.mul_pos h.a_pos (show 0 < 8 by decide)).ne'
  have heH := (h.N_even.two_dvd.trans (dvd_pow_self N (show (2:ℕ) ≠ 0 by decide))).trans hd'
  obtain ⟨x,hx⟩ := he
  obtain ⟨y,hy⟩ := heH
  exact ⟨H,hd',hp,hlim,hi,hav,(x:ℤ)-y,by omega⟩

theorem half_dvd : n ∣ N/2 := by
  rw [h.N_eq, Nat.mul_div_cancel_left _ (by decide)]

theorem degree_dvd : 2*n ∣ N := h.N_eq.symm.dvd

theorem quotient_odd : Odd (N/(2*n)) := by
  have hn := h.hn
  rw [h.N_eq, Nat.div_self (by omega)]
  exact odd_one

end Good

namespace Good

variable (h : Good n a s q N C)
include h

theorem M_pos : 0 < 2^n - 1 :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (show (1 : ℕ) < 2 by decide) (by have := h.hn; omega))

omit h in
theorem M_lt (n : ℕ) : 2^n - 1 < 2^n := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)

theorem remaining_pos : 0 < remaining n q C :=
  stripped_pos h.M_pos _ _

omit h in
theorem remaining_dvd (n q C : ℕ) : remaining n q C ∣ 2^n-1 :=
  stripped_dvd _ _ _

theorem strip_disjoint :
    Nat.Coprime ((2^n-1) / remaining n q C) (remaining n q C) :=
  stripped_disjoint h.M_pos (M_lt n) _

/-- Prime divisors removed from 2^n−1 are in the allowed trial range. -/
theorem small_prime {ℓ : ℕ} (hp : ℓ.Prime) (hl : ℓ ∣ (2^n-1) / remaining n q C) :
    ℓ ≤ q^C :=
  hp.dvd_factorial.mp (removed_prime h.M_pos hp hl)

/-- Every prime divisor still present is larger than the cut-off. -/
theorem retained_large {ℓ : ℕ} (hp : ℓ.Prime) (hl : ℓ ∣ remaining n q C) :
    q^C < ℓ :=
  lt_of_not_ge fun hle => retained_prime h.M_pos (M_lt n) hp hl (hp.dvd_factorial.mpr hle)

theorem small_coprime {t : ℕ} (ht : 0 < t) (hu : t ≤ q^C) :
    Nat.Coprime t (remaining n q C) :=
  Nat.Coprime.of_dvd_left (Nat.dvd_factorial ht hu)
    (stripped_coprime h.M_pos (M_lt n) (q^C).factorial).symm

theorem small_unit {t : ℕ} (ht : 0 < t) (hu : t ≤ q^C) :
    IsUnit (t : ZMod (remaining n q C)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr (h.small_coprime ht hu)

theorem small_unit_at {R : Type*} [CommRing R] (φ : ZMod (remaining n q C) →+* R)
    {t : ℕ} (ht : 0 < t) (hu : t ≤ q^C) : IsUnit (t : R) := by
  rw [← map_natCast φ]
  exact (h.small_unit ht hu).map φ

theorem q_pos : 0 < q := lt_of_lt_of_le (by decide : 0 < 96) h.q_large

theorem q_le : q ≤ q^C := Nat.le_self_pow (by have := h.c_min; omega) _

theorem q_unit : IsUnit (q : ZMod (remaining n q C)) := h.small_unit h.q_pos h.q_le

theorem q_power_unit {j : ℕ} (hj : 0 < j) (hj' : j ≤ C) :
    IsUnit ((q : ZMod (remaining n q C))^j - 1) := by
  have hp : 0 < q^j - 1 := Nat.sub_pos_of_lt
    (one_lt_pow₀ (by have := h.q_large; omega : 1 < q) hj.ne')
  have hle : q^j - 1 ≤ q^C := (Nat.sub_le _ _).trans (Nat.pow_le_pow_right h.q_pos hj')
  have hv := h.small_unit hp hle
  rwa [Nat.cast_sub (Nat.one_le_pow _ _ h.q_pos), Nat.cast_one, Nat.cast_pow] at hv

theorem q_power_unit_at {R : Type*} [CommRing R] (φ : ZMod (remaining n q C) →+* R)
    {j : ℕ} (hj : 0 < j) (hj' : j ≤ C) : IsUnit ((q : R)^j-1) := by
  simpa only [map_sub, map_pow, map_natCast, map_one] using (h.q_power_unit hj hj').map φ

theorem q_order {ℓ : ℕ} (hp : ℓ.Prime) (hl : ℓ ∣ remaining n q C) :
    C < orderOf (q : ZMod ℓ) := by
  let _ : Fact ℓ.Prime := ⟨hp⟩
  let φ := ZMod.castHom hl (ZMod ℓ)
  have hu : IsUnit (q : ZMod ℓ) := h.small_unit_at φ h.q_pos h.q_le
  have ho := orderOf_pos_iff.mpr hu.isOfFinOrder
  by_contra! hs
  exact (h.q_power_unit_at φ ho hs).ne_zero (sub_eq_zero.mpr (pow_orderOf_eq_one _))

theorem index_bound : a*8*N ≤ q^C := by
  have ha : a ≤ q := by
    rw [h.q_eq]
    exact le_trans (by rw [h.s_eq]; exact Nat.lt_two_pow_self.le : a ≤ s)
      (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ q*8*(4*q) := Nat.mul_le_mul (Nat.mul_le_mul_right _ ha) h.N_lim
    _ = 32*q^2 := by ring
    _ ≤ q*q^2 := Nat.mul_le_mul_right _ (by have := h.q_large; omega : 32 ≤ q)
    _ = q^3 := by ring
    _ ≤ q^C := Nat.pow_le_pow_right h.q_pos (by have := h.c_min; omega)

theorem N_bound : N ≤ q^C :=
  le_trans (Nat.le_mul_of_pos_left N (Nat.mul_pos h.a_pos (show 0 < 8 by decide))) h.index_bound

theorem N_unit : IsUnit (N : ZMod (remaining n q C)) :=
  h.small_unit h.N_pos h.N_bound

theorem double_N_bound : 2*N ≤ q^C :=
  le_trans (Nat.mul_le_mul_right _ (by have := h.a_pos; omega : 2 ≤ a*8)) h.index_bound

theorem quadratic_card_bound : (q+1)^2 ≤ q^C := by
  have hq := h.q_large
  calc
    _ ≤ 4*q^2 := by nlinarith
    _ ≤ q*q^2 := Nat.mul_le_mul_right _ (by omega)
    _ = q^3 := by ring
    _ ≤ q^C := Nat.pow_le_pow_right h.q_pos (by have := h.c_min; omega)

/-- A direct bit bound for the factorial-power input of the stripping gcd. -/
theorem strip_bits :
    (q^C).factorial^n ≤ 2^(a*8*C*(q^C*n)) := by
  calc
    _ ≤ ((q^C)^(q^C))^n := Nat.pow_le_pow_left (Nat.factorial_le_pow _) _
    _ = (q^C)^(q^C*n) := (pow_mul _ _ _).symm
    _ = _ := by
      rw [pow_mul 2 (a*8*C), pow_mul 2 (a*8), ← h.q_power]

end Good

namespace Good

variable (h : Good n a s q N C)
include h

theorem binary_degree_dvd : n ∣ a*8*N :=
  dvd_mul_of_dvd_right ((Nat.dvd_mul_left n 2).trans h.degree_dvd) _

theorem half_order_dvd : remaining n q C ∣ q^(N/2) - 1 := by
  conv_rhs => rw [h.q_power, ← pow_mul]
  exact (remaining_dvd n q C).trans
    (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_of_dvd_right h.half_dvd _))

theorem group_dvd : 2^n-1 ∣ q^N - 1 := by
  rw [h.q_power, ← pow_mul]
  exact Nat.pow_sub_one_dvd_pow_sub_one 2 h.binary_degree_dvd

theorem full_order_dvd : remaining n q C ∣ q^N - 1 :=
  (remaining_dvd _ _ _).trans h.group_dvd

theorem full_order_pos : 0 < q^N-1 :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by have := h.q_large; omega : 1 < q) h.N_pos.ne')

theorem half_order : (q : ZMod (remaining n q C)) ^ (N/2) = 1 :=
  (BinaryKummer.Lift.pow_cast_one_iff _ h.q_pos _).mpr h.half_order_dvd

theorem sqrt_sq : (s^4)^2 = q := by rw [← pow_mul, h.q_eq]

theorem sqrt_period : (s^4 : ZMod (remaining n q C)) ^ N = 1 := by
  have hs : (s^4 : ZMod (remaining n q C))^2 = q := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, h.sqrt_sq]
  have e := congrArg (fun t : ZMod (remaining n q C) => t^(N/2)) hs
  rwa [← pow_mul, Nat.mul_div_cancel' h.N_even.two_dvd, h.half_order] at e

/-- A subfield and the ambient field have the same valuations at all
retained primes. The geometric sum modulo the retained part is exactly
the ratio of their binary degrees. -/
theorem index_unit :
    Nat.Coprime ((q^N-1)/(2^n-1)) (remaining n q C) := by
  have hr : 0 < a*8*N/n := Nat.div_pos
    (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos h.a_pos (show 0 < 8 by decide)) h.N_pos)
      h.binary_degree_dvd) (by have := h.hn; omega)
  have hc := h.small_coprime hr ((Nat.div_le_self _ _).trans h.index_bound)
  have hy : 2 ≤ 2^n := by have := h.M_pos; omega
  have hi := index_congr hy (remaining_dvd n q C) (a*8*N/n)
  rw [← pow_mul, Nat.mul_div_cancel' h.binary_degree_dvd, pow_mul 2 (a*8) N,
    ← h.q_power] at hi
  rw [Nat.coprime_iff_gcd_eq_one, hi.gcd_eq, hc.gcd_eq_one]

theorem index_remaining :
    Nat.Coprime ((q^N-1)/remaining n q C) (remaining n q C) :=
  index_disjoint h.group_dvd (remaining_dvd n q C) h.index_unit h.strip_disjoint

/-- Equality of ℓ-adic orders, with the multiplicities expressed by
`Nat.factorization`. -/
theorem valuation {ℓ : ℕ} (hp : ℓ.Prime) (hl : ℓ ∣ remaining n q C) :
    (q^N-1).factorization ℓ = (remaining n q C).factorization ℓ := by
  have hn : ¬ ℓ ∣ (q^N-1) / remaining n q C :=
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hl h.index_remaining.symm)
  have hd : 0 < (q^N-1) / remaining n q C :=
    Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd h.full_order_dvd) h.full_order_pos
  have hf := Nat.factorization_mul hd.ne' h.remaining_pos.ne'
  rw [Nat.div_mul_cancel h.full_order_dvd] at hf
  rw [hf, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, zero_add]

theorem prime_power (p : (remaining n q C).primeFactors) :
    CRT.modN p ∣ q^N-1 ∧ ¬ (p:ℕ)^((remaining n q C).factorization (p:ℕ) + 1) ∣ q^N-1 := by
  have hv := h.valuation (CRT.prime p) (Nat.dvd_of_mem_primeFactors p.property)
  refine ⟨(Nat.ordProj_dvd _ _).trans h.full_order_dvd, ?_⟩
  rw [(CRT.prime p).pow_dvd_iff_le_factorization h.full_order_pos.ne', hv]
  exact Nat.not_succ_le_self _

theorem sqrt_period_local (p : (remaining n q C).primeFactors) :
    (s^4 : ZMod (CRT.modN p))^N = 1 := by
  simpa only [map_pow, map_natCast, map_one] using congrArg (CRT.red p) h.sqrt_period

theorem q_order_local (p : (remaining n q C).primeFactors) :
    5 < orderOf (q : ZMod (p:ℕ)) :=
  h.c_min.trans_lt (h.q_order (CRT.prime p) (Nat.dvd_of_mem_primeFactors p.property))

end Good
end BinaryHecke.Parameters
