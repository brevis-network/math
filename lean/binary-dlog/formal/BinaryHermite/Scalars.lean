import BinaryHermite.Parameters
import BinaryHecke.Parameters
import BinaryLog.Trial

/-!
# Scalar arithmetic for the quadratic-size Hermite construction

The assumptions below use only the square binary cardinality q and the
relative degree d=2n. For the Hermite choice r=4Q the square root of q
is 2Q. The retained order is defined by the same gcd construction for
every square binary cardinality. Its prime powers occur with the same
multiplicities in the input and ambient multiplicative groups.
-/

namespace BinaryHermite

open BinaryHecke BinaryHecke.Parameters BinaryKummer.Cofactor

/-- Arithmetic hypotheses independent of the auxiliary decoder. -/
structure Scalars (n a q d C : ℕ) : Prop where
  hn : 2 ≤ n
  q_power : q = 2^(2*a)
  N_eq : d = 2*n
  c_min : 5 ≤ C
  d_le : d ≤ q

namespace Scalars

variable {n a q d C r Q h : ℕ}

theorem of_size (sz : Size d r Q h) (hd : d=2*n) (ha : r*Q=2^(2*a)) (hC : 5 ≤ C) :
    Scalars n a (r*Q) d C := by
  have := sz.hd
  have := sz.hr
  have := sz.hQ
  exact ⟨by omega,ha,hd,hC,le_trans (by omega : d ≤ r)
    (Nat.le_mul_of_pos_right _ (by omega))⟩

theorem standard (hn : 2 ≤ n) (hC : 5 ≤ C) :
    Scalars n (Parameters.a (2*n)) (Parameters.q (2*n)) (2*n) C :=
  of_size (Parameters.size (by omega : 3 ≤ 2*n)) rfl (Parameters.q_pow _) hC

/-- Removed order and exponent for the norm to the input field. -/
def smooth (n q C : ℕ) := (2^n-1)/remaining n q C

def norm (n q d : ℕ) := (q^d-1)/(2^n-1)

theorem remaining_dvd (n q C : ℕ) : remaining n q C ∣ 2^n-1 := stripped_dvd _ _ _

variable (s : Scalars n a q d C)
include s

theorem N_pos : 0 < d := by rw [s.N_eq]; have := s.hn; omega

theorem N_even : Even d := by rw [s.N_eq]; exact even_two_mul _

theorem q_large : 4 ≤ q := by have := s.d_le; have := s.N_eq; have := s.hn; omega

theorem q_pos : 0 < q := by have := s.q_large; omega

theorem a_pos : 0 < a := by
  have ht := s.q_large
  rw [s.q_power] at ht
  by_contra! ha
  rw [Nat.eq_zero_of_le_zero ha,Nat.mul_zero,pow_zero] at ht
  omega

theorem q_le : q ≤ q^C := Nat.le_self_pow (by have := s.c_min; omega) _

theorem sqrt_sq : (2^a)^2 = q := by rw [s.q_power,Nat.mul_comm 2 a,pow_mul]

theorem M_pos : 0 < 2^n-1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (by have := s.hn; omega) (by decide))

theorem remaining_pos : 0 < remaining n q C := stripped_pos s.M_pos _ _

omit s in
theorem smooth_mul (_s : Scalars n a q d C) : smooth n q C * remaining n q C = 2^n-1 :=
  Nat.div_mul_cancel (remaining_dvd n q C)

theorem smooth_pos : 0 < smooth n q C :=
  Nat.pos_of_mul_pos_right (s.smooth_mul.symm ▸ s.M_pos)

theorem strip_disjoint : Nat.Coprime (smooth n q C) (remaining n q C) :=
  stripped_disjoint s.M_pos (Good.M_lt n) _

theorem small_prime {ℓ : ℕ} (hp : ℓ.Prime) (hl : ℓ ∣ smooth n q C) : ℓ ≤ q^C :=
  hp.dvd_factorial.mp (removed_prime s.M_pos hp hl)

theorem retained_large {ℓ : ℕ} (hp : ℓ.Prime) (hl : ℓ ∣ remaining n q C) : q^C < ℓ :=
  lt_of_not_ge fun hle =>
    retained_prime s.M_pos (Good.M_lt n) hp hl (hp.dvd_factorial.mpr hle)

theorem small_coprime {t : ℕ} (ht : 0 < t) (hu : t ≤ q^C) :
    Nat.Coprime t (remaining n q C) :=
  Nat.Coprime.of_dvd_left (Nat.dvd_factorial ht hu)
    (stripped_coprime s.M_pos (Good.M_lt n) (q^C).factorial).symm

theorem small_unit {t : ℕ} (ht : 0 < t) (hu : t ≤ q^C) :
    IsUnit (t : ZMod (remaining n q C)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr (s.small_coprime ht hu)

theorem small_unit_at {R : Type*} [CommRing R] (φ : ZMod (remaining n q C) →+* R)
    {t : ℕ} (ht : 0 < t) (hu : t ≤ q^C) : IsUnit (t : R) := by
  rw [← map_natCast φ]
  exact (s.small_unit ht hu).map φ

theorem q_unit : IsUnit (q : ZMod (remaining n q C)) := s.small_unit s.q_pos s.q_le

theorem q_power_unit {j : ℕ} (hj : 0 < j) (hj' : j ≤ C) :
    IsUnit ((q : ZMod (remaining n q C))^j - 1) := by
  have ht : 0 < q^j - 1 := Nat.sub_pos_of_lt
    (Nat.one_lt_pow hj.ne' (by have := s.q_large; omega))
  have hu := s.small_unit ht ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right s.q_pos hj'))
  rwa [Nat.cast_sub (Nat.one_le_pow _ _ s.q_pos),Nat.cast_one,Nat.cast_pow] at hu

theorem q_power_unit_at {R : Type*} [CommRing R] (φ : ZMod (remaining n q C) →+* R)
    {j : ℕ} (hj : 0 < j) (hj' : j ≤ C) : IsUnit ((q : R)^j - 1) := by
  simpa only [map_sub,map_pow,map_natCast,map_one] using (s.q_power_unit hj hj').map φ

theorem q_order {ℓ : ℕ} (hp : ℓ.Prime) (hl : ℓ ∣ remaining n q C) :
    C < orderOf (q : ZMod ℓ) := by
  let _ : Fact ℓ.Prime := ⟨hp⟩
  let φ := ZMod.castHom hl (ZMod ℓ)
  have hu : IsUnit (q : ZMod ℓ) := s.small_unit_at φ s.q_pos s.q_le
  have ho := orderOf_pos_iff.mpr hu.isOfFinOrder
  by_contra! hs
  exact (s.q_power_unit_at φ ho hs).ne_zero (sub_eq_zero.mpr (pow_orderOf_eq_one _))

theorem N_bound : d ≤ q^C := s.d_le.trans s.q_le

theorem N_unit : IsUnit (d : ZMod (remaining n q C)) := s.small_unit s.N_pos s.N_bound

theorem double_N_bound : 2*d ≤ q^C := by
  have hq := s.q_large
  have hc := s.c_min
  exact (Nat.mul_le_mul (show 2 ≤ q by omega) s.d_le).trans
    (by rw [← sq]; exact Nat.pow_le_pow_right s.q_pos (by omega))

theorem quadratic_card_bound : (q+1)^2 ≤ q^C := by
  have hq := s.q_large
  calc
    _ ≤ 4*q^2 := by nlinarith
    _ ≤ q*q^2 := Nat.mul_le_mul_right _ hq
    _ = q^3 := by ring
    _ ≤ q^C := Nat.pow_le_pow_right s.q_pos (by have := s.c_min; omega)

theorem binary_degree_dvd : n ∣ 2*a*d := by rw [s.N_eq]; exact ⟨4*a,by ring⟩

theorem ambient : q^d = (2^n)^(4*a) := by
  rw [s.q_power,← pow_mul,← pow_mul,s.N_eq,show 2*a*(2*n)=n*(4*a) by ring]

theorem group_dvd : 2^n-1 ∣ q^d-1 := by
  rw [s.q_power,← pow_mul]
  exact Nat.pow_sub_one_dvd_pow_sub_one 2 s.binary_degree_dvd

theorem full_order_dvd : remaining n q C ∣ q^d-1 := (remaining_dvd _ _ _).trans s.group_dvd

theorem full_order_pos : 0 < q^d-1 := Nat.sub_pos_of_lt
  (Nat.one_lt_pow s.N_pos.ne' (by have := s.q_large; omega))

theorem norm_mul : norm n q d * (2^n-1) = q^d-1 := Nat.div_mul_cancel s.group_dvd

theorem norm_pos : 0 < norm n q d := Nat.pos_of_mul_pos_right
  (s.norm_mul.symm ▸ s.full_order_pos)

theorem projection_power : (q^d-1)/remaining n q C = norm n q d * smooth n q C := by
  apply Nat.div_eq_of_eq_mul_left s.remaining_pos
  rw [Nat.mul_assoc,s.smooth_mul,s.norm_mul]

theorem half_order_dvd : remaining n q C ∣ q^(d/2)-1 := by
  conv_rhs => rw [s.q_power,← pow_mul,s.N_eq,Nat.mul_div_cancel_left _ (by decide)]
  exact (remaining_dvd n q C).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left _ _))

theorem half_order : (q : ZMod (remaining n q C))^(d/2) = 1 :=
  (BinaryKummer.Lift.pow_cast_one_iff _ s.q_pos _).mpr s.half_order_dvd

theorem sqrt_period : ((2 : ZMod (remaining n q C))^a)^d = 1 := by
  have hs : ((2 : ZMod (remaining n q C))^a)^2 = q := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t : ZMod (remaining n q C))) s.sqrt_sq
  rw [← Nat.mul_div_cancel' s.N_even.two_dvd,pow_mul,hs,s.half_order]

theorem index_bound : 4*a ≤ q^C := by
  have ha : 2*a ≤ q := by rw [s.q_power]; exact Nat.lt_two_pow_self.le
  calc
    4*a = 2*(2*a) := by omega
    _ ≤ q*q := Nat.mul_le_mul (by have := s.q_large; omega) ha
    _ ≤ q^C := by rw [← sq]; exact Nat.pow_le_pow_right s.q_pos (by have := s.c_min; omega)

/-- The norm exponent is congruent to the quotient of binary degrees. -/
theorem index_congruence : norm n q d ≡ 4*a [MOD remaining n q C] := by
  rw [norm,s.ambient]
  exact index_congr (by have := s.M_pos; omega) (remaining_dvd n q C) _

theorem index_unit : Nat.Coprime (norm n q d) (remaining n q C) := by
  rw [Nat.coprime_iff_gcd_eq_one,s.index_congruence.gcd_eq]
  exact (s.small_coprime (by have := s.a_pos; omega) s.index_bound).gcd_eq_one

theorem index_remaining : Nat.Coprime ((q^d-1)/remaining n q C) (remaining n q C) :=
  index_disjoint s.group_dvd (remaining_dvd _ _ _) s.index_unit s.strip_disjoint

/-- Retained primes have exactly the same exponents in the ambient order. -/
theorem valuation {ℓ : ℕ} (hp : ℓ.Prime) (hl : ℓ ∣ remaining n q C) :
    (q^d-1).factorization ℓ = (remaining n q C).factorization ℓ := by
  have hn : ¬ ℓ ∣ (q^d-1) / remaining n q C :=
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hl s.index_remaining.symm)
  have hq : 0 < (q^d-1) / remaining n q C :=
    Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd s.full_order_dvd) s.full_order_pos
  have hf := Nat.factorization_mul hq.ne' s.remaining_pos.ne'
  rw [Nat.div_mul_cancel s.full_order_dvd] at hf
  rw [hf,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,zero_add]

theorem prime_power (ℓ : (remaining n q C).primeFactors) :
    CRT.modN ℓ ∣ q^d-1 ∧ ¬ (ℓ:ℕ)^((remaining n q C).factorization (ℓ:ℕ) + 1) ∣ q^d-1 := by
  have hv := s.valuation (CRT.prime ℓ) (Nat.dvd_of_mem_primeFactors ℓ.property)
  refine ⟨(Nat.ordProj_dvd _ _).trans s.full_order_dvd,?_⟩
  rw [(CRT.prime ℓ).pow_dvd_iff_le_factorization s.full_order_pos.ne',hv]
  exact Nat.not_succ_le_self _

theorem sqrt_period_local (ℓ : (remaining n q C).primeFactors) :
    ((2 : ZMod (CRT.modN ℓ))^a)^d = 1 := by
  simpa only [map_pow,map_ofNat,map_one] using congrArg (CRT.red ℓ) s.sqrt_period

theorem q_order_local (ℓ : (remaining n q C).primeFactors) :
    5 < orderOf (q : ZMod (ℓ:ℕ)) :=
  s.c_min.trans_lt (s.q_order (CRT.prime ℓ) (Nat.dvd_of_mem_primeFactors ℓ.property))

theorem strip_bits : (q^C).factorial^n ≤ 2^(2*a*C*(q^C*n)) := by
  calc
    _ ≤ ((q^C)^(q^C))^n := Nat.pow_le_pow_left (Nat.factorial_le_pow _) _
    _ = (q^C)^(q^C*n) := (pow_mul _ _ _).symm
    _ = _ := by rw [pow_mul 2 (2*a*C),pow_mul 2 (2*a),← s.q_power]

/-- Only primes at most q^C are tried. -/
def factors (s : Scalars n a q d C) : BinaryLog.PrimePower.Factors (smooth n q C) :=
  BinaryLog.PrimePower.fromBound (q^C) s.smooth_pos (fun _ hp => s.small_prime hp)

end Scalars
end BinaryHermite
