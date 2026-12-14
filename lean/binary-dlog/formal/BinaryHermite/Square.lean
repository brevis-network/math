import BinaryHermite.Scalars

/-!
# Stripping the primes up to twice the base cardinality

The projection to the input field uses only the two binary degree
ratios 2a and 4a. Both are at most 2q. The same cutoff handles the
base-field factors, the degree, and products of the two curve orders.
There is no prime factorization of the retained order in the algorithm.
-/

namespace BinaryHermite

open BinaryKummer.Cofactor

/-- The square-field arithmetic shared by both power decoders. -/
structure Square (n a q d : ℕ) : Prop where
  hn : 2 ≤ n
  q_power : q = 2^(2*a)
  N_eq : d = 2*n
  d_le : d ≤ q

namespace Square

variable {n a q d C : ℕ}

/-- The modulus L used for the comparisons. -/
def remaining (n q : ℕ) := stripped (2^n-1) (2*q).factorial n

/-- The component supported on primes up to 2q. -/
def smooth (n q : ℕ) := (2^n-1)/remaining n q

abbrev norm (n q d : ℕ) := Scalars.norm n q d

theorem remaining_dvd (n q : ℕ) : remaining n q ∣ 2^n-1 := stripped_dvd _ _ _

theorem of_scalars (p : Scalars n a q d C) : Square n a q d :=
  ⟨p.hn,p.q_power,p.N_eq,p.d_le⟩

theorem standard (hn : 2 ≤ n) : Square n (Parameters.a (2*n)) (Parameters.q (2*n)) (2*n) :=
  ⟨hn,Parameters.q_pow _,rfl,(Parameters.size (by omega : 3 ≤ 2*n)).d_le⟩

variable (s : Square n a q d)
include s

theorem N_pos : 0 < d := by have := s.hn; rw [s.N_eq]; omega

theorem N_even : Even d := by rw [s.N_eq]; exact even_two_mul _

theorem q_large : 4 ≤ q := by have := s.hn; have := s.N_eq; have := s.d_le; omega

theorem q_pos : 0 < q := by have := s.q_large; omega

theorem a_pos : 0 < a := by
  have h := s.q_large
  rw [s.q_power] at h
  by_contra! ha
  rw [Nat.eq_zero_of_le_zero ha,Nat.mul_zero,pow_zero] at h
  omega

theorem sqrt_sq : (2^a)^2=q := by rw [s.q_power,Nat.mul_comm 2 a,pow_mul]

theorem M_pos : 0 < 2^n-1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (by have := s.hn; omega) (by decide))

theorem remaining_pos : 0 < remaining n q := stripped_pos s.M_pos _ _

omit s in
theorem smooth_mul (_s : Square n a q d) : smooth n q * remaining n q = 2^n-1 :=
  Nat.div_mul_cancel (remaining_dvd n q)

theorem smooth_pos : 0 < smooth n q := Nat.pos_of_mul_pos_right (s.smooth_mul.symm ▸ s.M_pos)

theorem strip_disjoint : Nat.Coprime (smooth n q) (remaining n q) :=
  stripped_disjoint s.M_pos (BinaryHecke.Parameters.Good.M_lt n) _

theorem small_prime {p : ℕ} (hp : p.Prime) (hd : p ∣ smooth n q) : p ≤ 2*q :=
  hp.dvd_factorial.mp (removed_prime s.M_pos hp hd)

theorem retained_large {p : ℕ} (hp : p.Prime) (hd : p ∣ remaining n q) : 2*q < p :=
  lt_of_not_ge fun hle => retained_prime s.M_pos (BinaryHecke.Parameters.Good.M_lt n)
    hp hd (hp.dvd_factorial.mpr hle)

theorem small_coprime {t : ℕ} (ht : 0 < t) (ht' : t ≤ 2*q) :
    t.Coprime (remaining n q) :=
  Nat.Coprime.of_dvd_left (Nat.dvd_factorial ht ht')
    (stripped_coprime s.M_pos (BinaryHecke.Parameters.Good.M_lt n) (2*q).factorial).symm

theorem small_unit {t : ℕ} (ht : 0 < t) (ht' : t ≤ 2*q) :
    IsUnit (t : ZMod (remaining n q)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr (s.small_coprime ht ht')

theorem square_unit {t : ℕ} (ht : 0 < t) (ht' : t ≤ 2*q) :
    IsUnit (t : ZMod ((remaining n q)^2)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr ((s.small_coprime ht ht').pow_right 2)

theorem group_unit {G T Γ : ℕ}
    (hg : 0 < G) (hg' : G ≤ 2*q) (ht : 0 < T) (ht' : T ≤ 2*q) (hΓ : Γ=G*T) :
    IsUnit (Γ : ZMod ((remaining n q)^2)) := by
  rw [hΓ,Nat.cast_mul]
  exact (s.square_unit hg hg').mul (s.square_unit ht ht')

theorem unit_two : IsUnit (2 : ZMod ((remaining n q)^2)) := by
  simpa only [Nat.cast_ofNat] using s.square_unit (by decide : 0 < 2)
    (by have := s.q_pos; omega)

theorem unit_q : IsUnit (q : ZMod ((remaining n q)^2)) :=
  s.square_unit s.q_pos (by omega)

theorem unit_q_sub : IsUnit ((q : ZMod ((remaining n q)^2))-1) := by
  have h := s.q_large
  have hu := s.square_unit (by omega : 0 < q-1) (by omega)
  rwa [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at hu

theorem unit_q_add : IsUnit ((q : ZMod ((remaining n q)^2))+1) := by
  have h := s.q_large
  simpa only [Nat.cast_add,Nat.cast_one] using s.square_unit (by omega : 0 < q+1) (by omega)

theorem unit_double_degree : IsUnit ((2*d:ℕ) : ZMod ((remaining n q)^2)) :=
  s.square_unit (Nat.mul_pos (by decide) s.N_pos) (Nat.mul_le_mul_left 2 s.d_le)

theorem sqrt_order : (2^a)^d = (2^n)^(2*a) := by
  rw [← pow_mul,← pow_mul,s.N_eq,show a*(2*n)=n*(2*a) by ring]

theorem ambient : q^d = (2^n)^(4*a) := by
  rw [s.q_power,← pow_mul,← pow_mul,s.N_eq,show 2*a*(2*n)=n*(4*a) by ring]

theorem binary_degree_dvd : n ∣ 2*a*d := by rw [s.N_eq]; exact ⟨4*a,by ring⟩

theorem group_dvd : 2^n-1 ∣ q^d-1 := by
  rw [s.q_power,← pow_mul]
  exact Nat.pow_sub_one_dvd_pow_sub_one 2 s.binary_degree_dvd

theorem full_order_dvd : remaining n q ∣ q^d-1 := (remaining_dvd n q).trans s.group_dvd

theorem full_order_pos : 0 < q^d-1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow s.N_pos.ne' (by have := s.q_large; omega))

theorem norm_mul : norm n q d * (2^n-1) = q^d-1 := Nat.div_mul_cancel s.group_dvd

theorem norm_pos : 0 < norm n q d := Nat.pos_of_mul_pos_right
  (s.norm_mul.symm ▸ s.full_order_pos)

theorem sqrt_dvd : remaining n q ∣ (2^a)^d-1 := by
  rw [s.sqrt_order,← pow_mul]
  exact (remaining_dvd n q).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right _ _))

theorem sqrt_period : ((2 : ZMod (remaining n q))^a)^d=1 := by
  have hp := (BinaryKummer.Lift.pow_cast_one_iff (remaining n q)
    (Nat.pow_pos (by decide) : 0 < (2:ℕ)^a) d).mpr s.sqrt_dvd
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hp

theorem index_bound : 2*a ≤ q := by rw [s.q_power]; exact Nat.lt_two_pow_self.le

/-- Integer division occurs before reduction. This is the congruence
needed for the single precision lift. -/
theorem sqrt_index_congr : ((2^a)^d-1)/remaining n q ≡ smooth n q * (2*a)
    [MOD remaining n q] := by
  rw [s.sqrt_order]
  have h := index_congr (by have := s.M_pos; omega : 2 ≤ 2^n) (remaining_dvd n q) (2*a)
  have hdiv : 2^n-1 ∣ (2^n)^(2*a)-1 := by
    rw [← pow_mul]
    exact Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right _ _)
  have he := h.mul_left (smooth n q)
  rw [Nat.mul_comm (smooth n q) (_ / _),smooth,← Nat.mul_div_assoc _ (remaining_dvd n q),
    Nat.div_mul_cancel hdiv] at he
  exact he

theorem sqrt_index : Nat.Coprime (((2^a)^d-1)/remaining n q) (remaining n q) := by
  have ht := s.strip_disjoint.mul_left (s.small_coprime
    (by have := s.a_pos; omega : 0 < 2*a) (by have := s.index_bound; omega))
  rw [Nat.coprime_iff_gcd_eq_one,s.sqrt_index_congr.gcd_eq,ht.gcd_eq_one]

theorem index_unit : Nat.Coprime (norm n q d) (remaining n q) := by
  have h := index_congr (by have := s.M_pos; omega : 2 ≤ 2^n) (remaining_dvd n q) (4*a)
  have ht := s.small_coprime (by have := s.a_pos; omega : 0 < 4*a)
    (by have := s.index_bound; omega)
  rw [norm,Scalars.norm,s.ambient,Nat.coprime_iff_gcd_eq_one,h.gcd_eq,ht.gcd_eq_one]

theorem index_remaining : Nat.Coprime ((q^d-1)/remaining n q) (remaining n q) :=
  index_disjoint s.group_dvd (remaining_dvd n q) s.index_unit s.strip_disjoint

theorem projection_power : (q^d-1)/remaining n q = norm n q d * smooth n q := by
  apply Nat.div_eq_of_eq_mul_left s.remaining_pos
  rw [Nat.mul_assoc,s.smooth_mul,s.norm_mul]

theorem strip_bits : (2*q).factorial^n ≤ 2^((2*a+1)*(2*q*n)) := by
  calc
    _ ≤ ((2*q)^(2*q))^n := Nat.pow_le_pow_left (Nat.factorial_le_pow _) _
    _ = (2*q)^(2*q*n) := (pow_mul _ _ _).symm
    _ = _ := by rw [pow_mul 2 (2*a+1),pow_succ' 2 (2*a),← s.q_power]

def factors (s : Square n a q d) : BinaryLog.PrimePower.Factors (smooth n q) :=
  BinaryLog.PrimePower.fromBound (2*q) s.smooth_pos (fun _ hp => s.small_prime hp)

end Square
end BinaryHermite
