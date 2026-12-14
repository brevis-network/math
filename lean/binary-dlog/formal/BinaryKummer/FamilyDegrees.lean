import BinaryKummer.FamilyOrbit
import Mathlib.Tactic.Positivity

/-!
# Which extension degrees fit the Kummer construction?

At a fixed binary radix exponent a it suffices to test the single divisor
b = n / gcd(n,4a). A short modular period gives an explicit admissible
radix, including for degrees one above or below a power of two. On pure
powers of two the same construction necessarily has large radix.
-/

namespace BinaryKummer.Family.Degrees

variable {n b h a s q j u R : ℕ}

/-- The least positive solution b of n ∣ 4ab, for n positive. -/
def leastB (n a : ℕ) : ℕ := n / n.gcd (4*a)

theorem leastB_iff (hn : 0 < n) : leastB n a ∣ b ↔ n ∣ 4*a*b := by
  have hg := Nat.gcd_pos_of_pos_left (4*a) hn
  have hd := Nat.gcd_dvd_left n (4*a)
  have he := Nat.gcd_dvd_right n (4*a)
  constructor
  · intro h
    have hi := (Nat.div_dvd_iff_dvd_mul hd hg).mp h
    exact hi.trans (Nat.mul_dvd_mul_right he _)
  · intro h
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    rw [Nat.div_dvd_iff_dvd_mul hd hg,← Nat.mul_assoc,Nat.mul_div_cancel' he]
    exact h

theorem leastB_pos (hn : 0 < n) : 0 < leastB n a :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hn)

/-- Direct test at one exponent. -/
def test (n a : ℕ) : Bool :=
  let b := leastB n a
  decide (b ∣ (2^a)^2-1 ∧ 256*(4*b)^2 ≤ 2^a)

theorem test_iff (hn : 0 < n) :
    test n a = true ↔ ∃ b j, Parameters a (2^a) ((2^a)^2) b j ∧ n ∣ 4*a*b := by
  rw [test,decide_eq_true_eq]
  constructor
  · rintro ⟨hd,hs⟩
    exact ⟨leastB n a,_,⟨rfl,rfl,leastB_pos hn, Nat.mul_div_cancel' hd,hs⟩,
      (leastB_iff hn).mp dvd_rfl⟩
  · rintro ⟨b,j,p,hd⟩
    have hm := (leastB_iff hn).mpr hd
    exact ⟨hm.trans p.hdiv,(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd p.hb hm)) _)).trans p.size⟩

/-- Search only exponents at most R. -/
def search (n R : ℕ) : Option ℕ := (List.range (R+1)).find? (test n)

theorem search_iff (hn : 0 < n) :
    (search n R).isSome ↔ ∃ a ≤ R, ∃ b j, Parameters a (2^a) ((2^a)^2) b j ∧ n ∣ 4*a*b := by
  simp only [search,List.find?_isSome,List.mem_range,Nat.lt_succ_iff,test_iff hn]

theorem search_spec (hn : 0 < n) (ha : search n R = some a) :
    a ≤ R ∧ Parameters a (2^a) ((2^a)^2) (leastB n a) (((2^a)^2-1)/leastB n a)
      ∧ n ∣ 4*a*leastB n a := by
  have ht := List.find?_some ha
  rw [test,decide_eq_true_eq] at ht
  exact ⟨Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some ha)),
    ⟨rfl,rfl,leastB_pos hn,Nat.mul_div_cancel' ht.1,ht.2⟩,(leastB_iff hn).mp dvd_rfl⟩

/-- Round the binary logarithm of the threshold up to the next positive
multiple of h. -/
def radixExp (h b : ℕ) : ℕ := h*((256*(4*b)^2).log2/h+1)

theorem radix_bounds (hh : 0 < h) (hb : 0 < b) :
    256*(4*b)^2 ≤ 2^radixExp h b ∧ 2^radixExp h b ≤ 256*(4*b)^2*2^h := by
  let t := 256*(4*b)^2
  have hlow : t.log2+1 ≤ radixExp h b := Nat.lt_mul_div_succ _ hh
  have hup : radixExp h b ≤ t.log2+h := by
    change h*(t.log2/h+1) ≤ t.log2+h
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  constructor
  · exact (Nat.lt_log2_self (n := t)).le.trans (Nat.pow_le_pow_right (by decide) hlow)
  · calc
      _ ≤ 2^(t.log2+h) := Nat.pow_le_pow_right (by decide) hup
      _ = 2^t.log2*2^h := pow_add _ _ _
      _ ≤ t*2^h := Nat.mul_le_mul_right _ (Nat.log2_self_le (by unfold t; positivity))

theorem of_period (hh : 0 < h) (hb : 0 < b) (hn : n ∣ 4*h*b) (hp : b ∣ 2^(2*h)-1) :
    let a := radixExp h b
    let s := 2^a
    let q := s^2
    Parameters a s q b ((q-1)/b) ∧ n ∣ 4*a*b ∧ s ≤ 256*(4*b)^2 * 2^h := by
  have hd : h ∣ radixExp h b := dvd_mul_right _ _
  have hq : b ∣ (2^radixExp h b)^2-1 := by
    rw [← pow_mul,Nat.mul_comm _ 2]
    exact hp.trans (Nat.pow_sub_one_dvd_pow_sub_one _ (Nat.mul_dvd_mul_left 2 hd))
  exact ⟨⟨rfl,rfl,hb,Nat.mul_div_cancel' hq,(radix_bounds hh hb).1⟩,
    hn.trans (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ hd) _),(radix_bounds hh hb).2⟩

/-- A modular period h with 2^h polynomial in n gives a polynomial bound on q. -/
theorem short_period (hh : 0 < h) (hn : 0 < n) (hp : n ∣ 2^h-1) :
    ∃ a s q j, Parameters a s q n j ∧ n ∣ 4*a*n ∧ q ≤ (256*(4*n)^2*2^h)^2 := by
  obtain ⟨p,hd,hu⟩ := of_period hh hn (dvd_mul_left n (4*h))
    (hp.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left h 2)))
  exact ⟨_,_,_,_,p,hd,Nat.pow_le_pow_left hu 2⟩

/-- Both infinite families n=2^u±1 admit q bounded by a polynomial in n. -/
theorem near_power (hu : 0 < u) (hn : n = 2^u-1 ∨ n = 2^u+1) :
    ∃ a s q j, Parameters a s q n j ∧ n ∣ 4*a*n ∧ q ≤ (256*(4*n)^2*(n+1))^2 := by
  have ht : 1 < (2:ℕ)^u := Nat.one_lt_pow hu.ne' (by decide)
  have hp : n ∣ 2^(2*u)-1 := by
    rw [Nat.mul_comm 2 u, pow_mul, ← one_pow 2 (M := ℕ),Nat.sq_sub_sq]
    rcases hn with rfl|rfl
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  obtain ⟨p,hd,hub⟩ := of_period hu (by omega : 0 < n) (dvd_mul_left n (4*u)) hp
  exact ⟨_,_,_,_,p,hd,Nat.pow_le_pow_left (hub.trans (Nat.mul_le_mul_left _ (by omega))) 2⟩

/-- A power-of-two input degree forces q² ≥ 2^n, even when b is freely chosen. -/
theorem obstruction (p : Parameters a s q b j) (hd : 2^u ∣ 4*a*b) :
    2^u ∣ 4*a ∧ 2^(2^u) ≤ q^2 := by
  have h := ((Nat.coprime_two_left.mpr p.odd).pow_left u).dvd_of_dvd_mul_right hd
  have ha : 0 < a := by
    by_contra! hz
    have ht := p.hs3
    rw [p.hs, Nat.eq_zero_of_le_zero hz,pow_zero] at ht
    omega
  refine ⟨h,?_⟩
  rw [p.hq,p.hs,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := Nat.le_of_dvd (by omega : 0 < 4*a) h; omega)

end BinaryKummer.Family.Degrees
