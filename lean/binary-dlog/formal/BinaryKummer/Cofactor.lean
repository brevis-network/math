import BinaryLog.Canonical
import BinaryKummer.Lift
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Removing the small prime part of the group order

The quotient `stripped D B m` uses a single gcd with a power of B. Its
factors away from B have their full multiplicities in D. The suborder
version applies when the index is coprime to the retained part, in
particular when all prime factors of the extension degree are stripped.
-/

namespace BinaryKummer.Cofactor

section Basic

variable {D N L B m ℓ : ℕ}

/-- D with the part supported on primes dividing B removed.
The sufficient bit bound is D < 2^m. -/
def stripped (D B m : ℕ) : ℕ := D / Nat.gcd D (B^m)

theorem stripped_coprime (hD : 0 < D) (hm : D < 2^m) (B : ℕ) :
    Nat.Coprime (stripped D B m) B :=
  BinaryLog.Canonical.strip_coprime hD hm B

theorem stripped_dvd (D B m : ℕ) : stripped D B m ∣ D :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left D (B^m))

theorem stripped_pos (hD : 0 < D) (B m : ℕ) : 0 < stripped D B m :=
  Nat.pos_of_dvd_of_pos (stripped_dvd D B m) hD

theorem stripped_split (D B m : ℕ) :
    Nat.gcd D (B^m) * stripped D B m = D :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left D (B^m))

theorem stripped_div (hD : 0 < D) (B m : ℕ) :
    D / stripped D B m = Nat.gcd D (B^m) :=
  Nat.div_div_self (Nat.gcd_dvd_left D (B^m)) hD.ne'

theorem stripped_disjoint (hD : 0 < D) (hm : D < 2^m) (B : ℕ) :
    Nat.Coprime (D / stripped D B m) (stripped D B m) := by
  rw [stripped_div hD]
  exact Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right _ _) ((stripped_coprime hD hm B).pow_right m).symm

theorem removed_prime (hD : 0 < D) (hp : ℓ.Prime) (hl : ℓ ∣ D / stripped D B m) :
    ℓ ∣ B := by
  rw [stripped_div hD] at hl
  exact hp.dvd_of_dvd_pow (hl.trans (Nat.gcd_dvd_right _ _))

theorem retained_prime (hD : 0 < D) (hm : D < 2^m) (hp : ℓ.Prime)
    (hl : ℓ ∣ stripped D B m) : ¬ ℓ ∣ B :=
  hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hl (stripped_coprime hD hm B))

/-- The full prime power in the ambient order is present in the retained
part. The existential exponent is needed only in the proof. -/
theorem exact_power (hD : 0 < D) (hL : L ∣ D) (hc : Nat.Coprime (D/L) L)
    (hp : ℓ.Prime) (hl : ℓ ∣ L) :
    ∃ e : ℕ, 0 < e ∧ ℓ^e ∣ L ∧ ¬ ℓ^(e+1) ∣ D := by
  let e := D.factorization ℓ
  have hd : ℓ^e ∣ D := (hp.pow_dvd_iff_le_factorization hD.ne').mpr le_rfl
  have hx : (ℓ^e).Coprime (D/L) :=
    (Nat.Coprime.of_dvd_left hl hc.symm).pow_left e
  have hr : ℓ^e ∣ L := hx.dvd_of_dvd_mul_left (by rw [Nat.div_mul_cancel hL]; exact hd)
  refine ⟨e, hp.factorization_pos_of_dvd hD.ne' (hl.trans hL), hr, ?_⟩
  rw [hp.pow_dvd_iff_le_factorization hD.ne']
  exact Nat.not_succ_le_self e

theorem stripped_exact_power (hD : 0 < D) (hm : D < 2^m) (hp : ℓ.Prime)
    (hl : ℓ ∣ stripped D B m) :
    ∃ e : ℕ, 0 < e ∧ ℓ^e ∣ stripped D B m ∧ ¬ ℓ^(e+1) ∣ D :=
  exact_power hD (stripped_dvd _ _ _) (stripped_disjoint hD hm B) hp hl

/-- The index of a suborder and the index inside it multiply. -/
theorem index_disjoint (hN : N ∣ D) (hL : L ∣ N)
    (hc : Nat.Coprime (D/N) L) (hc' : Nat.Coprime (N/L) L) :
    Nat.Coprime (D/L) L := by
  have h := hc.mul_left hc'
  rwa [← Nat.mul_div_assoc _ hL, Nat.div_mul_cancel hN] at h

theorem stripped_sub_exact_power (hD : 0 < D) (hN : N ∣ D) (hm : N < 2^m)
    (hc : Nat.Coprime (D/N) (stripped N B m)) (hp : ℓ.Prime)
    (hl : ℓ ∣ stripped N B m) :
    ∃ e : ℕ, 0 < e ∧ ℓ^e ∣ stripped N B m ∧ ¬ ℓ^(e+1) ∣ D := by
  have hN' := Nat.pos_of_dvd_of_pos hN hD
  exact exact_power hD ((stripped_dvd _ _ _).trans hN)
    (index_disjoint hN (stripped_dvd _ _ _) hc (stripped_disjoint hN' hm B)) hp hl

end Basic

section Index

variable {D N L B m Y j d b q : ℕ}

/-- Index of the multiplicative group of a subfield, taken modulo any
divisor of the smaller group order. -/
theorem index_congr (hY : 2 ≤ Y) (hL : L ∣ Y-1) (j : ℕ) :
    (Y^j - 1)/(Y-1) ≡ j [MOD L] := by
  rw [← Nat.geomSum_eq hY]
  have hy : Y ≡ 1 [MOD L] := (Nat.modEq_sub (show 1 ≤ Y by omega)).of_dvd hL
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (by simpa using hy.pow j)

/-- If every prime of the extension degree was stripped, the index and
the retained order are coprime. -/
theorem index_coprime_of_dvd_pow (hY : 2 ≤ Y) (hm : Y-1 < 2^m)
    {v : ℕ} (hj : j ∣ B^v) :
    Nat.Coprime ((Y^j-1)/(Y-1)) (stripped (Y-1) B m) := by
  rw [Nat.coprime_iff_gcd_eq_one, (index_congr hY (stripped_dvd _ _ _) j).gcd_eq]
  exact (Nat.Coprime.of_dvd_left hj
    ((stripped_coprime (show 0 < Y-1 by omega) hm B).pow_right v).symm).gcd_eq_one

theorem index_coprime (hY : 2 ≤ Y) (hm : Y-1 < 2^m) (hj : j ∣ B) :
    Nat.Coprime ((Y^j-1)/(Y-1)) (stripped (Y-1) B m) :=
  index_coprime_of_dvd_pow hY hm (v := 1) (by simpa using hj)

/-- For b dividing d=q-1, the Kummer index d/b already divides q²-1.
No additional primes need to be included in the stripping bound. -/
theorem kummer_index_coprime (hq : 2 ≤ q) (hqd : q = d+1)
    (hb : 0 < b) (hbd : b ∣ d) (hm : q^(2*b)-1 < 2^m) :
    Nat.Coprime ((q^(2*d)-1)/(q^(2*b)-1)) (stripped (q^(2*b)-1) (q^2-1) m) := by
  have hY : 2 ≤ q^(2*b) := one_lt_pow₀ (by omega : 1 < q) (by omega)
  have hj : d/b ∣ q^2-1 := by
    have hs : q-1 ∣ q^2-1 := by
      simpa using Nat.pow_sub_one_dvd_pow_sub_one q (show 1 ∣ 2 by decide)
    have ha : d = q-1 := by omega
    exact (Nat.div_dvd_of_dvd hbd).trans (ha ▸ hs)
  have hi := index_coprime hY hm hj
  rwa [← pow_mul, Nat.mul_assoc, Nat.mul_div_cancel' hbd] at hi

/-- For any divisor n of the binary extension degree r, it suffices to
include r among the primes to be stripped. -/
theorem binary_index_coprime {n r : ℕ} (hn : 0 < n) (hd : n ∣ r) (B : ℕ) :
    Nat.Coprime ((2^r-1)/(2^n-1)) (stripped (2^n-1) (B*r) n) := by
  have hY : 2 ≤ (2:ℕ)^n := one_lt_pow₀ (show (1:ℕ) < 2 by decide) hn.ne'
  have hj := (Nat.div_dvd_of_dvd hd).trans (Nat.dvd_mul_left r B)
  have hi := index_coprime hY (by omega : 2^n-1 < 2^n) hj
  rwa [← pow_mul, Nat.mul_div_cancel' hd] at hi

end Index

section Kummer

variable {q r d N B m ℓ L : ℕ}

theorem kummer_size (hq : q = 2^r) :
    q^(2*d)-1 < 2^(r*(2*d)) := by
  rw [hq, pow_mul 2 r (2*d)]
  exact Nat.sub_lt (Nat.pow_pos (Nat.pow_pos (show (0:ℕ) < 2 by decide))) (by decide)

theorem kummer_pos (hq : 2 ≤ q) (hd : 0 < d) : 0 < q^(2*d)-1 :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < q) (by omega))

theorem kummer_odd (hq : 2 ≤ q) (hqe : Even q) (hd : 0 < d) : Odd (q^(2*d)-1) := by
  have hp : q^(2*d) ≠ 0 := (Nat.pow_pos (by omega : 0 < q)).ne'
  obtain ⟨u, hu⟩ := hqe.pow_of_ne_zero (show 2*d ≠ 0 by omega)
  exact ⟨u-1, by omega⟩

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- For each prime divisor of a retained order, get the exponent and
the lifted character together. The statement also applies when the
retained order comes from a proper subfield. -/
theorem sub_lift (hqe : Even q) (hq : 2 ≤ q) (hqd : q = d+1)
    (hN : N ∣ q^(2*d)-1) (hm : N < 2^m) (hB : q^2-1 ∣ B)
    (hc : Nat.Coprime ((q^(2*d)-1)/N) (stripped N B m))
    [Fact ℓ.Prime] (hl : ℓ ∣ stripped N B m)
    (hcard : Fintype.card F = q) (g c : Fˣ) (hg : orderOf g = d) (hc2 : c^2=g) :
    ∃ e : ℕ, 0 < e ∧ ℓ^e ∣ stripped N B m ∧ ¬ ℓ^(e+1) ∣ q^(2*d)-1 ∧
      Nonempty (Lift.Data ℓ e q d g c) := by
  have hd : 0 < d := by omega
  have hD := kummer_pos hq hd
  have hp : ℓ.Prime := Fact.out
  have hnear : ¬ ℓ ∣ q^2 - 1 := fun h =>
    retained_prime (Nat.pos_of_dvd_of_pos hN hD) hm hp hl (h.trans hB)
  have hodd : Odd d := by
    obtain ⟨u, hu⟩ := hqe
    exact ⟨u-1, by omega⟩
  have hℓ : ℓ ≠ 2 := by
    intro heq
    have hdvd := (hl.trans (stripped_dvd _ _ _)).trans hN
    rw [heq] at hdvd
    obtain ⟨u, hu⟩ := kummer_odd hq hqe hd
    omega
  obtain ⟨e, he, heL, hex⟩ := stripped_sub_exact_power hD hN hm hc hp hl
  have hlo := (heL.trans (stripped_dvd _ _ _)).trans hN
  exact ⟨e, he, heL, hex, Lift.exists_data he hℓ hq hqd hodd hnear hlo hex hcard g c hg hc2⟩

/-- The full group order, with the bit bound written explicitly in r,d. -/
def kummerPart (q r d : ℕ) := stripped (q^(2*d)-1) (q^2-1) (r*(2*d))

theorem kummer_lift (hr : 0 < r) (hqr : q = 2^r) (hqd : q = d+1)
    [Fact ℓ.Prime] (hl : ℓ ∣ kummerPart q r d)
    (hcard : Fintype.card F = q) (g c : Fˣ) (hg : orderOf g = d) (hc2 : c^2=g) :
    ∃ e : ℕ, 0 < e ∧ ℓ^e ∣ kummerPart q r d ∧ ¬ ℓ^(e+1) ∣ q^(2*d)-1 ∧
      Nonempty (Lift.Data ℓ e q d g c) := by
  have hqe : Even q := by rw [hqr]; exact even_two.pow_of_ne_zero hr.ne'
  have hq : 2 ≤ q := by rw [hqr]; exact one_lt_pow₀ (show (1:ℕ) < 2 by decide) hr.ne'
  have hD := kummer_pos hq (by omega : 0 < d)
  exact sub_lift hqe hq hqd (dvd_refl _) (kummer_size hqr) (dvd_refl _)
    (by rw [Nat.div_self hD]; exact Nat.coprime_one_left _) hl hcard g c hg hc2

end Kummer
end BinaryKummer.Cofactor
