import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Products of small odd integers modulo powers of three

All targets and quotients may be signed integers. The key finite identity
is an expansion modulo `M * L` with `L ∣ M`. It gives both the unique next
digit of an N-th root and a simultaneous correction for a whole block.

The factor counts below count multiplicities, including factors equal to
one. No asymptotic parameter-selection or bit-complexity claim is assumed
in these arithmetic statements.
-/

namespace ECIdentity.Cyclotomic

open Finset

variable {N H L m j s : ℕ} {x y z v P : ℤ}

/-! ### A first-order expansion and digit lifting -/

theorem first_order_pow {d M : ℤ} (h : d ∣ M) (hx : x ≡ 1 [ZMOD d]) (b : ℤ) (n : ℕ) :
    (x + M*b)^n ≡ x^n + M*((n : ℤ)*b) [ZMOD M*d] := by
  have hbase : x + M*b ≡ 1 [ZMOD d] :=
    (Int.ModEq.of_dvd h Int.modEq_add_fac_self).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have hlin : x^n + (n : ℤ)*(x + M*b) ≡ ((n+1 : ℕ) : ℤ) [ZMOD d] := by
      have hsum := (hx.pow n).add (hbase.mul_left (n : ℤ))
      rw [one_pow, mul_one, add_comm (1 : ℤ), ← Int.natCast_succ] at hsum
      exact hsum
    calc
      (x + M*b)^(n+1) ≡ (x^n + M*((n : ℤ)*b))*(x + M*b) [ZMOD M*d] := by
        rw [pow_succ]
        exact ih.mul_right _
      _ = x^(n+1) + M*((x^n + (n : ℤ)*(x + M*b))*b) := by ring
      _ ≡ _ [ZMOD M*d] := ((hlin.mul_right b).mul_left' (c := M)).add_left _

theorem first_order_mul {d M : ℤ} (h : d ∣ M) (a b : ℤ) :
    (1+M*a)*(1+M*b) ≡ 1+M*(a+b) [ZMOD M*d] := by
  have he : a+b+M*(a*b) ≡ a+b [ZMOD d] := Int.ModEq.of_dvd h Int.modEq_add_fac_self
  calc
    _ = 1+M*(a+b+M*(a*b)) := by ring
    _ ≡ _ [ZMOD M*d] := (he.mul_left' (c := M)).add_left _

/-- Solve the linearized digit equation, including uniqueness among the
three representatives `0,1,2`. -/
theorem unique_linear_digit (hN : ¬ 3 ∣ N) (e : ℤ) :
    ∃! b : ℤ, (0 ≤ b ∧ b < 3) ∧ (N : ℤ)*b ≡ e [ZMOD 3] := by
  obtain ⟨u, hu⟩ := Int.mod_coprime (Nat.prime_three.coprime_iff_not_dvd.mpr hN).symm
  change (N : ℤ)*u ≡ 1 [ZMOD 3] at hu
  have hsol : (N : ℤ)*((u*e)%3) ≡ e [ZMOD 3] := by
    apply ((Int.mod_modEq (u*e) 3).mul_left (N : ℤ)).trans
    rw [← mul_assoc]
    simpa only [one_mul] using hu.mul_right e
  refine ⟨(u*e)%3, ⟨by omega, hsol⟩, ?_⟩
  rintro b ⟨⟨hl, hh⟩, hb⟩
  have he : b ≡ u*e [ZMOD 3] := by
    calc
      b = 1*b := (one_mul b).symm
      _ ≡ ((N : ℤ)*u)*b [ZMOD 3] := hu.symm.mul_right b
      _ = u*((N : ℤ)*b) := by ring
      _ ≡ _ [ZMOD 3] := hb.mul_left _
  exact (Int.emod_eq_of_lt hl hh).symm.trans he

theorem hensel_digit (hN : ¬ 3 ∣ N) (hj : 1 ≤ j) (hx : x ≡ 1 [ZMOD 3])
    (hz : x^N ≡ z [ZMOD 3^j]) :
    ∃! b : ℤ, (0 ≤ b ∧ b < 3) ∧ (x+3^j*b)^N ≡ z [ZMOD 3^(j+1)] := by
  obtain ⟨e, he⟩ := Int.modEq_iff_add_fac.mp hz
  have hM : (3 : ℤ) ∣ 3^j := dvd_pow_self _ (by omega)
  have hiff (b : ℤ) : (x+3^j*b)^N ≡ z [ZMOD 3^(j+1)] ↔ (N : ℤ)*b ≡ e [ZMOD 3] := by
    have ht := first_order_pow hM hx b N
    rw [pow_succ, he]
    constructor
    · intro h
      have hl := Int.ModEq.add_left_cancel' (x^N) (ht.symm.trans h)
      exact Int.ModEq.mul_left_cancel' (pow_ne_zero _ (by omega : (3 : ℤ) ≠ 0)) hl
    · intro h
      exact ht.trans ((h.mul_left' (c := (3 : ℤ)^j)).add_left _)
  simp only [hiff]
  exact unique_linear_digit hN e

/-- Every target congruent to one modulo three has an N-th root in that
same branch, at any positive precision. -/
theorem hensel_root (hN : ¬ 3 ∣ N) (hH : 1 ≤ H) (hz : z ≡ 1 [ZMOD 3]) :
    ∃ x : ℤ, x ≡ 1 [ZMOD 3] ∧ x^N ≡ z [ZMOD 3^H] := by
  induction H, hH using Nat.le_induction with
  | base => exact ⟨1, Int.ModEq.refl _, by rw [one_pow, pow_one]; exact hz.symm⟩
  | succ j hj ih =>
    obtain ⟨x, hx, hs⟩ := ih
    obtain ⟨b, ⟨_, hb⟩, _⟩ := hensel_digit hN hj hx hs
    refine ⟨x + 3^j*b, ?_, hb⟩
    exact (Int.ModEq.of_dvd (dvd_pow_self (3 : ℤ) (by omega : j ≠ 0))
      Int.modEq_add_fac_self).trans hx

/-! ### Bounded representatives with prescribed parity -/

lemma unit_representative (hH : 1 ≤ H) (hz : ¬ (3 : ℤ) ∣ z) :
    0 < z % (3^H) ∧ z % (3^H) < 3^H := by
  have hpos : 0 < (3 : ℤ)^H := pow_pos (by omega) _
  refine ⟨?_, Int.emod_lt_of_pos _ hpos⟩
  have hn := Int.emod_nonneg z hpos.ne'
  by_contra hp
  exact hz (dvd_trans (dvd_pow_self _ (by omega : H ≠ 0))
    (Int.dvd_of_emod_eq_zero (by omega)))

theorem odd_representative (hH : 1 ≤ H) (hz : ¬ (3 : ℤ) ∣ z) :
    ∃ P : ℤ, 0 < P ∧ P < 2*3^H ∧ Odd P ∧ P ≡ z [ZMOD 3^H] := by
  obtain ⟨hl, hu⟩ := unit_representative hH hz
  have ho := Int.odd_iff.mp ((show Odd (3 : ℤ) from ⟨1, rfl⟩).pow (n := H))
  by_cases he : Odd (z % (3^H))
  · exact ⟨_, hl, by omega, he, Int.mod_modEq _ _⟩
  · rw [Int.odd_iff] at he
    exact ⟨z % (3^H) + 3^H, by omega, by omega, Int.odd_iff.mpr (by omega),
      Int.add_modulus_modEq_iff.mpr (Int.mod_modEq _ _)⟩

theorem even_representative (hH : 1 ≤ H) (hz : z ≡ 1 [ZMOD 3]) :
    ∃ y : ℤ, 0 < y ∧ y < 2*3^H ∧ Even y ∧ y ≡ z [ZMOD 3^H] := by
  have hn : ¬ (3 : ℤ) ∣ z := fun h => (by omega : ¬ (3 : ℤ) ∣ 1) (hz.dvd_iff.mp h)
  obtain ⟨hl, hu⟩ := unit_representative hH hn
  have ho := Int.odd_iff.mp ((show Odd (3 : ℤ) from ⟨1, rfl⟩).pow (n := H))
  by_cases he : Even (z % (3^H))
  · exact ⟨_, hl, by omega, he, Int.mod_modEq _ _⟩
  · rw [Int.even_iff] at he
    exact ⟨z % (3^H) + 3^H, by omega, by omega, Int.even_iff.mpr (by omega),
      Int.add_modulus_modEq_iff.mpr (Int.mod_modEq _ _)⟩

theorem even_root (hN : ¬ 3 ∣ N) (hH : 1 ≤ H) (hz : z ≡ 1 [ZMOD 3]) :
    ∃ y : ℤ, 0 < y ∧ y < 2*3^H ∧ Even y ∧ y ≡ 1 [ZMOD 3] ∧ y^N ≡ z [ZMOD 3^H] := by
  obtain ⟨x, hx, he⟩ := hensel_root hN hH hz
  obtain ⟨y, hl, hu, hy, hm⟩ := even_representative hH hx
  exact ⟨y, hl, hu, hy, (Int.ModEq.of_dvd (dvd_pow_self _ (by omega : H ≠ 0)) hm).trans hx,
    (hm.pow N).trans he⟩

/-! ### Small cyclotomic factors -/

/-- At odd `m` the bound uses the smaller integral exponent `m / 2`. -/
def Small (m : ℕ) (x : ℤ) : Prop :=
  0 < x ∧ Odd x ∧ ¬ (3 : ℤ) ∣ x ∧ x ≤ (3 : ℤ)^(m/2)

/-- A bounded product, recording multiplicity by a multiset. -/
def Packed (m n : ℕ) (x : ℤ) : Prop :=
  ∃ f : Multiset ℤ, f.card ≤ n ∧ (∀ y ∈ f, Small m y) ∧ f.prod = x

variable {c d : ℕ}

theorem Packed.single (h : Small m x) : Packed m 1 x :=
  ⟨{x}, by simp, by simpa using h, by simp⟩

theorem Packed.one (m : ℕ) : Packed m 0 1 := ⟨0, le_rfl, by simp, by simp⟩

theorem Packed.mono (h : Packed m c x) (hle : c ≤ d) : Packed m d x := by
  obtain ⟨f, hf, hs, hp⟩ := h
  exact ⟨f, hf.trans hle, hs, hp⟩

theorem Packed.mul (hx : Packed m c x) (hy : Packed m d y) : Packed m (c+d) (x*y) := by
  obtain ⟨f, hf, hs, rfl⟩ := hx
  obtain ⟨g, hg, ht, rfl⟩ := hy
  refine ⟨f+g, ?_, ?_, Multiset.prod_add _ _⟩
  · rw [Multiset.card_add]
    omega
  · intro z hz
    exact (Multiset.mem_add.mp hz).elim (hs z) (ht z)

theorem Packed.pow (hx : Packed m c x) (q : ℕ) : Packed m (q*c) (x^q) := by
  induction q with
  | zero => rw [zero_mul, pow_zero]; exact Packed.one _
  | succ q ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul hx

theorem Packed.bounds (hx : Packed m c x) :
    0 < x ∧ Odd x ∧ x ≤ ((3 : ℤ)^(m/2))^c := by
  obtain ⟨f, hcard, hall, rfl⟩ := hx
  have h : 0 < f.prod ∧ Odd f.prod ∧ f.prod ≤ ((3 : ℤ)^(m/2))^f.card := by
    clear hcard
    induction f using Multiset.induction_on with
    | empty => simp
    | cons a f ih =>
      have ha := hall a (Multiset.mem_cons_self _ _)
      obtain ⟨hp, ho, hu⟩ := ih (fun y hy => hall y (Multiset.mem_cons_of_mem hy))
      rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact ⟨mul_pos ha.1 hp, ha.2.1.mul ho,
        mul_le_mul ha.2.2.2 hu hp.le (ha.1.le.trans ha.2.2.2)⟩
  exact ⟨h.1, h.2.1, h.2.2.trans (pow_le_pow_right₀ (one_le_pow₀ (by omega)) hcard)⟩

noncomputable def phiValue (n : ℕ) (x : ℤ) : ℤ := Polynomial.eval x (Polynomial.cyclotomic n ℤ)

theorem phi_pos (n : ℕ) (hx : 1 < x) : 0 < phiValue n x :=
  Polynomial.cyclotomic_pos' n hx

theorem phi_le (n : ℕ) (hx : 1 < x) : phiValue n x ≤ (x+1)^n.totient := by
  have h := Polynomial.cyclotomic_eval_le_add_one_pow_totient
    (by exact_mod_cast hx : 1 < (x : ℝ)) n
  have he : Polynomial.eval (x : ℝ) (Polynomial.cyclotomic n ℝ) = (phiValue n x : ℝ) :=
    Polynomial.cyclotomic.eval_apply x n (Int.castRingHom ℝ)
  rw [he] at h
  exact_mod_cast h

theorem phi_prod (hN : 0 < N) (x : ℤ) :
    (∏ e ∈ N.divisors, phiValue e x) = x^N-1 := by
  have h := congrArg (Polynomial.eval x) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hN ℤ)
  rw [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at h
  exact h

lemma factor_not_dvd {q : ℤ} (hN : 0 < N) (hq : ¬ q ∣ 1)
    (hx : q ∣ x) (he : y ∣ x^N-1) : ¬ q ∣ y := by
  intro h
  have hd := dvd_sub (dvd_pow hx hN.ne') (dvd_trans h he)
  rw [sub_sub_cancel] at hd
  exact hq hd

theorem phi_small (hN : 0 < N) (hx : 1 < x) (heven : Even x) (hthree : (3 : ℤ) ∣ x)
    (hb : (x+1)^N.totient ≤ (3 : ℤ)^(m/2)) {e : ℕ} (he : e ∈ N.divisors) :
    Small m (phiValue e x) := by
  have hdiv : phiValue e x ∣ x^N-1 := by
    rw [← phi_prod hN]
    exact dvd_prod_of_mem _ he
  have hp := Nat.le_of_dvd (Nat.totient_pos.mpr hN)
    (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors he))
  have hodd : Odd (phiValue e x) := by
    rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    exact factor_not_dvd hN (by omega) (even_iff_two_dvd.mp heven) hdiv
  exact ⟨phi_pos e hx, hodd, factor_not_dvd hN (by omega) hthree hdiv,
    (phi_le e hx).trans ((pow_le_pow_right₀ (by omega) hp).trans hb)⟩

theorem packed_power_sub_one (hN : 0 < N) (hx : 1 < x)
    (heven : Even x) (hthree : (3 : ℤ) ∣ x)
    (hb : (x+1)^N.totient ≤ (3 : ℤ)^(m/2)) : Packed m N (x^N-1) := by
  refine ⟨N.divisors.val.map (fun e => phiValue e x), ?_, ?_, ?_⟩
  · rw [Multiset.card_map]
    exact Nat.card_divisors_le_self N
  · intro y hy
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hy
    exact phi_small hN hx heven hthree hb he
  · rw [← prod_eq_multiset_prod]
    exact phi_prod hN x

/-! ### Parameters and digit sizes -/

/-- Block width, always a multiple of N. -/
def width (N m : ℕ) : ℕ := N * (m / (4 * N * N.totient))

structure Bounds (N L m H : ℕ) : Prop where
  npos : 0 < N
  unit : ¬ 3 ∣ N
  length : 8 * L * N.totient ≤ N
  large : 8 * N * N.totient ≤ m
  hpos : 1 ≤ H
  divisor : N ∣ H
  lower : m ≤ 8 * H * N.totient
  upper : 4 * H * N.totient ≤ m

theorem width_bounds (hN : ¬ 3 ∣ N) (hL : 8 * L * N.totient ≤ N)
    (hm : 8 * N * N.totient ≤ m) : Bounds N L m (width N m) := by
  have hn : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hN (dvd_zero _))
  have ht := Nat.totient_pos.mpr hn
  have hq : 0 < 4*N*N.totient := Nat.mul_pos (Nat.mul_pos (by omega) hn) ht
  have hd := Nat.lt_mul_div_succ m hq
  have hu := Nat.div_mul_le_self m (4*N*N.totient)
  have hh : 1 ≤ m / (4*N*N.totient) := by
    rw [Nat.le_div_iff_mul_le hq, one_mul]
    nlinarith only [hm, hq]
  refine ⟨hn, hN, hL, hm, Nat.mul_pos hn hh, dvd_mul_right _ _, ?_, ?_⟩
  · unfold width
    nlinarith only [hd, hm]
  · unfold width
    nlinarith only [hu]

theorem Bounds.cover (h : Bounds N L m H) : L*m ≤ N*H := by
  have ht := Nat.totient_pos.mpr h.npos
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 8*N.totient)
  calc
    _ = 8*L*N.totient*m := by ring
    _ ≤ N*m := Nat.mul_le_mul_right _ h.length
    _ ≤ N*(8*H*N.totient) := Nat.mul_le_mul_left _ h.lower
    _ = _ := by ring

theorem Bounds.first_size (h : Bounds N L m H) : H+1 ≤ m/2 := by
  have ht : 1 ≤ N.totient := Nat.totient_pos.mpr h.npos
  have hl := h.hpos
  have hd := Nat.mul_le_mul_left H ht
  have hu := h.upper
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
  nlinarith

theorem Bounds.exponent (h : Bounds N L m H) (hj : j < L*m) :
    (j/N + H + 1) * N.totient ≤ m/2 := by
  have hl : 8*(j/N)*N.totient ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ h.npos
    calc
      _ = 8*(j/N*N)*N.totient := by ring
      _ ≤ 8*(L*m)*N.totient :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((Nat.div_mul_le_self j N).trans hj.le))
      _ = (8*L*N.totient)*m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h.length
  have hp : 8*N.totient ≤ m := by
    have hn : 1 ≤ N := h.npos
    nlinarith only [h.large, Nat.mul_le_mul_right N.totient hn]
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
  nlinarith only [hl, hp, h.upper]

/-- An even digit representative used in a correction. -/
def EvenDigit (H : ℕ) (y : ℤ) : Prop := 0 < y ∧ y < 2 * 3^H ∧ Even y

def point (N j : ℕ) (y : ℤ) : ℤ := 3^(j/N) * y

theorem point_power (hd : N ∣ j) (y : ℤ) : (point N j y)^N = 3^j * y^N := by
  rw [point, mul_pow, ← pow_mul, Nat.div_mul_cancel hd]

theorem point_size (h : Bounds N L m H) (hj : j < L*m) (hy : EvenDigit H y) :
    (point N j y + 1)^N.totient ≤ (3 : ℤ)^(m/2) := by
  have hp := pow_pos (by omega : 0 < (3 : ℤ)) (j/N)
  have hm := mul_lt_mul_of_pos_left hy.2.1 hp
  have hx : point N j y + 1 ≤ (3 : ℤ)^(j/N+H+1) := by
    rw [point, pow_succ, pow_add]
    nlinarith only [hm, mul_pos hp (pow_pos (by omega : 0 < (3 : ℤ)) H)]
  have hpos : 0 < point N j y := mul_pos hp hy.1
  apply (pow_le_pow_left₀ (by omega) hx N.totient).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by omega) (h.exponent hj)

theorem packed_point (h : Bounds N L m H) (hj : j < L*m) (hlo : H ≤ j)
    (hd : N ∣ j) (hy : EvenDigit H y) :
    Packed m N ((point N j y)^N - 1) := by
  have hh := h.hpos
  have hq : j/N ≠ 0 := by
    intro he
    have := Nat.div_mul_cancel hd
    rw [he, zero_mul] at this
    omega
  have hp : 0 < point N j y := mul_pos (pow_pos (by omega) _) hy.1
  have he : Even (point N j y) := hy.2.2.mul_left _
  have hx : 1 < point N j y := by
    rw [Int.even_iff] at he
    omega
  have ht : (3 : ℤ) ∣ point N j y := dvd_mul_of_dvd_left (dvd_pow_self _ hq) _
  exact packed_power_sub_one h.npos hx he ht (point_size h hj hy)

theorem packed_initial (h : Bounds N L m H) (hz : ¬ (3 : ℤ) ∣ z) :
    ∃ P : ℤ, Packed m 1 P ∧ P ≡ z [ZMOD 3^H] := by
  obtain ⟨P, hp, hu, ho, he⟩ := odd_representative h.hpos hz
  have h3 := Int.ModEq.of_dvd (dvd_pow_self (3 : ℤ) (Nat.ne_of_gt h.hpos)) he
  have hb : P ≤ (3 : ℤ)^(m/2) := by
    apply le_trans _ (pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ 3) h.first_size)
    rw [pow_succ]
    omega
  exact ⟨P, Packed.single ⟨hp, ho, fun h => hz (h3.dvd_iff.mp h), hb⟩, he⟩

/-! ### One correction of width H -/

/-- The first `q` equal digits and one final digit give a batch of
two, four or six factors before cyclotomic factorization. -/
lemma choose_batch (v : ℤ) :
    ∃ q : ℕ, q ≤ 5 ∧ Odd q ∧ -v-(q : ℤ) ≡ 1 [ZMOD 3] := by
  rcases (by omega : v % 3 = 1 ∨ v % 3 = 0 ∨ v % 3 = 2) with h | h | h
  · exact ⟨1, by omega, ⟨0, rfl⟩, by rw [Int.ModEq]; omega⟩
  · exact ⟨5, by omega, ⟨2, rfl⟩, by rw [Int.ModEq]; omega⟩
  · exact ⟨3, by omega, ⟨1, rfl⟩, by rw [Int.ModEq]; omega⟩

theorem correction_digits (hN : ¬ 3 ∣ N) (hH : 1 ≤ H) (v : ℤ) :
    ∃ (q : ℕ) (t y : ℤ), q ≤ 5 ∧ Odd q ∧ EvenDigit H t ∧ EvenDigit H y ∧
      t ≡ 1 [ZMOD 3^H] ∧ y ≡ 1 [ZMOD 3] ∧
      (q : ℤ)*t^N + y^N ≡ -v [ZMOD 3^H] := by
  obtain ⟨q, hq, ho, hv⟩ := choose_batch v
  obtain ⟨t, ht, htu, hte, ht1⟩ := even_representative hH (Int.ModEq.refl (n := 3) 1)
  obtain ⟨y, hy, hyu, hye, hy1, he⟩ := even_root hN hH hv
  refine ⟨q, t, y, hq, ho, ⟨ht, htu, hte⟩, ⟨hy, hyu, hye⟩, ht1, hy1, ?_⟩
  have h := ((ht1.pow N).mul_left (q : ℤ)).add he
  rwa [one_pow, mul_one, add_sub_cancel] at h

def batch (N j q : ℕ) (t y : ℤ) : ℤ :=
  ((point N j t)^N-1)^q * ((point N j y)^N-1)

/-- After multiplication, the quadratic error terms have disappeared
modulo `3^(j+H)`. The odd value of `q` accounts for both minus signs. -/
theorem batch_congruence {q : ℕ} {t : ℤ} (hstep : H ≤ j) (hd : N ∣ j) (ho : Odd q)
    (hs : (q : ℤ)*t^N + y^N ≡ -v [ZMOD 3^H]) :
    batch N j q t y ≡ 1 + 3^j*v [ZMOD 3^(j+H)] := by
  have hM := pow_dvd_pow (3 : ℤ) hstep
  have hlin := first_order_pow hM (Int.ModEq.refl 1) (-(t^N)) q
  rw [one_pow] at hlin
  have hv : (q : ℤ)*(-(t^N)) + -(y^N) ≡ v [ZMOD 3^H] := by
    have hh := hs.neg
    rwa [neg_add, ← mul_neg, neg_neg] at hh
  rw [batch, point_power hd, point_power hd,
    show (3 : ℤ)^j*t^N-1 = -(1+3^j*(-(t^N))) by ring,
    show (3 : ℤ)^j*y^N-1 = -(1+3^j*(-(y^N))) by ring, ho.neg_pow, neg_mul_neg, pow_add]
  exact ((hlin.mul_right _).trans (first_order_mul hM _ _)).trans
    ((hv.mul_left' (c := (3 : ℤ)^j)).add_left 1)

/-- The batch can be represented by at most six times N small factors. -/
theorem correction (h : Bounds N L m H) (hj : j < L*m) (hstep : H ≤ j)
    (hd : N ∣ j) (v : ℤ) :
    ∃ R : ℤ, Packed m (6*N) R ∧ R ≡ 1+3^j*v [ZMOD 3^(j+H)] := by
  obtain ⟨q, t, y, hq, ho, ht, hy, _, _, hs⟩ := correction_digits h.unit h.hpos v
  have hp := (packed_point h hj hstep hd ht).pow q
  have hp' := packed_point h hj hstep hd hy
  have hc : q*N+N ≤ 6*N := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨batch N j q t y, (hp.mul hp').mono hc, batch_congruence hstep hd ho hs⟩

theorem solve_unit (hp : 0 < P) (h3 : ¬ (3 : ℤ) ∣ P) (H : ℕ) (e : ℤ) :
    ∃ v : ℤ, P*v ≡ e [ZMOD 3^H] := by
  have hn : ¬ 3 ∣ P.toNat := by
    intro h
    have ht := Int.natCast_dvd_natCast.mpr h
    rw [Int.toNat_of_nonneg hp.le] at ht
    exact h3 ht
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm.pow_right H
  obtain ⟨u, hu⟩ := Int.mod_coprime hc
  rw [Int.toNat_of_nonneg hp.le, Int.natCast_pow, Nat.cast_ofNat] at hu
  refine ⟨u*e, ?_⟩
  rw [← mul_assoc]
  simpa only [one_mul] using hu.mul_right e

theorem lift_product (h : Bounds N L m H) (hj : j < L*m) (hstep : H ≤ j)
    (hd : N ∣ j) (hz : ¬ (3 : ℤ) ∣ z) (hp : Packed m c P)
    (hprev : P ≡ z [ZMOD 3^j]) :
    ∃ P' : ℤ, Packed m (c+6*N) P' ∧ P' ≡ z [ZMOD 3^(j+H)] := by
  have hjp : 0 < j := lt_of_lt_of_le h.hpos hstep
  have h3 : ¬ (3 : ℤ) ∣ P :=
    fun hh => hz ((Int.ModEq.of_dvd (dvd_pow_self _ hjp.ne') hprev).dvd_iff.mp hh)
  obtain ⟨e, he⟩ := Int.modEq_iff_add_fac.mp hprev
  obtain ⟨v, hv⟩ := solve_unit hp.bounds.1 h3 H e
  obtain ⟨R, hR, hc⟩ := correction h hj hstep hd v
  refine ⟨P*R, hp.mul hR, (hc.mul_left P).trans ?_⟩
  rw [he, pow_add, mul_add, mul_one, mul_left_comm P]
  exact (hv.mul_left' (c := (3 : ℤ)^j)).add_left _

/-! ### Iteration and the explicit product bound -/

def count (N : ℕ) : ℕ := 1+6*N^2

theorem successive_products (h : Bounds N L m H) (hs : s ≤ L*m)
    (hz : ¬ (3 : ℤ) ∣ z) (q : ℕ) :
    ∃ P : ℤ, Packed m (1+q*(6*N)) P ∧ P ≡ z [ZMOD 3^(min ((q+1)*H) s)] := by
  induction q with
  | zero =>
    obtain ⟨P, hp, he⟩ := packed_initial h hz
    rw [zero_mul, add_zero, zero_add, one_mul]
    exact ⟨P, hp, Int.ModEq.of_dvd (pow_dvd_pow _ (min_le_left _ _)) he⟩
  | succ q ih =>
    obtain ⟨P, hp, he⟩ := ih
    rw [Nat.succ_mul q (6*N), ← add_assoc]
    by_cases hj : (q+1)*H < s
    · rw [min_eq_left hj.le] at he
      have hh := Nat.mul_le_mul_right H (by omega : 1 ≤ q+1)
      rw [one_mul] at hh
      obtain ⟨P', hp', he'⟩ := lift_product h (hj.trans_le hs) hh
        (dvd_mul_of_dvd_right h.divisor _) hz hp he
      rw [Nat.succ_mul (q+1) H]
      exact ⟨P', hp', Int.ModEq.of_dvd (pow_dvd_pow _ (min_le_left _ _)) he'⟩
    · rw [min_eq_right (le_of_not_gt hj)] at he
      exact ⟨P, hp.mono (Nat.le_add_right _ _),
        Int.ModEq.of_dvd (pow_dvd_pow _ (min_le_right _ _)) he⟩

/-- At most `1 + 6 N²` positive odd factors, each coprime to three and at
most `3^(m/2)`. Neither evenness nor squarefreeness of N is required here. -/
theorem unit_product (hN : ¬ 3 ∣ N) (hL : 8 * L * N.totient ≤ N)
    (hm : 8 * N * N.totient ≤ m) (hs : s ≤ L*m) (hz : ¬ (3 : ℤ) ∣ z) :
    ∃ P : ℤ, Packed m (count N) P ∧ P ≡ z [ZMOD 3^s] := by
  have h := width_bounds hN hL hm
  obtain ⟨P, hp, he⟩ := successive_products h hs hz N
  have ht := h.cover
  rw [Nat.succ_mul, min_eq_right (by omega)] at he
  rw [show 1+N*(6*N) = count N by unfold count; ring] at hp
  exact ⟨P, hp, he⟩

theorem unit_product_explicit (hN : ¬ 3 ∣ N) (hL : 8 * L * N.totient ≤ N)
    (hm : 8 * N * N.totient ≤ m) (hs : s ≤ L*m) (hz : ¬ (3 : ℤ) ∣ z) :
    ∃ f : Multiset ℤ, f.card ≤ 1+6*N^2 ∧
      (∀ y ∈ f, 0 < y ∧ Odd y ∧ ¬ (3 : ℤ) ∣ y ∧ y ≤ (3 : ℤ)^(m/2)) ∧
      f.prod ≡ z [ZMOD 3^s] := by
  obtain ⟨P, ⟨f, hc, hall, rfl⟩, he⟩ := unit_product hN hL hm hs hz
  exact ⟨f, hc, hall, he⟩

/-! ### Nonunit residues and signed integer quotients -/

theorem split_power (s : ℕ) (z : ℤ) :
    (3 : ℤ)^s ∣ z ∨ ∃ k : ℕ, k < s ∧ ∃ w : ℤ, ¬ (3 : ℤ) ∣ w ∧ z = 3^k*w := by
  induction s generalizing z with
  | zero => exact Or.inl (by simp)
  | succ s ih =>
    by_cases hd : (3 : ℤ) ∣ z
    · obtain ⟨w, rfl⟩ := hd
      rcases ih w with hw | ⟨k, hk, u, hu, rfl⟩
      · exact Or.inl (by rw [pow_succ']; exact mul_dvd_mul_left _ hw)
      · exact Or.inr ⟨k+1, by omega, u, hu, by rw [pow_succ', mul_assoc]⟩
    · exact Or.inr ⟨0, by omega, z, hd, by simp⟩

/-- Base of an ordinary digit and of a whole block. -/
def base (m : ℕ) : ℤ := 3^m
def radix (L m : ℕ) : ℤ := 3^(L*m)

lemma radix_eq (L m : ℕ) : radix L m = (base m)^L := by
  rw [radix, base, Nat.mul_comm, pow_mul]

lemma base_ge_two (hm : 1 ≤ m) : 2 ≤ base m := by
  have h := pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ 3) hm
  rw [pow_one] at h
  exact le_trans (by omega : (2 : ℤ) ≤ 3) h

lemma radix_ge_two (hL : 1 ≤ L) (hm : 1 ≤ m) : 2 ≤ radix L m :=
  base_ge_two (Nat.mul_pos hL hm)

/-- A zero block is omitted. A nonzero one separates off a power of three
and uses the small-unit product for the remaining residue. -/
def Block (N L m : ℕ) (x : ℤ) : Prop :=
  x = 0 ∨ ∃ k : ℕ, k < L*m ∧ ∃ P : ℤ, Packed m (count N) P ∧ x = 3^k*P

theorem block_exists (hN : ¬ 3 ∣ N) (hL : 8 * L * N.totient ≤ N)
    (hm : 8 * N * N.totient ≤ m) (z : ℤ) :
    ∃ x : ℤ, Block N L m x ∧ x ≡ z [ZMOD radix L m] := by
  rcases split_power (L*m) z with hd | ⟨k, hk, w, hw, rfl⟩
  · exact ⟨0, Or.inl rfl, hd.zero_modEq_int⟩
  · obtain ⟨P, hp, he⟩ := unit_product hN hL hm (Nat.sub_le (L*m) k) hw
    refine ⟨3^k*P, Or.inr ⟨k, hk, P, hp, rfl⟩, ?_⟩
    have h := he.mul_left' (c := (3 : ℤ)^k)
    rw [← pow_add, Nat.add_sub_of_le hk.le] at h
    exact h

theorem Block.bounds (hx : Block N L m x) :
    0 ≤ x ∧ (x ≠ 0 → Odd x) ∧ x ≤ radix L m * (base m)^(count N) := by
  have hb : 0 < base m := pow_pos (by omega) _
  have hr : 0 < radix L m := pow_pos (by omega) _
  rcases hx with rfl | ⟨k, hk, P, hp, rfl⟩
  · exact ⟨le_rfl, fun h => False.elim (h rfl), mul_nonneg hr.le (pow_nonneg hb.le _)⟩
  obtain ⟨hpos, ho, hle⟩ := hp.bounds
  have hsmall : (3 : ℤ)^(m/2) ≤ base m := pow_le_pow_right₀ (by omega) (by omega)
  have hmid := hle.trans (pow_le_pow_left₀ (pow_nonneg (by omega) _) hsmall _)
  have he : (3 : ℤ)^k ≤ radix L m := pow_le_pow_right₀ (by omega) hk.le
  exact ⟨mul_nonneg (pow_nonneg (by omega) _) hpos.le,
    fun _ => (show Odd (3 : ℤ) from ⟨1, rfl⟩).pow.mul ho,
    mul_le_mul he hmid hpos.le hr.le⟩

/-- Quotient and remainder on the exponent give the factored form of
each nonzero increment, including its position in the block expansion. -/
theorem Block.position {x : ℤ} (hx : Block N L m x) (hn : x ≠ 0) (hm : 1 ≤ m) (i : ℕ) :
    ∃ b e : ℕ, b < L ∧ e < m ∧ ∃ P : ℤ, Packed m (count N) P ∧
      (radix L m)^i * x = (base m)^(L*i+b) * 3^e * P := by
  obtain ⟨k, hk, P, hp, rfl⟩ := hx.resolve_left hn
  refine ⟨k/m, k%m, (Nat.div_lt_iff_lt_mul hm).mpr hk, Nat.mod_lt _ hm, P, hp, ?_⟩
  have he : (3 : ℤ)^k = (base m)^(k/m) * 3^(k%m) := by
    rw [base, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [he, radix_eq, ← pow_mul, pow_add]
  ring

/-! ### Combining the blocks -/

variable {D : ℕ}

def lowPart (L m : ℕ) (b : Fin D → ℤ) : ℤ :=
  ∑ i, (radix L m)^i.val * b i

lemma lowPart_cons (L m : ℕ) (x : ℤ) (b : Fin D → ℤ) :
    lowPart L m (Fin.cons x b) = x + radix L m * lowPart L m b := by
  unfold lowPart
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, Fin.cons_zero, one_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Fin.cons_succ, Fin.val_succ, pow_succ', mul_assoc]

/-- A representation with exactly D block positions. Zero entries retain
their positions, and the last quotient is a signed integer. -/
theorem block_expansion (hN : ¬ 3 ∣ N) (hL : 8 * L * N.totient ≤ N)
    (hm : 8 * N * N.totient ≤ m) (D : ℕ) (z : ℤ) :
    ∃ (b : Fin D → ℤ) (t : ℤ), (∀ i, Block N L m (b i)) ∧
      z = lowPart L m b + (radix L m)^D*t := by
  induction D generalizing z with
  | zero => exact ⟨fun _ => 0, z, fun i => Fin.elim0 i, by simp [lowPart]⟩
  | succ D ih =>
    obtain ⟨x, hx, he⟩ := block_exists hN hL hm z
    obtain ⟨q, hq⟩ := Int.modEq_iff_add_fac.mp he
    obtain ⟨b, t, hb, ht⟩ := ih q
    refine ⟨Fin.cons x b, t, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hx
      | succ i => simpa only [Fin.cons_succ] using hb i
    · rw [hq, ht, lowPart_cons, pow_succ]
      ring

theorem lowPart_bounds (hL : 1 ≤ L) (hm : 1 ≤ m) {b : Fin D → ℤ}
    (hb : ∀ i, Block N L m (b i)) :
    0 ≤ lowPart L m b ∧
    lowPart L m b ≤ ((radix L m)^D-1)*(2*(base m)^(count N)) := by
  have hr := radix_ge_two hL hm
  have hc : 0 ≤ (base m)^(count N) := pow_nonneg (by have := base_ge_two hm; omega) _
  induction D with
  | zero => simp [lowPart]
  | succ D ih =>
    obtain ⟨x, b, rfl⟩ := Fin.exists_cons b
    have hx : Block N L m x := by simpa only [Fin.cons_zero] using hb 0
    have ht : ∀ i, Block N L m (b i) := fun i => by
      simpa only [Fin.cons_succ] using hb i.succ
    obtain ⟨hn, hu⟩ := ih ht
    rw [lowPart_cons, pow_succ]
    refine ⟨add_nonneg hx.bounds.1 (mul_nonneg (by omega) hn), ?_⟩
    nlinarith only [hx.bounds.2.2,
      mul_le_mul_of_nonneg_left hu (by omega : 0 ≤ radix L m),
      mul_nonneg (show 0 ≤ radix L m - 2 by omega) hc]

/-- For an initially nonnegative integer strictly below `R^D`, positivity
of the lower blocks forces a nonpositive high quotient. -/
theorem terminal_bound (hL : 1 ≤ L) (hm : 1 ≤ m) {b : Fin D → ℤ} {t : ℤ}
    (hb : ∀ i, Block N L m (b i)) (he : z = lowPart L m b + (radix L m)^D*t)
    (hz : 0 ≤ z) (hu : z < (radix L m)^D) :
    0 ≤ -t ∧ -t ≤ 2*(base m)^(count N) ∧ |t| ≤ (base m)^(count N+1) := by
  obtain ⟨hn, hl⟩ := lowPart_bounds hL hm hb
  have hp : 0 < (radix L m)^D := by omega
  have hy := base_ge_two hm
  have hc : 0 ≤ (base m)^(count N) := pow_nonneg (by omega) _
  have ht : t < 1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [mul_one]
    omega
  have hd : -t ≤ 2*(base m)^(count N) := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hz, he, hl, hc]
  refine ⟨by omega, hd, ?_⟩
  rw [abs_of_nonpos (by omega : t ≤ 0), pow_succ']
  exact hd.trans (mul_le_mul_of_nonneg_right hy hc)

theorem blocks_with_bound (hN : ¬ 3 ∣ N) (hL : 8 * L * N.totient ≤ N)
    (hm : 8 * N * N.totient ≤ m) (hLp : 1 ≤ L) (hmp : 1 ≤ m)
    (hz : 0 ≤ z) (hu : z < (radix L m)^D) :
    ∃ (b : Fin D → ℤ) (t : ℤ), (∀ i, Block N L m (b i)) ∧
      z = lowPart L m b + (radix L m)^D*t ∧
      0 ≤ -t ∧ -t ≤ 2*(base m)^(count N) ∧ |t| ≤ (base m)^(count N+1) := by
  obtain ⟨b, t, hb, he⟩ := block_expansion hN hL hm D z
  exact ⟨b, t, hb, he, terminal_bound hLp hmp hb he hz hu⟩

/-! ### Short sums of signed odd products -/

/-- Here factors may contain powers of three. Their common bound is Y. -/
def Factors (m c : ℕ) (x : ℤ) : Prop :=
  ∃ f : Multiset ℤ, f.card ≤ c ∧ (∀ y ∈ f, 0 < y ∧ Odd y ∧ y ≤ base m) ∧ f.prod = x

theorem Factors.mono (h : Factors m c x) (hcd : c ≤ d) : Factors m d x := by
  obtain ⟨f, hc, hf, hp⟩ := h
  exact ⟨f, hc.trans hcd, hf, hp⟩

theorem Factors.pos_odd (h : Factors m c x) : 0 < x ∧ Odd x := by
  obtain ⟨f, hc, hf, rfl⟩ := h
  clear hc
  induction f using Multiset.induction_on with
  | empty => simp
  | cons a f ih =>
    have ha := hf a (Multiset.mem_cons_self _ _)
    obtain ⟨hp, ho⟩ := ih (fun y hy => hf y (Multiset.mem_cons_of_mem hy))
    rw [Multiset.prod_cons]
    exact ⟨mul_pos ha.1 hp, ha.2.1.mul ho⟩

theorem factors_with_power (k : ℕ) (hx : 0 < x) (ho : Odd x) (hu : x ≤ base m)
    (hp : Packed m c P) : Factors m (k+1+c) ((base m)^k*x*P) := by
  obtain ⟨f, hc, hf, rfl⟩ := hp
  refine ⟨Multiset.replicate k (base m) + (x ::ₘ f), ?_, ?_, ?_⟩
  · rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_cons]
    omega
  · intro y hy
    rcases Multiset.mem_add.mp hy with h | h
    · rw [Multiset.eq_of_mem_replicate h]
      exact ⟨pow_pos (by omega) _, (show Odd (3 : ℤ) from ⟨1, rfl⟩).pow, le_rfl⟩
    rcases Multiset.mem_cons.mp h with rfl | h
    · exact ⟨hx, ho, hu⟩
    have hsmall : (3 : ℤ)^(m/2) ≤ base m := pow_le_pow_right₀ (by omega) (by omega)
    exact ⟨(hf y h).1, (hf y h).2.1, (hf y h).2.2.2.trans hsmall⟩
  · rw [Multiset.prod_add, Multiset.prod_replicate, Multiset.prod_cons, mul_assoc]

lemma factors_digit (k : ℕ) (hx : 0 < x) (ho : Odd x) (hu : x ≤ base m) :
    Factors m (k+1) ((base m)^k*x) := by
  simpa only [add_zero, mul_one] using factors_with_power k hx ho hu (Packed.one m)

theorem Block.factors (hx : Block N L m x) (hn : x ≠ 0) (hm : 1 ≤ m) (i : Fin D) :
    Factors m (L*D + count N) ((radix L m)^i.val*x) := by
  obtain ⟨b, e, hb, he, P, hp, hu⟩ := hx.position hn hm i.val
  have hy : (3 : ℤ)^e ≤ base m := pow_le_pow_right₀ (by omega) he.le
  have hcnt := Nat.mul_le_mul_left L i.isLt
  change L*(i.val+1) ≤ L*D at hcnt
  rw [Nat.mul_succ] at hcnt
  rw [hu]
  exact (factors_with_power _ (pow_pos (by omega) _)
    (show Odd ((3 : ℤ)^e) from (show Odd (3 : ℤ) from ⟨1, rfl⟩).pow) hy hp).mono (by omega)

theorem low_terms (hm : 1 ≤ m) {b : Fin D → ℤ} (hb : ∀ i, Block N L m (b i)) :
    ∃ f : Multiset ℤ, f.card ≤ D ∧ f.sum = lowPart L m b ∧
      ∀ x ∈ f, Factors m (L*D + count N) x := by
  let I := univ.filter fun i : Fin D => b i ≠ 0
  refine ⟨I.val.map (fun i => (radix L m)^i.val*b i), ?_, ?_, ?_⟩
  · rw [Multiset.card_map]
    change I.card ≤ D
    simpa only [Fintype.card_fin] using card_le_univ I
  · rw [← sum_eq_multiset_sum]
    unfold I lowPart
    apply sum_filter_of_ne
    intro i _ hn hz
    exact hn (by rw [hz, mul_zero])
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    have hmem : i ∈ I := hi
    exact (hb i).factors (mem_filter.mp hmem).2 hm i

/-- A positive even digit is split into the two odd digits `x-1` and one. -/
lemma digit_terms (k : ℕ) (hx : 0 ≤ x) (hu : x < base m) :
    ∃ f : Multiset ℤ, f.card ≤ 2 ∧ f.sum = (base m)^k*x ∧
      ∀ y ∈ f, Factors m (k+1) y := by
  by_cases hz : x = 0
  · exact ⟨0, by simp, by simp [hz], by simp⟩
  by_cases ho : Odd x
  · refine ⟨{(base m)^k*x}, by simp, by simp, ?_⟩
    simpa only [Multiset.mem_singleton, forall_eq] using factors_digit k (by omega) ho hu.le
  rw [Int.odd_iff] at ho
  refine ⟨(base m)^k*(x-1) ::ₘ {(base m)^k*1}, by simp, ?_, ?_⟩
  · rw [Multiset.sum_cons, Multiset.sum_singleton]
    ring
  · intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact factors_digit _ (by omega) (Int.odd_iff.mpr (by omega)) (by omega)
    · rw [Multiset.mem_singleton.mp hy]
      exact factors_digit _ (by omega) ⟨0, rfl⟩ (by omega)

theorem tail_terms (hm : 1 ≤ m) (n k : ℕ) (hz : 0 ≤ z) (hu : z < (base m)^n) :
    ∃ f : Multiset ℤ, f.card ≤ 2*n ∧ f.sum = (base m)^k*z ∧
      ∀ y ∈ f, Factors m (k+n) y := by
  have hy := base_ge_two hm
  have hp : 0 < base m := by omega
  induction n generalizing k z with
  | zero =>
    rw [pow_zero] at hu
    have he : z = 0 := by omega
    exact ⟨0, by simp, by simp [he], by simp⟩
  | succ n ih =>
    have hq : z / base m < (base m)^n := by
      rw [Int.ediv_lt_iff_lt_mul hp, ← pow_succ]
      exact hu
    obtain ⟨f, hf, he, hs⟩ := digit_terms k (Int.emod_nonneg z hp.ne') (Int.emod_lt_of_pos z hp)
    obtain ⟨g, hg, hg', ht⟩ := ih (k+1) (Int.ediv_nonneg hz hp.le) hq
    refine ⟨f+g, ?_, ?_, ?_⟩
    · rw [Multiset.card_add]
      omega
    · rw [Multiset.sum_add, he, hg', pow_succ]
      calc
        _ = (base m)^k * (base m * (z/base m) + z%base m) := by ring
        _ = _ := by rw [Int.mul_ediv_add_emod]
    · intro y h
      rcases Multiset.mem_add.mp h with h | h
      · exact (hs y h).mono (by omega)
      · exact (ht y h).mono (by omega)

/-- Combine the two positive families with opposite signs. The bound on
multiplicative length is per summand. -/
lemma combine_terms (f g : Multiset ℤ) (hf : ∀ x ∈ f, Factors m c x)
    (hg : ∀ x ∈ g, Factors m c x) :
    ∃ δ : Multiset ℤ, δ.card = f.card + g.card ∧ δ.sum = f.sum - g.sum ∧
      (δ.map abs).sum = f.sum + g.sum ∧
      ∀ x ∈ δ, x ≠ 0 ∧ Odd x ∧ Factors m c |x| := by
  refine ⟨f + g.map (fun x => -x), by simp, ?_, ?_, ?_⟩
  · have he : (g.map (fun x => -x)).sum = -g.sum := by
      have ht := Multiset.sum_map_neg (m := g) (f := id)
      rw [Multiset.map_id] at ht
      exact ht
    rw [Multiset.sum_add, he, sub_eq_add_neg]
  · have h1 : f.map abs = f.map id :=
      Multiset.map_congr rfl fun x hx => abs_of_pos (hf x hx).pos_odd.1
    have h2 : g.map (abs ∘ fun x => -x) = g.map id := by
      apply Multiset.map_congr rfl
      intro x hx
      rw [Function.comp_apply, abs_neg, abs_of_pos (hg x hx).pos_odd.1]
      rfl
    rw [Multiset.map_add, Multiset.map_map, h1, h2, Multiset.map_id, Multiset.map_id,
      Multiset.sum_add]
  · intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · obtain ⟨hp, ho⟩ := (hf x h).pos_odd
      exact ⟨hp.ne', ho, by rw [abs_of_pos hp]; exact hf x h⟩
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp h
      obtain ⟨hp, ho⟩ := (hg y hy).pos_odd
      exact ⟨neg_ne_zero.mpr hp.ne', ho.neg, by rw [abs_neg, abs_of_pos hp]; exact hg y hy⟩

/-- A signed sum of odd products. The last bound uses nonpositivity of
the terminal quotient and is slightly stronger than a factor five. -/
theorem signed_increments (hN : ¬ 3 ∣ N) (hL : 8 * L * N.totient ≤ N)
    (hm : 8 * N * N.totient ≤ m) (hLp : 1 ≤ L) (hmp : 1 ≤ m)
    (hz : 0 ≤ z) (hu : z < (radix L m)^D) :
    ∃ δ : Multiset ℤ, δ.sum = z ∧ δ.card ≤ D + 2*(count N+2) ∧
      (∀ x ∈ δ, x ≠ 0 ∧ Odd x ∧ Factors m (L*D+count N+2) |x|) ∧
      (δ.map abs).sum ≤ 4*(base m)^(L*D+count N) := by
  obtain ⟨b, t, hb, he, ht, htu, hab⟩ := blocks_with_bound hN hL hm hLp hmp hz hu
  obtain ⟨f, hf, hsum, hfac⟩ := low_terms hmp hb
  have hy := base_ge_two hmp
  have ht' : -t < (base m)^(count N+2) := by
    rw [abs_of_nonpos (by omega : t ≤ 0)] at hab
    exact hab.trans_lt (pow_lt_pow_right₀ (by omega) (by omega))
  obtain ⟨g, hg, hg', hgf⟩ := tail_terms hmp (count N+2) (L*D) ht ht'
  rw [pow_mul, ← radix_eq] at hg'
  obtain ⟨δ, hcard, hsum', habs, hmem⟩ := combine_terms (m := m) (c := L*D+count N+2) f g
    (fun x hx => (hfac x hx).mono (by omega)) (fun x hx => (hgf x hx).mono (by omega))
  refine ⟨δ, ?_, by omega, hmem, ?_⟩
  · rw [hsum', hsum, hg', mul_neg, sub_neg_eq_add, ← he]
  · have hr := radix_ge_two hLp hmp
    have hp := pow_nonneg (by omega : 0 ≤ radix L m) D
    have hc := pow_nonneg (by omega : 0 ≤ base m) (count N)
    have hl := (lowPart_bounds hLp hmp hb).2
    rw [habs, hsum, hg', pow_add, pow_mul, ← radix_eq]
    nlinarith only [hl, mul_le_mul_of_nonneg_left htu hp, hc]

/-- The ceiling block count expressed by ordinary integer division. -/
def blocks (d L : ℕ) : ℕ := (d+L-1)/L

theorem blocks_bounds (d : ℕ) (hL : 1 ≤ L) : d ≤ L*blocks d L ∧ L*blocks d L < d+L := by
  have hl := Nat.lt_mul_div_succ (d+L-1) hL
  have hu := Nat.div_mul_le_self (d+L-1) L
  rw [Nat.mul_succ] at hl
  rw [Nat.mul_comm] at hu
  unfold blocks
  omega

theorem signed_blocks (hN : ¬ 3 ∣ N) (hL : 8 * L * N.totient ≤ N)
    (hm : 8 * N * N.totient ≤ m) (hLp : 1 ≤ L) (hmp : 1 ≤ m)
    (hz : 0 ≤ z) (hu : z < (base m)^d) :
    ∃ δ : Multiset ℤ, δ.sum = z ∧ δ.card ≤ blocks d L + 2*(count N+2) ∧
      (∀ x ∈ δ, x ≠ 0 ∧ Odd x ∧ Factors m (d+L+count N+2) |x|) ∧
      (δ.map abs).sum ≤ 4*(base m)^(L*blocks d L+count N) := by
  obtain ⟨hl, hh⟩ := blocks_bounds d hLp
  have hy := base_ge_two hmp
  have htop : z < (radix L m)^(blocks d L) := by
    rw [radix_eq, ← pow_mul]
    exact hu.trans_le (pow_le_pow_right₀ (by omega) hl)
  obtain ⟨δ, he, hc, hf, hb⟩ := signed_increments hN hL hm hLp hmp hz htop
  refine ⟨δ, he, hc, fun x hx => ?_, hb⟩
  obtain ⟨hn, ho, hs⟩ := hf x hx
  exact ⟨hn, ho, hs.mono (by omega)⟩

/-! ### Order-independent endpoint bounds -/

/-- Prefix sums are bounded by the total variation in any ordering. -/
lemma abs_prefix (δ : List ℤ) (i : ℕ) : |(δ.take i).sum| ≤ (δ.map abs).sum := by
  induction δ generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    cases i with
    | zero =>
      have h := ih 0
      simp only [List.take_zero, List.sum_nil, abs_zero] at h ⊢
      exact add_nonneg (abs_nonneg _) h
    | succ i =>
      rw [List.take_succ_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add_right (ih i) _)

theorem endpoint_bounds {δ : List ℤ} (hL : 1 ≤ L) (hm : 1 ≤ m)
    (hu : (δ.map abs).sum ≤ 4*(base m)^(L*blocks d L+count N)) (i j : ℕ) :
    |(δ.take i).sum| < (base m)^(d+L+count N+4) ∧
    |(δ.take i).sum + (δ.take j).sum| < (base m)^(d+L+count N+4) := by
  have hy := base_ge_two hm
  have hl := (blocks_bounds d hL).2
  have hs := pow_le_pow_right₀ (by omega : 1 ≤ base m)
    (by omega : L*blocks d L+count N ≤ d+L+count N)
  have hp : 0 < (base m)^(d+L+count N) := pow_pos (by omega) _
  have hw : 8 < (base m)^4 :=
    lt_of_lt_of_le (by decide : (8 : ℤ) < 2^4) (pow_le_pow_left₀ (by omega) hy 4)
  have ht := mul_lt_mul_of_pos_left hw hp
  have hi := abs_prefix δ i
  have hj := abs_prefix δ j
  have ha := abs_add_le (δ.take i).sum (δ.take j).sum
  rw [pow_add (base m) (d+L+count N)]
  constructor <;> nlinarith only [ht, hi, hj, hu, ha, hs, hp]

/-- A list version with multiplicities, individual factorizations, and
endpoint bounds. The estimates do not depend on the order of the list. -/
theorem signed_schedule (hN : ¬ 3 ∣ N) (hL : 8 * L * N.totient ≤ N)
    (hm : 8 * N * N.totient ≤ m) (hLp : 1 ≤ L) (hmp : 1 ≤ m)
    (hz : 0 ≤ z) (hu : z < (base m)^d) :
    ∃ δ : List ℤ, δ.sum = z ∧ δ.length ≤ blocks d L + 2*(count N+2) ∧
      (∀ x ∈ δ, x ≠ 0 ∧ Odd x ∧ Factors m (d+L+count N+2) |x|) ∧
      (δ.map abs).sum ≤ 4*(base m)^(L*blocks d L+count N) ∧
      ∀ i j : ℕ, |(δ.take i).sum| < (base m)^(d+L+count N+4) ∧
        |(δ.take i).sum + (δ.take j).sum| < (base m)^(d+L+count N+4) := by
  obtain ⟨f, he, hc, hf, hb⟩ := signed_blocks hN hL hm hLp hmp hz hu
  have hs : (f.toList.map abs).sum ≤ 4*(base m)^(L*blocks d L+count N) := by
    rwa [Multiset.sum_map_toList]
  refine ⟨f.toList, ?_, ?_, ?_, hs, endpoint_bounds hLp hmp hs⟩
  · rwa [Multiset.sum_toList]
  · rwa [Multiset.length_toList]
  · exact fun x hx => hf x (Multiset.mem_toList.mp hx)

end ECIdentity.Cyclotomic

#print axioms ECIdentity.Cyclotomic.first_order_pow
#print axioms ECIdentity.Cyclotomic.first_order_mul
#print axioms ECIdentity.Cyclotomic.unique_linear_digit
#print axioms ECIdentity.Cyclotomic.hensel_digit
#print axioms ECIdentity.Cyclotomic.hensel_root
#print axioms ECIdentity.Cyclotomic.unit_representative
#print axioms ECIdentity.Cyclotomic.odd_representative
#print axioms ECIdentity.Cyclotomic.even_representative
#print axioms ECIdentity.Cyclotomic.even_root
#print axioms ECIdentity.Cyclotomic.Packed.single
#print axioms ECIdentity.Cyclotomic.Packed.one
#print axioms ECIdentity.Cyclotomic.Packed.mono
#print axioms ECIdentity.Cyclotomic.Packed.mul
#print axioms ECIdentity.Cyclotomic.Packed.pow
#print axioms ECIdentity.Cyclotomic.Packed.bounds
#print axioms ECIdentity.Cyclotomic.phi_pos
#print axioms ECIdentity.Cyclotomic.phi_le
#print axioms ECIdentity.Cyclotomic.phi_prod
#print axioms ECIdentity.Cyclotomic.factor_not_dvd
#print axioms ECIdentity.Cyclotomic.phi_small
#print axioms ECIdentity.Cyclotomic.packed_power_sub_one
#print axioms ECIdentity.Cyclotomic.width_bounds
#print axioms ECIdentity.Cyclotomic.Bounds.cover
#print axioms ECIdentity.Cyclotomic.Bounds.first_size
#print axioms ECIdentity.Cyclotomic.Bounds.exponent
#print axioms ECIdentity.Cyclotomic.point_power
#print axioms ECIdentity.Cyclotomic.point_size
#print axioms ECIdentity.Cyclotomic.packed_point
#print axioms ECIdentity.Cyclotomic.packed_initial
#print axioms ECIdentity.Cyclotomic.choose_batch
#print axioms ECIdentity.Cyclotomic.correction_digits
#print axioms ECIdentity.Cyclotomic.batch_congruence
#print axioms ECIdentity.Cyclotomic.correction
#print axioms ECIdentity.Cyclotomic.solve_unit
#print axioms ECIdentity.Cyclotomic.lift_product
#print axioms ECIdentity.Cyclotomic.successive_products
#print axioms ECIdentity.Cyclotomic.unit_product
#print axioms ECIdentity.Cyclotomic.unit_product_explicit
#print axioms ECIdentity.Cyclotomic.split_power
#print axioms ECIdentity.Cyclotomic.radix_eq
#print axioms ECIdentity.Cyclotomic.base_ge_two
#print axioms ECIdentity.Cyclotomic.radix_ge_two
#print axioms ECIdentity.Cyclotomic.block_exists
#print axioms ECIdentity.Cyclotomic.Block.bounds
#print axioms ECIdentity.Cyclotomic.Block.position
#print axioms ECIdentity.Cyclotomic.lowPart_cons
#print axioms ECIdentity.Cyclotomic.block_expansion
#print axioms ECIdentity.Cyclotomic.lowPart_bounds
#print axioms ECIdentity.Cyclotomic.terminal_bound
#print axioms ECIdentity.Cyclotomic.blocks_with_bound
#print axioms ECIdentity.Cyclotomic.Factors.mono
#print axioms ECIdentity.Cyclotomic.Factors.pos_odd
#print axioms ECIdentity.Cyclotomic.factors_with_power
#print axioms ECIdentity.Cyclotomic.factors_digit
#print axioms ECIdentity.Cyclotomic.Block.factors
#print axioms ECIdentity.Cyclotomic.low_terms
#print axioms ECIdentity.Cyclotomic.digit_terms
#print axioms ECIdentity.Cyclotomic.tail_terms
#print axioms ECIdentity.Cyclotomic.combine_terms
#print axioms ECIdentity.Cyclotomic.signed_increments
#print axioms ECIdentity.Cyclotomic.blocks_bounds
#print axioms ECIdentity.Cyclotomic.signed_blocks
#print axioms ECIdentity.Cyclotomic.abs_prefix
#print axioms ECIdentity.Cyclotomic.endpoint_bounds
#print axioms ECIdentity.Cyclotomic.signed_schedule
