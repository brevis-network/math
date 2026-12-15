import ECIdentity.Balanced
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

/-!
# Integer shells, non-cancellation and centers for an unknown period

The weight takes values in an arbitrary additive commutative monoid. All
hypotheses about its support are stated over the integers. In particular no
lower bound on a characteristic and no test for numerical positivity of a
weight are needed.

The radix is `B`, the dimension limit is `a`, and the current dimension is
`k`. A center is an integer `C`, often of the form `A * B^k`.
-/

namespace ECIdentity.Shell

open Finset ECIdentity.Balanced

variable {G : Type*} [AddCommMonoid G] {w : ℤ → G}
variable {a k : ℕ} {B C H A r i j u : ℤ}

/-- Maximum squared norm queried over all dimensions up to `a`. -/
def budget (a : ℕ) (B : ℤ) : ℤ := a * ((B-1)/2)^2

/-- All possible individual coordinates at squared norm `H`. -/
def digits (H : ℤ) : Finset ℤ :=
  Icc (-(Nat.sqrt H.toNat : ℤ)) (Nat.sqrt H.toNat : ℤ)

/-- A shell is a finite set, even though the coordinates are integers. -/
def shell (k : ℕ) (H : ℤ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset (fun _ : Fin k => digits H)).filter (fun x => normSq x = H)

/-- Weights are evaluated at the represented integer, with multiplicities. -/
def sumAt (w : ℤ → G) (B : ℤ) (k : ℕ) (C H : ℤ) : G :=
  ∑ x ∈ shell k H, w (C + value B x)

/-- An extracted index must have a representation on the specified shell. -/
def Witness (w : ℤ → G) (B : ℤ) (k : ℕ) (C H i : ℤ) : Prop :=
  w i ≠ 0 ∧ ∃ x ∈ shell k H, C + value B x = i

theorem card_digits (H : ℤ) : (digits H).card = 2 * Nat.sqrt H.toNat + 1 := by
  rw [digits, Int.card_Icc]
  omega

lemma mem_digits (hH : 0 ≤ H) : u ∈ digits H ↔ u^2 ≤ H := by
  rw [digits, mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le, Nat.le_sqrt',
    ← Int.ofNat_le, Int.natCast_pow, Int.natAbs_sq, Int.toNat_of_nonneg hH]

lemma norm_nonneg (x : Fin k → ℤ) : 0 ≤ normSq x :=
  sum_nonneg fun i _ => sq_nonneg (x i)

lemma coord_sq_le (x : Fin k → ℤ) (i : Fin k) : x i ^ 2 ≤ normSq x :=
  single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (mem_univ i)

@[simp] theorem mem_shell {x : Fin k → ℤ} : x ∈ shell k H ↔ normSq x = H := by
  rw [shell, mem_filter, Fintype.mem_piFinset]
  refine and_iff_right_of_imp ?_
  rintro rfl i
  exact (mem_digits (norm_nonneg x)).mpr (coord_sq_le x i)

theorem witness_of_nonzero (hs : sumAt w B k C H ≠ 0) : ∃ i, Witness w B k C H i := by
  obtain ⟨x, hx, hn⟩ := exists_ne_zero_of_sum_ne_zero hs
  exact ⟨_, hn, x, hx, rfl⟩

lemma norm_init (x : Fin (k+1) → ℤ) :
    normSq x = normSq (Fin.init x) + x (Fin.last k)^2 := by
  exact Fin.sum_univ_castSucc (fun i => x i ^ 2)

lemma value_init (B : ℤ) (x : Fin (k+1) → ℤ) :
    value B x = value B (Fin.init x) + x (Fin.last k) * B^k := by
  exact Fin.sum_univ_castSucc (fun i => x i * B ^ i.val)

/-- A shell splits exactly by its last digit, including empty fibers. -/
theorem sumAt_split (w : ℤ → G) (B : ℤ) (k : ℕ) (C H : ℤ) :
    sumAt w B (k+1) C H =
      ∑ u ∈ digits H, sumAt w B k (C + u * B^k) (H-u^2) := by
  have hm : ∀ x ∈ shell (k+1) H, x (Fin.last k) ∈ digits H := by
    intro x hx
    rw [← mem_shell.mp hx]
    exact (mem_digits (norm_nonneg x)).mpr (coord_sq_le x _)
  unfold sumAt
  rw [← sum_fiberwise_of_maps_to (g := fun x => x (Fin.last k)) hm]
  apply sum_congr rfl
  intro u _
  apply sum_bij' (fun x _ => Fin.init x)
    (fun x _ => (Fin.snoc x u : Fin (k+1) → ℤ))
  · intro x hx
    obtain ⟨hs, hu⟩ := mem_filter.mp hx
    rw [mem_shell, norm_init, hu] at hs
    rw [mem_shell]
    omega
  · intro x hx
    rw [mem_filter, mem_shell, norm_init, Fin.init_snoc, Fin.snoc_last, mem_shell.mp hx]
    exact ⟨by omega, rfl⟩
  · intro x hx
    rw [← (mem_filter.mp hx).2, Fin.snoc_init_self]
  · intro x _
    rw [Fin.init_snoc]
  · intro x hx
    rw [value_init, (mem_filter.mp hx).2]
    congr 1
    ring

/-- At least one lower-dimensional sum remains nonzero. -/
theorem child_nonzero (hs : sumAt w B (k+1) C H ≠ 0) :
    ∃ u ∈ digits H, sumAt w B k (C + u * B^k) (H-u^2) ≠ 0 := by
  rw [sumAt_split] at hs
  exact exists_ne_zero_of_sum_ne_zero hs

theorem witness_parent (hw : Witness w B k (C + u * B^k) (H-u^2) i) :
    Witness w B (k+1) C H i := by
  obtain ⟨hn, x, hx, he⟩ := hw
  refine ⟨hn, Fin.snoc x u, ?_, ?_⟩
  · rw [mem_shell, norm_init, Fin.init_snoc, Fin.snoc_last, mem_shell.mp hx]
    omega
  · rw [value_init, Fin.init_snoc, Fin.snoc_last]
    omega

theorem leaf_nonzero (hs : sumAt w B 0 C H ≠ 0) : H = 0 ∧ w C ≠ 0 := by
  obtain ⟨i, hn, x, hx, hi⟩ := witness_of_nonzero hs
  simp [normSq, value] at hx hi
  exact ⟨hx.symm, hi.symm ▸ hn⟩

/-- A nonzero shell is a singleton on the support whenever its balanced
point is the only possible supported integer in that shell. -/
theorem unique_on_shell {x : Fin k → ℤ} (hB : 1 ≤ B) (hx : IsBalanced B x)
    (hi : C + value B x = i) (hn : w i ≠ 0)
    (hu : ∀ y ∈ shell k (normSq x), w (C + value B y) ≠ 0 → C + value B y = i) :
    (∃! y ∈ shell k (normSq x), w (C + value B y) ≠ 0) ∧
      sumAt w B k C (normSq x) = w i := by
  have hmem : x ∈ shell k (normSq x) := mem_shell.mpr rfl
  have heq : ∀ y ∈ shell k (normSq x), w (C + value B y) ≠ 0 → y = x := by
    intro y hy hw
    have hv := add_left_cancel ((hu y hy hw).trans hi.symm)
    exact ((unique_minimum hB hx y hv).2.mp (mem_shell.mp hy).symm).symm
  constructor
  · exact ⟨x, ⟨hmem, by rwa [hi]⟩, fun y hy => heq y hy.1 hy.2⟩
  · unfold sumAt
    rw [sum_eq_single_of_mem x hmem, hi]
    intro y hy hne
    by_contra hw
    exact hne (heq y hy hw)

/-! ### Size of a shell and the nearest center -/

lemma budget_of_balanced {x : Fin k → ℤ} (hk : k ≤ a) (hx : IsBalanced B x) :
    normSq x ≤ budget a B :=
  (normSq_bound hx).trans
    (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hk) (sq_nonneg _))

lemma value_bound_coord {x : Fin k → ℤ} (hB : 1 ≤ B) (hx : ∀ j, |x j| ≤ u) :
    (B-1) * |value B x| ≤ u * (B^k-1) := by
  induction k with
  | zero => simp [value]
  | succ k ih =>
    have hh : ∀ j, |Fin.tail x j| ≤ u := fun j => hx j.succ
    have hab := abs_add_le (x 0) (B * value B (Fin.tail x))
    have hB0 : 0 ≤ B := by omega
    have hB1 : 0 ≤ B-1 := by omega
    rw [abs_mul, abs_of_nonneg hB0] at hab
    rw [value_succ, pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hab hB1,
      mul_le_mul_of_nonneg_left (hx 0) hB1, mul_le_mul_of_nonneg_left (ih hh) hB0]

/-- The squared form of the sharp radius estimate avoids real square roots. -/
theorem value_sq_bound {x : Fin k → ℤ} (hB : 2 ≤ B) (hx : normSq x ≤ budget a B) :
    (2 * |value B x|)^2 ≤ (a : ℤ) * (B^k-1)^2 := by
  let U : ℤ := Nat.sqrt (normSq x).toNat
  have hU : U^2 ≤ normSq x := by
    have h := Int.ofNat_le.mpr (Nat.sqrt_le' (normSq x).toNat)
    rw [Int.natCast_pow, Int.toNat_of_nonneg (norm_nonneg x)] at h
    exact h
  have hc : ∀ j, |x j| ≤ U := by
    intro j
    exact abs_le.mpr (mem_Icc.mp ((mem_digits (norm_nonneg x)).mpr (coord_sq_le x j)))
  have hv := value_bound_coord (by omega : 1 ≤ B) hc
  have hsq := pow_le_pow_left₀ (mul_nonneg (by omega) (abs_nonneg _)) hv 2
  have hn : 4 * U^2 ≤ (a : ℤ) * (B-1)^2 := by
    have hu := hU.trans hx
    unfold budget at hu
    have hs : (2*((B-1)/2))^2 ≤ (B-1)^2 :=
      pow_le_pow_left₀ (by omega) (by omega) _
    nlinarith only [hu, mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg a)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < B-1 by omega))
  nlinarith only [hsq, mul_le_mul_of_nonneg_right hn (sq_nonneg (B^k-1))]

theorem value_lt_radius {x : Fin k → ℤ} (ha : 1 ≤ a) (hB : 2 ≤ B)
    (hx : normSq x ≤ budget a B) : |value B x| < (a : ℤ) * B^k := by
  have hs := value_sq_bound hB hx
  have hp : 1 ≤ B^k := one_le_pow₀ (by omega)
  have h1 : (2 * |value B x|)^2 ≤ ((a : ℤ) * (B^k-1))^2 := by
    rw [mul_pow (a : ℤ)]
    exact hs.trans (mul_le_mul_of_nonneg_right (Int.le_self_sq _) (sq_nonneg _))
  have h2 := (sq_le_sq₀ (by have := abs_nonneg (value B x); omega)
    (mul_nonneg (Int.natCast_nonneg a) (by omega))).mp h1
  nlinarith only [h2, abs_nonneg (value B x), show 1 ≤ (a : ℤ) by omega]

/-- The scale bracket specifies the greatest admissible exponent. -/
def Scale (a : ℕ) (B r : ℤ) (k : ℕ) : Prop :=
  1 ≤ k ∧ k < a ∧ 8 * (a : ℤ) * B^k ≤ r ∧ r < 8 * (a : ℤ) * B^(k+1)

theorem exists_scale (ha : 1 ≤ a) (hr : 8 * (a : ℤ) * B ≤ r)
    (hr' : r < 8 * (a : ℤ) * B^a) : ∃ k, Scale a B r k := by
  let s := (Icc 1 a).filter (fun j => 8 * (a : ℤ) * B^j ≤ r)
  have hs : s.Nonempty := ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, ha⟩, by rwa [pow_one]⟩⟩
  let k := s.max' hs
  obtain ⟨hk, hk'⟩ := mem_filter.mp (s.max'_mem hs)
  obtain ⟨hl, hu⟩ := mem_Icc.mp hk
  have hka : k < a := by
    apply lt_of_le_of_ne hu
    intro he
    rw [he] at hk'
    exact hr'.not_ge hk'
  refine ⟨k, hl, hka, hk', ?_⟩
  by_contra! hn
  have hmem : k+1 ∈ s := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hka⟩, hn⟩
  have hbad : k+1 ≤ k := s.le_max' _ hmem
  omega

lemma scale_radius (ha : 1 ≤ a) (hB : 2 ≤ B) (hs : Scale a B r k) :
    0 < (a : ℤ) * B^k ∧ 8 * ((a : ℤ) * B^k) ≤ r := by
  exact ⟨mul_pos (by omega) (pow_pos (by omega) _), by rw [← mul_assoc]; exact hs.2.2.1⟩

/-- Division after adding half an odd modulus never hits a tie. -/
theorem nearest (i : ℤ) {t : ℤ} (ht : 1 ≤ t) (ho : Odd t) :
    ∃ A : ℤ, 2 * |i-A*t| ≤ t-1 := by
  obtain ⟨h, hh⟩ := ho
  refine ⟨(i+h)/t, ?_⟩
  have he := Int.mul_ediv_add_emod (i+h) t
  have hlo := Int.emod_nonneg (i+h) (by omega : t ≠ 0)
  have hhi := Int.emod_lt_of_pos (i+h) (by omega : 0 < t)
  rw [mul_comm ((i+h)/t)]
  have hab : |i-t*((i+h)/t)| ≤ h := abs_le.mpr (by omega)
  omega

lemma close_le_radius (ha : 1 ≤ a) (hB : 2 ≤ B) (hc : 2 * |i-C| ≤ B^k-1) :
    |i-C| < (a : ℤ)*B^k := by
  have h := mul_le_mul_of_nonneg_right (by omega : 1 ≤ (a : ℤ))
    (pow_pos (by omega : 0 < B) k).le
  rw [one_mul] at h
  have := abs_nonneg (i-C)
  omega

/-- An order center lies in the prescribed finite search range. -/
theorem order_center (ha : 1 ≤ a) (hB : 2 ≤ B) (ho : Odd B) (hs : Scale a B r k) :
    ∃ A : ℤ, 4 * (a : ℤ) ≤ A ∧ A ≤ 8 * (a : ℤ) * B + 1 ∧
      2 * |r-A*B^k| ≤ B^k-1 := by
  have hp : 1 ≤ B^k := one_le_pow₀ (by omega)
  obtain ⟨A, hc⟩ := nearest r hp ho.pow
  have ht := abs_lt.mp (close_le_radius ha hB hc)
  obtain ⟨hp', hr⟩ := scale_radius ha hB hs
  have hr' := hs.2.2.2
  rw [pow_succ] at hr'
  have hab := neg_le_abs (r-A*B^k)
  refine ⟨A, ?_, ?_, hc⟩
  · apply le_of_mul_le_mul_right _ (show 0 < B^k by omega)
    nlinarith only [ht.2, hp', hr]
  · apply le_of_mul_le_mul_right _ (show 0 < B^k by omega)
    nlinarith only [hr', hc, hab, hp]

/-- Ceil of the period divided by the scale. -/
def lastCenter (r B : ℤ) (k : ℕ) : ℤ := (r + B^k - 1) / B^k

theorem lastCenter_bound (hB : 2 ≤ B) (hs : Scale a B r k) :
    lastCenter r B k ≤ 8 * (a : ℤ) * B + 1 := by
  have hp : 0 < B^k := pow_pos (by omega) k
  have he := Int.ediv_mul_le (r+B^k-1) hp.ne'
  have hr := hs.2.2.2
  rw [pow_succ] at hr
  apply le_of_mul_le_mul_right _ hp
  unfold lastCenter
  nlinarith only [he, hr]

theorem residue_center (hB : 2 ≤ B) (ho : Odd B) (hi : 0 ≤ i) (hi' : i < r) (k : ℕ) :
    ∃ A : ℤ, 0 ≤ A ∧ A ≤ lastCenter r B k ∧ 2 * |i-A*B^k| ≤ B^k-1 := by
  have hp : 1 ≤ B^k := one_le_pow₀ (by omega)
  obtain ⟨A, hc⟩ := nearest i hp ho.pow
  have hab := le_abs_self (i-A*B^k)
  have hba := neg_le_abs (i-A*B^k)
  refine ⟨A, ?_, ?_, hc⟩
  · by_contra hn
    have h := mul_le_mul_of_nonneg_right (by omega : A ≤ -1) (by omega : 0 ≤ B^k)
    rw [neg_one_mul] at h
    omega
  · rw [lastCenter, Int.le_ediv_iff_mul_le (by omega)]
    omega

/-! ### Non-cancellation at an isolated integer -/

/-- The support can occupy at most one residue class. It may be empty. -/
def OneClass (w : ℤ → G) (r : ℤ) : Prop :=
  ∀ i j : ℤ, w i ≠ 0 → w j ≠ 0 → r ∣ i-j

theorem eq_of_close_dvd (hd : r ∣ j-i) (hdist : |j-i| < r) : j = i := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hdist
  rcases lt_trichotomy j i with h | h | h
  · have hm := dvd_neg.mpr hd
    have := Int.le_of_dvd (by omega : 0 < -(j-i)) hm
    omega
  · exact h
  · have := Int.le_of_dvd (by omega : 0 < j-i) hd
    omega

theorem Scale.maximal (hB : 2 ≤ B) (hs : Scale a B r k) {l : ℕ}
    (hl : 8 * (a : ℤ) * B^l ≤ r) : l ≤ k := by
  by_contra hn
  have hpow := pow_le_pow_right₀ (by omega : 1 ≤ B) (by omega : k+1 ≤ l)
  exact hs.2.2.2.not_ge ((mul_le_mul_of_nonneg_left hpow (by omega)).trans hl)

lemma close_to_center {x : Fin k → ℤ} (ha : 1 ≤ a) (hB : 2 ≤ B)
    (hs : Scale a B r k) (hc : 2 * |i-C| ≤ B^k-1)
    (hx : normSq x ≤ budget a B) : |C + value B x - i| < r := by
  obtain ⟨hp, hr⟩ := scale_radius ha hB hs
  obtain ⟨hl, hu⟩ := abs_lt.mp (value_lt_radius ha hB hx)
  obtain ⟨hl', hu'⟩ := abs_lt.mp (close_le_radius ha hB hc)
  exact abs_lt.mpr (by omega)

/-- At the center covering `r`, the whole ball lies in the open interval
between zero and twice the period. -/
theorem order_interval {x : Fin k → ℤ} (ha : 1 ≤ a) (hB : 2 ≤ B)
    (hs : Scale a B r k) (hc : 2 * |r-C| ≤ B^k-1) (hx : normSq x ≤ budget a B) :
    0 < C + value B x ∧ C + value B x < 2*r := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (close_to_center ha hB hs hc hx)
  omega

/-- Two points from arbitrary shells at a fixed center are strictly less
than one period apart. -/
theorem diameter_lt {x y : Fin k → ℤ} (ha : 1 ≤ a) (hB : 2 ≤ B)
    (hs : Scale a B r k) (C : ℤ) (hx : normSq x ≤ budget a B) (hy : normSq y ≤ budget a B) :
    |(C + value B x) - (C + value B y)| < r := by
  obtain ⟨hp, hr⟩ := scale_radius ha hB hs
  obtain ⟨hl, hu⟩ := abs_lt.mp (value_lt_radius ha hB hx)
  obtain ⟨hl', hu'⟩ := abs_lt.mp (value_lt_radius ha hB hy)
  exact abs_lt.mpr (by omega)

/-- A certificate records the first nonzero shell, the value of the sum,
and the forced result of every extraction at this center. -/
structure Detection (w : ℤ → G) (a : ℕ) (B : ℤ) (k : ℕ) (C i H : ℤ) : Prop where
  lower : 0 ≤ H
  upper : H ≤ budget a B
  hit : w i ≠ 0
  unique : ∃! x ∈ shell k H, w (C + value B x) ≠ 0
  exact_sum : sumAt w B k C H = w i
  gap : ∀ L, L ≤ budget a B → L ≠ H → sumAt w B k C L ≠ 0 → H+2 ≤ L
  forced : ∀ L j, L ≤ budget a B → Witness w B k C L j → j = i

theorem Detection.nonzero (h : Detection w a B k C i H) : sumAt w B k C H ≠ 0 :=
  h.exact_sum ▸ h.hit

theorem Detection.first (h : Detection w a B k C i H) :
    IsLeast {L : ℤ | sumAt w B k C L ≠ 0} H := by
  refine ⟨h.nonzero, ?_⟩
  intro L hL
  by_contra hn
  have hb := h.upper
  have := h.gap L (by omega) (by omega) hL
  omega

theorem detect (ha : 1 ≤ a) (hB : 2 ≤ B) (ho : Odd B) (hs : Scale a B r k)
    (hw : OneClass w r) (hi : w i ≠ 0) (hc : 2 * |i-C| ≤ B^k-1) :
    ∃ H, Detection w a B k C i H := by
  obtain ⟨x, hx, hv⟩ := exists_balanced (by omega : 1 ≤ B) ho hc
  have he : C + value B x = i := by omega
  have hb := budget_of_balanced hs.2.1.le hx
  have hforce : ∀ L j, L ≤ budget a B → Witness w B k C L j → j = i := by
    rintro L j hL ⟨hj, y, hy, rfl⟩
    exact eq_of_close_dvd (hw _ _ hj hi)
      (close_to_center ha hB hs hc ((mem_shell.mp hy).le.trans hL))
  have hu : ∀ y ∈ shell k (normSq x), w (C + value B y) ≠ 0 → C + value B y = i :=
    fun y hy hn => hforce _ _ hb ⟨hn, y, hy, rfl⟩
  obtain ⟨huniq, hsum⟩ := unique_on_shell (by omega : 1 ≤ B) hx he hi hu
  refine ⟨normSq x, norm_nonneg x, hb, hi, huniq, hsum, ?_, hforce⟩
  intro L hL hne hn
  obtain ⟨j, hj⟩ := witness_of_nonzero hn
  have hji := hforce _ _ hL hj
  obtain ⟨_, y, hy, hvy⟩ := hj
  have hxy : x ≠ y := by
    rintro rfl
    exact hne (mem_shell.mp hy).symm
  rw [← mem_shell.mp hy]
  exact normSq_gap hB hx (add_left_cancel (he.trans (hvy.trans hji).symm)) hxy

/-! ### Extraction along arbitrary nonzero branches -/

/-- A path records a succession of nonzero shells down to dimension zero.
Its final parameter counts all children of each visited internal node. -/
inductive Path (w : ℤ → G) (B : ℤ) : ℕ → ℤ → ℤ → ℤ → ℕ → Prop
  | leaf {C H : ℤ} (hn : sumAt w B 0 C H ≠ 0) : Path w B 0 C H C 0
  | step {k : ℕ} {C H i u : ℤ} {cost : ℕ} (hn : sumAt w B (k+1) C H ≠ 0) (hu : u ∈ digits H)
      (child : Path w B k (C + u * B^k) (H-u^2) i cost) :
      Path w B (k+1) C H i ((digits H).card + cost)

theorem path_exists (hn : sumAt w B k C H ≠ 0) :
    ∃ i cost, Path w B k C H i cost := by
  induction k generalizing C H with
  | zero => exact ⟨_, _, Path.leaf hn⟩
  | succ k ih =>
    obtain ⟨u, hu, hchild⟩ := child_nonzero hn
    obtain ⟨j, cost, hpath⟩ := ih hchild
    exact ⟨j, _, Path.step hn hu hpath⟩

theorem Path.witness {cost : ℕ} (hp : Path w B k C H i cost) :
    Witness w B k C H i := by
  induction hp with
  | leaf hn =>
    obtain ⟨hH, hw⟩ := leaf_nonzero hn
    exact ⟨hw, fun _ => 0, by simp [normSq, hH], by simp [value]⟩
  | step _ _ _ ih => exact witness_parent ih

theorem Path.cost_bound {cost : ℕ} {N : ℤ} (hp : Path w B k C H i cost) (hH : H ≤ N) :
    cost ≤ k * (2 * Nat.sqrt N.toNat + 1) := by
  induction hp with
  | leaf _ => simp
  | @step k C H i u cost _ _ _ ih =>
    have hchild := ih (by have := sq_nonneg u; omega)
    have hs := Nat.sqrt_le_sqrt (by omega : H.toNat ≤ N.toNat)
    rw [card_digits, Nat.succ_mul k]
    omega

/-- The selector may choose any genuine supported index of a nonzero sum.
This covers all choices of a nonzero child at each branch. -/
def Valid (w : ℤ → G) (B : ℤ) (f : ℕ → ℤ → ℤ → ℤ) : Prop :=
  ∀ k C H, sumAt w B k C H ≠ 0 → Witness w B k C H (f k C H)

theorem valid_exists (w : ℤ → G) (B : ℤ) :
    ∃ f, Valid w B f ∧ ∀ k C H, sumAt w B k C H ≠ 0 →
      ∃ cost, Path w B k C H (f k C H) cost ∧ cost ≤ k * (2 * Nat.sqrt H.toNat + 1) := by
  have h (k : ℕ) (C H : ℤ) : ∃ i, sumAt w B k C H ≠ 0 → ∃ cost, Path w B k C H i cost := by
    by_cases hn : sumAt w B k C H ≠ 0
    · obtain ⟨i, hi⟩ := path_exists hn
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun hs => False.elim (hn hs)⟩
  refine ⟨fun k C H => Classical.choose (h k C H), ?_, ?_⟩
  · intro k C H hn
    obtain ⟨_, hp⟩ := Classical.choose_spec (h k C H) hn
    exact hp.witness
  · intro k C H hn
    obtain ⟨cost, hp⟩ := Classical.choose_spec (h k C H) hn
    exact ⟨cost, hp, hp.cost_bound le_rfl⟩

/-! ### The least positive supported integer -/

variable {f : ℕ → ℤ → ℤ → ℤ}

structure OrderQuery (a : ℕ) (B : ℤ) (k : ℕ) (A H : ℤ) : Prop where
  dim_lo : 1 ≤ k
  dim_hi : k ≤ a
  center_lo : 4 * (a : ℤ) ≤ A
  center_hi : A ≤ 8 * (a : ℤ) * B + 1
  shell_lo : 0 ≤ H
  shell_hi : H ≤ budget a B

/-- The nonzero sums contribute one selected result each. -/
def orderResults (w : ℤ → G) (a : ℕ) (B : ℤ) (f : ℕ → ℤ → ℤ → ℤ) : Set ℤ :=
  {j | ∃ k A H, OrderQuery a B k A H ∧ sumAt w B k (A*B^k) H ≠ 0 ∧
    f k (A*B^k) H = j}

lemma order_positive (ha : 1 ≤ a) (hB : 2 ≤ B) (hq : OrderQuery a B k A H)
    (hwit : Witness w B k (A*B^k) H i) : 0 < i := by
  obtain ⟨_, x, hx, rfl⟩ := hwit
  obtain ⟨hl, _⟩ := abs_lt.mp (value_lt_radius ha hB ((mem_shell.mp hx).le.trans hq.shell_hi))
  have hp := pow_pos (by omega : 0 < B) k
  have hb := mul_le_mul_of_nonneg_right hq.center_lo hp.le
  have hpos := mul_pos (by omega : 0 < (a : ℤ)) hp
  nlinarith only [hl, hb, hpos]

lemma oneClass_of_multiples (hw : ∀ j, w j ≠ 0 ↔ r ∣ j) : OneClass w r :=
  fun i j hi hj => dvd_sub ((hw i).mp hi) ((hw j).mp hj)

theorem order_detection (ha : 1 ≤ a) (hB : 2 ≤ B) (ho : Odd B)
    (hs : Scale a B r k) (hw : ∀ j, w j ≠ 0 ↔ r ∣ j) :
    ∃ A H, OrderQuery a B k A H ∧ Detection w a B k (A*B^k) r H := by
  obtain ⟨A, hl, hu, hc⟩ := order_center ha hB ho hs
  obtain ⟨H, hd⟩ := detect ha hB ho hs (oneClass_of_multiples hw) ((hw r).mpr (dvd_refl _)) hc
  exact ⟨A, H, ⟨hs.1, hs.2.1.le, hl, hu, hd.lower, hd.upper⟩, hd⟩

theorem order_result_multiple (ha : 1 ≤ a) (hB : 2 ≤ B) (hw : ∀ j, w j ≠ 0 ↔ r ∣ j)
    (hf : Valid w B f) (hi : i ∈ orderResults w a B f) : 0 < i ∧ r ∣ i := by
  obtain ⟨k, A, H, hq, hn, rfl⟩ := hi
  have h := hf _ _ _ hn
  exact ⟨order_positive ha hB hq h, (hw _).mp h.1⟩

/-- The least selected result equals the period for every valid selector,
without access to the period in the definition of the queries. -/
theorem order_isLeast (ha : 1 ≤ a) (hB : 2 ≤ B) (ho : Odd B)
    (hr : 8 * (a : ℤ) * B ≤ r) (htop : r < 8 * (a : ℤ) * B^a)
    (hw : ∀ j, w j ≠ 0 ↔ r ∣ j) (hf : Valid w B f) :
    IsLeast (orderResults w a B f) r := by
  obtain ⟨k, hs⟩ := exists_scale ha hr htop
  obtain ⟨A, H, hq, hd⟩ := order_detection ha hB ho hs hw
  refine ⟨⟨k, A, H, hq, hd.nonzero, hd.forced _ _ hd.upper (hf _ _ _ hd.nonzero)⟩, ?_⟩
  intro i hi
  obtain ⟨hp, hm⟩ := order_result_multiple ha hB hw hf hi
  exact Int.le_of_dvd hp hm

theorem small_order_isLeast (hr : 0 < r) (hu : r ≤ 8 * (a : ℤ) * B)
    (hw : ∀ j, w j ≠ 0 ↔ r ∣ j) :
    IsLeast {j : ℤ | 0 < j ∧ j ≤ 8 * (a : ℤ) * B ∧ w j ≠ 0} r := by
  refine ⟨⟨hr, hu, (hw _).mpr (dvd_refl _)⟩, ?_⟩
  intro j hj
  exact Int.le_of_dvd hj.1 ((hw j).mp hj.2.2)

/-! ### Representatives in one period -/

structure ResidueQuery (a : ℕ) (B r : ℤ) (k : ℕ) (A H : ℤ) : Prop where
  center_lo : 0 ≤ A
  center_hi : A ≤ lastCenter r B k
  shell_lo : 0 ≤ H
  shell_hi : H ≤ budget a B

/-- All selected indices, reduced to their nonnegative representatives. -/
def residueResults (w : ℤ → G) (a : ℕ) (B r : ℤ) (k : ℕ)
    (f : ℕ → ℤ → ℤ → ℤ) : Set ℤ :=
  {j | ∃ A H, ResidueQuery a B r k A H ∧ sumAt w B k (A*B^k) H ≠ 0 ∧
    f k (A*B^k) H % r = j}

theorem residue_detection (ha : 1 ≤ a) (hB : 2 ≤ B) (ho : Odd B)
    (hs : Scale a B r k) (hw : OneClass w r)
    (hl : 0 ≤ i) (hu : i < r) (hi : w i ≠ 0) :
    ∃ A H, ResidueQuery a B r k A H ∧ Detection w a B k (A*B^k) i H := by
  obtain ⟨A, hA, hA', hc⟩ := residue_center hB ho hl hu k
  obtain ⟨H, hd⟩ := detect ha hB ho hs hw hi hc
  exact ⟨A, H, ⟨hA, hA', hd.lower, hd.upper⟩, hd⟩

/-- With a nonempty support class, every nonzero queried sum gives the
same reduced index, even if the chosen integer index is negative. -/
theorem residue_singleton (ha : 1 ≤ a) (hB : 2 ≤ B) (ho : Odd B)
    (hs : Scale a B r k) (hw : OneClass w r)
    (hl : 0 ≤ i) (hu : i < r) (hi : w i ≠ 0) (hf : Valid w B f) :
    residueResults w a B r k f = {i} := by
  ext j
  constructor
  · rintro ⟨A, H, _, hn, rfl⟩
    have hdiv := hw _ _ (hf _ _ _ hn).1 hi
    have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
    rw [Int.emod_eq_of_lt hl hu] at he
    exact he
  · intro hj
    change j = i at hj
    obtain ⟨A, H, hq, hd⟩ := residue_detection ha hB ho hs hw hl hu hi
    refine ⟨A, H, hq, hd.nonzero, ?_⟩
    rw [hd.forced _ _ hd.upper (hf _ _ _ hd.nonzero), Int.emod_eq_of_lt hl hu, hj]

/-- Closure under taking the canonical representative is the only extra
support assumption needed to certify absence of hits over all integers. -/
theorem all_zero_iff (ha : 1 ≤ a) (hB : 2 ≤ B) (ho : Odd B)
    (hs : Scale a B r k) (hw : OneClass w r)
    (hred : ∀ j, w j ≠ 0 → w (j % r) ≠ 0) :
    (∀ A H, ResidueQuery a B r k A H → sumAt w B k (A*B^k) H = 0) ↔
    (∀ j, w j = 0) := by
  constructor
  · intro hall j
    by_contra hn
    obtain ⟨hp, hr⟩ := scale_radius ha hB hs
    have hpos : 0 < r := by omega
    obtain ⟨A, H, hq, hd⟩ := residue_detection ha hB ho hs hw
      (Int.emod_nonneg j hpos.ne') (Int.emod_lt_of_pos j hpos) (hred j hn)
    exact hd.nonzero (hall A H hq)
  · intro hall A H _
    exact sum_eq_zero (fun _ _ => hall _)

/-! ### Uniform query bounds -/

lemma top_of_power_bound (ha : 1 ≤ a) (hB : 2 ≤ B) (hr : r ≤ B^a) :
    r < 8 * (a : ℤ) * B^a := by
  have h := mul_lt_mul_of_pos_right (by omega : 1 < 8 * (a : ℤ))
    (pow_pos (by omega : 0 < B) a)
  rw [one_mul] at h
  exact hr.trans_lt h

/-- A single finite box covers either family of initial queries. -/
def queryBox (a : ℕ) (B : ℤ) : Finset (ℕ × ℤ × ℤ) :=
  Icc 1 a ×ˢ (Icc 0 (8 * (a : ℤ) * B + 1) ×ˢ Icc 0 (budget a B))

theorem card_queryBox (a : ℕ) (B : ℤ) : (queryBox a B).card =
    a * ((8 * (a : ℤ) * B + 2).toNat * (budget a B + 1).toNat) := by
  simp only [queryBox, card_product, Nat.card_Icc, Int.card_Icc, sub_zero,
    Nat.add_sub_cancel, add_assoc]
  rfl

theorem OrderQuery.mem (hq : OrderQuery a B k A H) : (k,A,H) ∈ queryBox a B := by
  have hl := hq.center_lo
  simp only [queryBox, mem_product, mem_Icc]
  exact ⟨⟨hq.dim_lo, hq.dim_hi⟩, ⟨by omega, hq.center_hi⟩, hq.shell_lo, hq.shell_hi⟩

theorem ResidueQuery.mem (hq : ResidueQuery a B r k A H)
    (hB : 2 ≤ B) (hs : Scale a B r k) : (k,A,H) ∈ queryBox a B := by
  simp only [queryBox, mem_product, mem_Icc]
  exact ⟨⟨hs.1, hs.2.1.le⟩, ⟨hq.center_lo, hq.center_hi.trans (lastCenter_bound hB hs)⟩,
    hq.shell_lo, hq.shell_hi⟩

theorem Path.uniform_bound {cost : ℕ} (hp : Path w B k (A*B^k) H i cost)
    (hq : (k,A,H) ∈ queryBox a B) :
    cost ≤ a * (2 * Nat.sqrt (budget a B).toNat + 1) := by
  simp only [queryBox, mem_product, mem_Icc] at hq
  exact (hp.cost_bound hq.2.2.2).trans (Nat.mul_le_mul_right _ hq.1.2)

/-- Descendants include zero-valued child queries as well as the chosen
nonzero branch. No weight or support is assumed for this relation. -/
inductive Descendant (B : ℤ) : ℕ → ℤ → ℤ → ℕ → ℤ → ℤ → Prop
  | here {k : ℕ} {C H : ℤ} (hH : 0 ≤ H) : Descendant B k C H k C H
  | step {k l : ℕ} {C H u D L : ℤ} (hu : u ∈ digits H)
      (child : Descendant B k (C + u * B^k) (H-u^2) l D L) :
      Descendant B (k+1) C H l D L

/-- Pad the unassigned low coordinates with zeros. -/
theorem Descendant.padded {l : ℕ} {D L : ℤ} (hd : Descendant B k C H l D L) :
    ∃ x : Fin k → ℤ, C + value B x = D ∧ normSq x + L = H ∧ 0 ≤ L := by
  induction hd with
  | here hH => exact ⟨fun _ => 0, by simp [value], by simp [normSq], hH⟩
  | @step k l C H u D L _ _ ih =>
    obtain ⟨x, he, hn, hl⟩ := ih
    refine ⟨Fin.snoc x u, ?_, ?_, hl⟩
    · rw [value_init, Fin.snoc_last, Fin.init_snoc]
      omega
    · rw [norm_init, Fin.snoc_last, Fin.init_snoc]
      omega

theorem Descendant.center_bound {l : ℕ} {D L : ℤ} (ha : 1 ≤ a) (hB : 2 ≤ B)
    (hq : (k,A,H) ∈ queryBox a B) (hd : Descendant B k (A*B^k) H l D L) :
    |D| ≤ (10 * (a : ℤ) * B + 2) * B^a := by
  obtain ⟨x, he, hn, hl⟩ := hd.padded
  simp only [queryBox, mem_product, mem_Icc] at hq
  obtain ⟨⟨_, hk⟩, ⟨hAl, hAu⟩, _, hH⟩ := hq
  have hx := value_lt_radius ha hB (show normSq x ≤ budget a B by omega)
  have hp := pow_pos (by omega : 0 < B) k
  rw [← he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hAl, abs_of_nonneg hp.le]
  have hA : A + (a : ℤ) ≤ 10 * (a : ℤ) * B + 2 := by
    have hmul := mul_nonneg (Int.natCast_nonneg a) (by omega : 0 ≤ B-2)
    nlinarith only [hmul, hAu, Int.natCast_nonneg a]
  calc
    _ ≤ (A + (a : ℤ)) * B^k := by rw [add_mul]; exact add_le_add_right hx.le _
    _ ≤ _ := mul_le_mul hA (pow_le_pow_right₀ (by omega) hk) hp.le (by omega)

end ECIdentity.Shell

#print axioms ECIdentity.Shell.mem_shell
#print axioms ECIdentity.Shell.card_digits
#print axioms ECIdentity.Shell.witness_of_nonzero
#print axioms ECIdentity.Shell.sumAt_split
#print axioms ECIdentity.Shell.child_nonzero
#print axioms ECIdentity.Shell.witness_parent
#print axioms ECIdentity.Shell.leaf_nonzero
#print axioms ECIdentity.Shell.unique_on_shell
#print axioms ECIdentity.Shell.value_sq_bound
#print axioms ECIdentity.Shell.value_lt_radius
#print axioms ECIdentity.Shell.exists_scale
#print axioms ECIdentity.Shell.Scale.maximal
#print axioms ECIdentity.Shell.nearest
#print axioms ECIdentity.Shell.order_center
#print axioms ECIdentity.Shell.lastCenter_bound
#print axioms ECIdentity.Shell.residue_center
#print axioms ECIdentity.Shell.order_interval
#print axioms ECIdentity.Shell.diameter_lt
#print axioms ECIdentity.Shell.detect
#print axioms ECIdentity.Shell.Detection.nonzero
#print axioms ECIdentity.Shell.Detection.first
#print axioms ECIdentity.Shell.path_exists
#print axioms ECIdentity.Shell.Path.witness
#print axioms ECIdentity.Shell.Path.cost_bound
#print axioms ECIdentity.Shell.valid_exists
#print axioms ECIdentity.Shell.order_detection
#print axioms ECIdentity.Shell.order_result_multiple
#print axioms ECIdentity.Shell.order_isLeast
#print axioms ECIdentity.Shell.small_order_isLeast
#print axioms ECIdentity.Shell.residue_detection
#print axioms ECIdentity.Shell.residue_singleton
#print axioms ECIdentity.Shell.all_zero_iff
#print axioms ECIdentity.Shell.top_of_power_bound
#print axioms ECIdentity.Shell.card_queryBox
#print axioms ECIdentity.Shell.OrderQuery.mem
#print axioms ECIdentity.Shell.ResidueQuery.mem
#print axioms ECIdentity.Shell.Path.uniform_bound
#print axioms ECIdentity.Shell.Descendant.padded
#print axioms ECIdentity.Shell.Descendant.center_bound
