import BinaryLog.RadixBasic
import BinaryLog.DigitBasic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cyclic radix addition and complementary exponents

All equalities in this file concern ordinary nonnegative integers, including the
weights of individual digits. The wraparound modulus is `q ^ d - 1`, and the two
complementary lists encode opposite exponents before a single high bit is removed.
-/

namespace BinaryLog.Radix

open BinaryLog.Digits

variable {q d x : ℕ}

/-- A leading split at the least significant digit. -/
theorem pack_head (q : ℕ) (t : Fin (d + 1) → ℕ) :
    pack q t = t 0 + q * pack q (fun i : Fin d => t i.succ) := by
  rw [pack, Fin.sum_univ_succ]
  simp [pack, Finset.mul_sum, pow_succ', Nat.mul_assoc]

/-- Unpacking a number and recombining the digits gives its low `d` digits. -/
theorem pack_unpack (q d x : ℕ) :
    pack q (unpack q d x) = x % q ^ d := by
  induction d with
  | zero => simp [pack, Nat.mod_one]
  | succ d ih =>
    rw [pack, Fin.sum_univ_castSucc]
    change pack q (unpack q d x) + q ^ d * (x / q ^ d % q) = _
    rw [ih, pow_succ, Nat.mod_mul]

theorem pack_unpacked (hx : x < q ^ d) : pack q (unpack q d x) = x := by
  rw [pack_unpack, Nat.mod_eq_of_lt hx]

theorem unpack_lt (hq : 0 < q) (i : Fin d) : unpack q d x i < q :=
  Nat.mod_lt _ hq

/-- Every list of valid digits is recovered by the inverse operation. -/
theorem unpack_pack (hq : 0 < q) (t : Fin d → ℕ) (ht : ∀ i, t i < q) :
    unpack q d (pack q t) = t := by
  induction d with
  | zero => funext i; exact Fin.elim0 i
  | succ d ih =>
    funext i
    rw [pack_head]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unpack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ht 0)]
    · simp only [unpack, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ht 0), zero_add]
      exact congrFun (ih (fun k => t k.succ) (fun k => ht k.succ)) j

theorem pack_injective (hq : 0 < q) {u v : Fin d → ℕ}
    (hu : ∀ i, u i < q) (hv : ∀ i, v i < q) (h : pack q u = pack q v) : u = v := by
  exact (unpack_pack hq u hu).symm.trans <| (congrArg (unpack q d) h).trans <|
    unpack_pack hq v hv

/-- Reducing modulo the length of the digit box does not alter the low digits. -/
theorem unpack_mod (q d x : ℕ) : unpack q d (x % q ^ d) = unpack q d x := by
  funext i
  simp only [unpack, ← Nat.mod_mul_right_div_self]
  rw [Nat.mod_mod_of_dvd _ (show q ^ i.val * q ∣ q ^ d by
    rw [← pow_succ]
    exact pow_dvd_pow q i.isLt)]

theorem pack_all_max (hq : 0 < q) (d : ℕ) :
    pack q (fun _ : Fin d => q - 1) + 1 = q ^ d := by
  induction d with
  | zero => simp [pack]
  | succ d ih =>
    rw [pack_head, pow_succ', ← ih, Nat.mul_add, Nat.mul_one]
    omega

/-- Complementing every digit represents subtraction from the group order. -/
theorem pack_complement (hq : 0 < q) (t : Fin d → ℕ) (ht : ∀ i, t i < q) :
    pack q (fun i => q - 1 - t i) + pack q t = q ^ d - 1 := by
  have hsum : pack q (fun i => q - 1 - t i) + pack q t = pack q (fun _ : Fin d => q - 1) := by
    unfold pack
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Nat.mul_add, Nat.sub_add_cancel (show t i ≤ q - 1 by have := ht i; omega)]
  rw [hsum]
  have := pack_all_max hq d
  omega

theorem pack_lt (hq : 0 < q) (t : Fin d → ℕ) (ht : ∀ i, t i < q) :
    pack q t < q ^ d := by
  have := pack_complement hq t ht
  have hp : 0 < q ^ d := by positivity
  omega


/-- Add the end carry to the units digit when reducing modulo `Q - 1`.
In the equality case the all-maximal vector is thereby sent to zero. -/
theorem wrap_eq {Q x y : ℕ} (hx : x < Q - 1) (hy : y < Q) :
    (x + y + (if Q - 1 ≤ x + y then 1 else 0)) % Q = (x + y) % (Q - 1) := by
  by_cases he : Q - 1 ≤ x + y
  · rw [if_pos he, Nat.mod_eq_sub_mod (show x + y + 1 ≥ Q by omega),
      Nat.mod_eq_sub_mod he, Nat.mod_eq_of_lt (show x + y + 1 - Q < Q by omega),
      Nat.mod_eq_of_lt (show x + y - (Q - 1) < Q - 1 by omega)]
    omega
  · rw [if_neg he, Nat.add_zero, Nat.mod_eq_of_lt (show x + y < Q by omega),
      Nat.mod_eq_of_lt (show x + y < Q - 1 by omega)]

/-- At the start of any radix position the carry of two summands and one
initial carry bit remains a single bit. -/
theorem quotient_carry (x y B e : ℕ) (hB : 0 < B) (he : e ≤ 1) :
    ∃ c : ℕ, c ≤ 1 ∧ (x + y + e) / B = x / B + y / B + c := by
  have h : x + y + e = x % B + y % B + e + B * (x / B + y / B) := by
    rw [Nat.mul_add]
    have h₁ := Nat.mod_add_div x B
    have h₂ := Nat.mod_add_div y B
    omega
  refine ⟨(x % B + y % B + e) / B, ?_, ?_⟩
  · have h₁ := Nat.mod_lt x hB
    have h₂ := Nat.mod_lt y hB
    have hlt : (x % B + y % B + e) / B < 2 := by
      apply (Nat.div_lt_iff_lt_mul hB).mpr
      omega
    omega
  · rw [h, Nat.add_mul_div_left _ _ hB, Nat.add_comm]

/-- The unmasked and shifted digits before and after end-around carry. -/
theorem carry_bit (hq : 0 < q) (hx : x < q ^ d - 1)
    (c : Fin d → ℕ) (hc : ∀ i, c i < q) (i : Fin d) :
    ∃ e : ℕ, e ≤ 1 ∧
      unpack q d ((x + pack q c) % (q ^ d - 1)) i =
        ((unpack q d x i + c i) % q + e) % q := by
  let y := pack q c
  let a := if q ^ d - 1 ≤ x + y then 1 else 0
  have ha : a ≤ 1 := by unfold a; split <;> omega
  obtain ⟨e, he, heq⟩ := quotient_carry x y (q ^ i.val) a (by positivity) ha
  refine ⟨e, he, ?_⟩
  have hy : y < q ^ d := pack_lt hq c hc
  have hw : unpack q d ((x + y) % (q ^ d - 1)) = unpack q d (x + y + a) := by
    rw [← wrap_eq hx hy]
    exact unpack_mod _ _ _
  have hyi : y / q ^ i.val % q = c i := congrFun (unpack_pack hq c hc) i
  rw [hw]
  simp only [unpack, heq]
  rw [Nat.add_mod (x / q ^ i.val + y / q ^ i.val) e q,
    Nat.add_mod (x / q ^ i.val) (y / q ^ i.val) q, hyi, Nat.add_mod_mod]

/-- The final digits are within one of the raw digits when none of the latter
can overflow on receiving an extra bit. -/
theorem carry_bound (hq : 0 < q) (hx : x < q ^ d - 1)
    (c : Fin d → ℕ) (hc : ∀ i, c i < q)
    (hv : ∀ i, (unpack q d x i + c i) % q + 1 < q) (i : Fin d) :
    (unpack q d x i + c i) % q ≤ unpack q d ((x + pack q c) % (q ^ d - 1)) i ∧
    unpack q d ((x + pack q c) % (q ^ d - 1)) i ≤ (unpack q d x i + c i) % q + 1 := by
  obtain ⟨e, he, h⟩ := carry_bit hq hx c hc i
  have hvi := hv i
  rw [h, Nat.mod_eq_of_lt (show (unpack q d x i + c i) % q + e < q by omega)]
  omega


/-- Removing a high bit at a designated digit subtracts its exact weight.
The digit remains unchanged if it already lies in the lower half. -/
theorem pack_cut (q : ℕ) (t : Fin d → ℕ) (p : Fin d) :
    pack q (fun i => t i - (if i = p ∧ q / 2 ≤ t i then q / 2 else 0)) +
      (if q / 2 ≤ t p then q ^ p.val * (q / 2) else 0) = pack q t := by
  have hsingle : (if q / 2 ≤ t p then q ^ p.val * (q / 2) else 0) =
      ∑ i : Fin d, q ^ i.val * (if i = p ∧ q / 2 ≤ t i then q / 2 else 0) := by
    rw [Finset.sum_eq_single p]
    · simp [mul_ite]
    · intro i _ hi
      simp [hi]
    · simp
  rw [hsingle, pack, pack, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.mul_add, Nat.sub_add_cancel]
  split <;> omega

/-- If the true digit lies in the upper half, removing the bit decreases the
first packed exponent by exactly the indicated amount. -/
theorem flip_first (t : Fin d → ℕ) (p : Fin d) :
    pack q (fun i => digits q t p (i, false)) +
      (if decide (t p < q / 2) then 0 else q ^ p.val * (q / 2)) = pack q t := by
  by_cases h : t p < q / 2
  · simpa [digits, h, not_le_of_gt h] using pack_cut q t p
  · simpa [digits, h, le_of_not_gt h] using pack_cut q t p

/-- The complementary packed exponent incurs the adjustment in the opposite
case. The two original exponents add up to the group order. -/
theorem flip_second (hq : Even q) (t : Fin d → ℕ) (ht : ∀ i, t i < q) (p : Fin d) :
    pack q (fun i => digits q t p (i, true)) +
      (if decide (t p < q / 2) then q ^ p.val * (q / 2) else 0) + pack q t = q ^ d - 1 := by
  have hp := ht p
  have hpos : 0 < q := by omega
  have he : q / 2 ≤ q - 1 - t p ↔ t p < q / 2 := by
    obtain ⟨m, hm⟩ := hq
    omega
  have h := pack_cut q (fun i => q - 1 - t i) p
  simp only [he] at h
  simp only [digits, ↓reduceIte, decide_eq_true_eq]
  rw [h, pack_complement hpos t ht]

end BinaryLog.Radix

