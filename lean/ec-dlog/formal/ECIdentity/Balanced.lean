import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squared norm of a balanced radix expansion

Coordinates are ordered from the least significant digit. The carry vector has
one more entry than the digit vector. Its first entry is the incoming carry at
digit zero and its last entry is the outgoing carry at the top digit.

The comparison of squared norms allows arbitrary integer competitor digits.
It does not require oddness of the radix. Oddness gives existence throughout
the centered interval.
-/

namespace ECIdentity.Balanced

open Finset

variable {d : ℕ} {B : ℤ}

/-- Integer represented by a digit vector. -/
def value (B : ℤ) (x : Fin d → ℤ) : ℤ := ∑ i, x i * B ^ i.val

/-- Squared Euclidean norm over the integers. -/
def normSq (x : Fin d → ℤ) : ℤ := ∑ i, x i ^ 2

/-- Pointwise bound, avoiding division and rounding. -/
def IsBalanced (B : ℤ) (x : Fin d → ℤ) : Prop := ∀ i, 2 * |x i| ≤ B - 1

lemma value_succ (B : ℤ) (x : Fin (d+1) → ℤ) :
    value B x = x 0 + B * value B (Fin.tail x) := by
  unfold value
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.tail, pow_succ]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

/-- Reading the coordinates backwards constructs integral carries. The initial
carry exactly measures the discrepancy of the two represented integers. -/
theorem carries (B : ℤ) (x y : Fin d → ℤ) :
    ∃ c : Fin (d+1) → ℤ, c 0 = value B x - value B y ∧ c (Fin.last d) = 0 ∧
      ∀ i : Fin d, y i - x i = B * c i.succ - c i.castSucc := by
  induction d with
  | zero =>
    exact ⟨fun _ => 0, by simp [value], rfl, fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨c, hc0, hcl, hrel⟩ := ih (Fin.tail x) (Fin.tail y)
    refine ⟨Fin.cons (value B x - value B y) c, Fin.cons_zero _ _, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hcl]
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, hc0,
        value_succ B x, value_succ B y]
      ring
    | succ j =>
      rw [Fin.cons_succ, Fin.castSucc_succ, Fin.cons_succ]
      exact hrel j

theorem carries_of_value_eq {x y : Fin d → ℤ} (heq : value B x = value B y) :
    ∃ c : Fin (d+1) → ℤ, c 0 = 0 ∧ c (Fin.last d) = 0 ∧
      ∀ i : Fin d, y i - x i = B * c i.succ - c i.castSucc := by
  obtain ⟨c, hc0, hcl, hrel⟩ := carries B x y
  exact ⟨c, by rw [hc0, heq, sub_self], hcl, hrel⟩

/-- A nonzero outgoing carry pays for the increase in absolute carry.
The leftover square is positive when the incoming carry is zero. -/
lemma carry_margin {t p c : ℤ} (hB : 1 ≤ B) (ht : t = B*c - p) (hc : c ≠ 0) :
    |c| - |p| ≤ |t| - (B-1) := by
  have htri := abs_add_le t p
  rw [show t + p = B*c by omega, abs_mul, abs_of_nonneg (by omega : 0 ≤ B)] at htri
  have hmul := mul_nonneg (by omega : 0 ≤ B - 1) (sub_nonneg.mpr (Int.one_le_abs hc))
  nlinarith only [htri, hmul]

theorem carry_step {t p c : ℤ} (hB : 1 ≤ B) (ht : t = B*c - p) :
    (B-1) * (|c| - |p|) ≤ |t| ^ 2 - (B-1) * |t| := by
  by_cases hc : c = 0
  · simp only [ht, hc, mul_zero, zero_sub, abs_neg, abs_zero]
    nlinarith only [sq_nonneg |p|]
  have hle := mul_le_mul_of_nonneg_left (carry_margin hB ht hc) (by omega : 0 ≤ B-1)
  nlinarith only [hle, sq_nonneg (|t| - (B-1))]

theorem carry_step_strict {t p c : ℤ} (hB : 1 ≤ B) (ht : t = B*c - p)
    (hp : p = 0) (hc : c ≠ 0) :
    (B-1) * (|c| - |p|) < |t| ^ 2 - (B-1) * |t| := by
  have h := carry_margin hB ht hc
  have hle := mul_le_mul_of_nonneg_left h (by omega : 0 ≤ B-1)
  have hpos : 0 < |t| - (B-1) := by
    rw [hp, abs_zero] at h
    have := Int.one_le_abs hc
    omega
  nlinarith only [hle, sq_pos_of_pos hpos]

lemma digit_step {a b : ℤ} (ha : 2 * |a| ≤ B-1) :
    |b-a| ^ 2 - (B-1) * |b-a| ≤ b ^ 2 - a ^ 2 := by
  have h := neg_le_abs (a * (b-a))
  rw [abs_mul] at h
  rw [sq_abs]
  nlinarith only [h, mul_le_mul_of_nonneg_right ha (abs_nonneg (b-a))]

/-- Nonidentical digit vectors generate a nonzero carry from a zero one. -/
lemma carry_start {x y : Fin d → ℤ} {c : Fin (d+1) → ℤ} (hc0 : c 0 = 0)
    (hrel : ∀ i : Fin d, y i - x i = B * c i.succ - c i.castSucc) (hne : x ≠ y) :
    ∃ i : Fin d, c i.castSucc = 0 ∧ c i.succ ≠ 0 := by
  by_contra hn
  have hz : ∀ j, c j = 0 := by
    intro j
    induction j using Fin.induction with
    | zero => exact hc0
    | succ i hi =>
      by_contra h
      exact hn ⟨i, hi, h⟩
  apply hne
  funext i
  have h := hrel i
  rw [hz, hz, mul_zero, sub_zero] at h
  exact (sub_eq_zero.mp h).symm

lemma carry_telescope (c : Fin (d+1) → ℤ) (hc0 : c 0 = 0) (hcl : c (Fin.last d) = 0) :
    (∑ i : Fin d, (B-1) * (|c i.succ| - |c i.castSucc|)) = 0 := by
  have h := (Fin.sum_univ_succ (fun j => |c j|)).symm.trans
    (Fin.sum_univ_castSucc (fun j => |c j|))
  simp only [hc0, hcl, abs_zero, zero_add, add_zero] at h
  rw [← mul_sum, sum_sub_distrib, h, sub_self, mul_zero]

/-- A balanced vector has strictly smaller squared norm than every distinct
integer vector representing the same integer. -/
theorem normSq_lt_of_ne {x y : Fin d → ℤ} (hB : 1 ≤ B) (hx : IsBalanced B x)
    (heq : value B x = value B y) (hne : x ≠ y) : normSq x < normSq y := by
  obtain ⟨c, hc0, hcl, hrel⟩ := carries_of_value_eq heq
  obtain ⟨j, hp, hc⟩ := carry_start hc0 hrel hne
  have h : (∑ i : Fin d, (B-1) * (|c i.succ| - |c i.castSucc|)) <
      ∑ i : Fin d, (y i ^ 2 - x i ^ 2) := by
    apply sum_lt_sum
    · intro i _
      exact (carry_step hB (hrel i)).trans (digit_step (hx i))
    · exact ⟨j, mem_univ _, (carry_step_strict hB (hrel j) hp hc).trans_le (digit_step (hx j))⟩
  rw [carry_telescope c hc0 hcl, sum_sub_distrib] at h
  exact sub_pos.mp h

theorem unique_minimum {x : Fin d → ℤ} (hB : 1 ≤ B) (hx : IsBalanced B x) :
    ∀ y : Fin d → ℤ, value B y = value B x →
      normSq x ≤ normSq y ∧ (normSq x = normSq y ↔ x = y) := by
  intro y heq
  by_cases h : x = y
  · subst y
    simp
  have hlt := normSq_lt_of_ne hB hx heq.symm h
  exact ⟨hlt.le, iff_of_false hlt.ne h⟩

theorem eq_of_value_eq {x y : Fin d → ℤ} (hB : 1 ≤ B)
    (hx : IsBalanced B x) (hy : IsBalanced B y) (heq : value B x = value B y) : x = y := by
  by_contra h
  exact (normSq_lt_of_ne hB hx heq h).not_ge (unique_minimum hB hy x heq).1

/-- A balanced expansion always lies in the centered interval. -/
theorem value_bound {x : Fin d → ℤ} (hB : 1 ≤ B) (hx : IsBalanced B x) :
    2 * |value B x| ≤ B ^ d - 1 := by
  induction d with
  | zero => simp [value]
  | succ d ih =>
    have ht : IsBalanced B (Fin.tail x) := fun i => hx i.succ
    rw [value_succ, pow_succ]
    have hab := abs_add_le (x 0) (B * value B (Fin.tail x))
    have hB0 : 0 ≤ B := by omega
    rw [abs_mul, abs_of_nonneg hB0] at hab
    nlinarith only [hab, hx 0, mul_le_mul_of_nonneg_left (ih ht) hB0]

/-- Split off one centered digit. The remaining quotient fits the shorter
interval because the odd power of the radix excludes an endpoint tie. -/
lemma split_digit {m : ℤ} (hB : 1 ≤ B) (hodd : Odd B)
    (hm : 2 * |m| ≤ B ^ (d+1) - 1) :
    ∃ a q : ℤ, 2 * |a| ≤ B - 1 ∧ 2 * |q| ≤ B ^ d - 1 ∧ a + B * q = m := by
  have hpow : Odd (B ^ d) := hodd.pow
  obtain ⟨h, hh⟩ := hodd
  let q := (m + h) / B
  let a := (m + h) % B - h
  have hsum : a + B * q = m := by
    dsimp [a, q]
    have := Int.mul_ediv_add_emod (m+h) B
    omega
  have ha : 2 * |a| ≤ B - 1 := by
    have hn := Int.emod_nonneg (m+h) (by omega : B ≠ 0)
    have hu := Int.emod_lt_of_pos (m+h) (by omega : 0 < B)
    have had : |a| ≤ h := by
      apply abs_le.mpr
      dsimp [a]
      omega
    omega
  refine ⟨a, q, ha, ?_, hsum⟩
  have hab := abs_sub m a
  rw [show m - a = B*q by omega, abs_mul, abs_of_nonneg (by omega : 0 ≤ B)] at hab
  rw [pow_succ] at hm
  obtain ⟨k, hk⟩ := hpow
  by_contra hq
  have hbig : B ^ d + 1 ≤ 2 * |q| := by omega
  nlinarith only [hab, hm, ha, mul_le_mul_of_nonneg_left hbig (by omega : 0 ≤ B)]

/-- Every integer in the centered interval has a balanced representation. -/
theorem exists_balanced {m : ℤ} (hB : 1 ≤ B) (hodd : Odd B)
    (hm : 2 * |m| ≤ B ^ d - 1) :
    ∃ x : Fin d → ℤ, IsBalanced B x ∧ value B x = m := by
  induction d generalizing m with
  | zero =>
    rw [pow_zero] at hm
    refine ⟨fun _ => 0, fun i => Fin.elim0 i, ?_⟩
    simp only [value, sum_empty, univ_eq_empty]
    have hab : |m| ≤ 0 := by omega
    exact (abs_nonpos_iff.mp hab).symm
  | succ d ih =>
    obtain ⟨a, q, ha, hq, hsum⟩ := split_digit hB hodd hm
    obtain ⟨x, hx, hv⟩ := ih hq
    refine ⟨Fin.cons a x, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using ha
      | succ j => simpa only [Fin.cons_succ] using hx j
    · rw [value_succ, Fin.cons_zero, Fin.tail_cons, hv, hsum]

theorem existsUnique_iff {m : ℤ} (hB : 1 ≤ B) (hodd : Odd B) :
    (∃! x : Fin d → ℤ, IsBalanced B x ∧ value B x = m) ↔ 2 * |m| ≤ B ^ d - 1 := by
  constructor
  · rintro ⟨x, ⟨hx, rfl⟩, _⟩
    exact value_bound hB hx
  · intro hm
    obtain ⟨x, hx, hv⟩ := exists_balanced hB hodd hm
    refine ⟨x, ⟨hx, hv⟩, ?_⟩
    rintro y ⟨hy, hv'⟩
    exact eq_of_value_eq hB hy hx (hv'.trans hv.symm)

/-! ### Quantitative bounds -/

/-- The total variation of the signed carries is an additional lower bound
on the norm cost. This controls each carry as well as the number of changes
in the sequence. -/
theorem carry_step_variation {t p c : ℤ} (hB : 2 ≤ B) (ht : t = B*c - p) :
    (B-1) * (|c| - |p|) + |c-p| ≤ |t| ^ 2 - (B-1) * |t| := by
  by_cases hc : c = 0
  · simp only [ht, hc, mul_zero, zero_sub, abs_neg, abs_zero]
    nlinarith only [Int.le_self_sq |p|]
  let k := |t| - (B-1)
  have hmargin : |c| - |p| ≤ k := carry_margin (by omega) ht hc
  have hk : |k| ≤ k ^ 2 := by simpa only [sq_abs] using Int.le_self_sq |k|
  have hdist : |c-p| ≤ |k| + k - (|c| - |p|) := by
    have hkp := le_abs_self k
    have hkn := neg_le_abs k
    have hpp := le_abs_self p
    have hpn := neg_le_abs p
    apply abs_le.mpr
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · rw [abs_of_neg hneg]
      have h : p - c ≤ k := by
        have hp := mul_nonneg (by omega : 0 ≤ B-1) (by omega : 0 ≤ -c-1)
        dsimp [k]
        nlinarith only [hp, ht, neg_le_abs t]
      omega
    · rw [abs_of_pos hpos]
      have h : c - p ≤ k := by
        have hp := mul_nonneg (by omega : 0 ≤ B-1) (by omega : 0 ≤ c-1)
        dsimp [k]
        nlinarith only [hp, ht, le_abs_self t]
      omega
  have hmul := mul_nonneg (by omega : 0 ≤ B-2) (sub_nonneg.mpr hmargin)
  dsimp [k] at hk hdist hmul
  nlinarith only [hk, hdist, hmul]

theorem variation_le {x y : Fin d → ℤ} {c : Fin (d+1) → ℤ}
    (hB : 2 ≤ B) (hx : IsBalanced B x) (hc0 : c 0 = 0) (hcl : c (Fin.last d) = 0)
    (hrel : ∀ i : Fin d, y i - x i = B * c i.succ - c i.castSucc) :
    (∑ i : Fin d, |c i.succ - c i.castSucc|) ≤ normSq y - normSq x := by
  have h : (∑ i : Fin d, ((B-1) * (|c i.succ| - |c i.castSucc|) +
      |c i.succ - c i.castSucc|)) ≤ ∑ i : Fin d, (y i ^ 2 - x i ^ 2) := by
    apply sum_le_sum
    intro i _
    exact (carry_step_variation hB (hrel i)).trans (digit_step (hx i))
  rw [sum_add_distrib, carry_telescope c hc0 hcl, zero_add, sum_sub_distrib] at h
  exact h

/-- Any path from its initial to its final entry must travel at least
the two distances to and from any chosen intermediate point. -/
lemma variation_via (c : Fin (d+1) → ℤ) (j : Fin (d+1)) :
    |c j - c 0| + |c (Fin.last d) - c j| ≤ ∑ i : Fin d, |c i.succ - c i.castSucc| := by
  induction d with
  | zero =>
    have hj : j = 0 := by omega
    simp [hj, Fin.last_zero]
  | succ d ih =>
    rw [Fin.sum_univ_succ, Fin.castSucc_zero, ← Fin.succ_last]
    simp only [Fin.castSucc_succ]
    have ht (i : Fin (d+1)) :
        |c i.succ - c (Fin.succ 0)| + |c (Fin.last d).succ - c i.succ| ≤
          ∑ k : Fin d, |c k.succ.succ - c k.castSucc.succ| := ih (Fin.tail c) i
    cases j using Fin.cases with
    | zero =>
      have hh := ht 0
      have htri := abs_sub_le (c (Fin.last d).succ) (c (Fin.succ 0)) (c 0)
      simp only [sub_self, abs_zero, zero_add] at hh ⊢
      omega
    | succ j =>
      have hh := ht j
      have htri := abs_sub_le (c j.succ) (c (Fin.succ 0)) (c 0)
      omega

/-- Every individual carry is bounded in magnitude by half the norm gap. -/
theorem carry_bound {x y : Fin d → ℤ} {c : Fin (d+1) → ℤ}
    (hB : 2 ≤ B) (hx : IsBalanced B x) (hc0 : c 0 = 0) (hcl : c (Fin.last d) = 0)
    (hrel : ∀ i : Fin d, y i - x i = B * c i.succ - c i.castSucc) (j : Fin (d+1)) :
    2 * |c j| ≤ normSq y - normSq x := by
  have h := (variation_via c j).trans (variation_le hB hx hc0 hcl hrel)
  rwa [hc0, hcl, sub_zero, zero_sub, abs_neg, ← two_mul] at h

/-- The strict gap is at least two, even without a parity assumption. -/
theorem normSq_gap {x y : Fin d → ℤ} (hB : 2 ≤ B) (hx : IsBalanced B x)
    (heq : value B x = value B y) (hne : x ≠ y) : normSq x + 2 ≤ normSq y := by
  obtain ⟨c, hc0, hcl, hrel⟩ := carries_of_value_eq heq
  obtain ⟨i, _, hc⟩ := carry_start hc0 hrel hne
  have h := carry_bound hB hx hc0 hcl hrel i.succ
  have := Int.one_le_abs hc
  omega

theorem normSq_bound {x : Fin d → ℤ} (hx : IsBalanced B x) :
    normSq x ≤ d * ((B-1)/2) ^ 2 := by
  have h : normSq x ≤ ∑ _i : Fin d, ((B-1)/2) ^ 2 := by
    apply sum_le_sum
    intro i _
    have hi := hx i
    have hle : |x i| ≤ (B-1)/2 := by omega
    rw [← sq_abs (x i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hle _
  simpa using h

end ECIdentity.Balanced

#print axioms ECIdentity.Balanced.carries
#print axioms ECIdentity.Balanced.carries_of_value_eq
#print axioms ECIdentity.Balanced.carry_step
#print axioms ECIdentity.Balanced.carry_step_strict
#print axioms ECIdentity.Balanced.normSq_lt_of_ne
#print axioms ECIdentity.Balanced.unique_minimum
#print axioms ECIdentity.Balanced.eq_of_value_eq
#print axioms ECIdentity.Balanced.value_bound
#print axioms ECIdentity.Balanced.exists_balanced
#print axioms ECIdentity.Balanced.existsUnique_iff
#print axioms ECIdentity.Balanced.carry_step_variation
#print axioms ECIdentity.Balanced.variation_le
#print axioms ECIdentity.Balanced.carry_bound
#print axioms ECIdentity.Balanced.normSq_gap
#print axioms ECIdentity.Balanced.normSq_bound
