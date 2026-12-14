import Mathlib.Algebra.BigOperators.Ring.Finset
import BinaryLog.DigitBasic
import BinaryLog.MaskBasic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Safety margins for complementary digits

At each binary scale a position away from the edges contributes at most
one set bit between its two shifted digits. Their lower bits sum to at
least the scale minus one. Unsafe positions cost at most twice the scale
each. The strict count in `Mask.Good` leaves the margin used to peel
square factors in `Hasse.augmented_span`.
-/

namespace BinaryLog.Digits

open Finset BinaryLog.Mask

variable {d k q : ℕ} {v t : Fin d → ℕ}

/-- Conclusions for a good mask, with either choice of the distinguished
digit. The last three inequalities are in the form used by the Hasse
derivative argument, with the carry dimension equal to the digit count. -/
structure Valid (d k q : ℕ) (t : Fin d → ℕ) (p : Fin d) : Prop where
  ht : ∀ i, t i < q
  total : (∑ i, digits q t p i) + q/2 = d*(q-1)
  ha : ∀ i, digits q t p i + (d+1) < q
  htot : (d-1)*q + (2*d*(d+2)+3) < ∑ i, digits q t p i
  hgap : ∀ l : ℕ, 1 ≤ l → l ≤ d+1 → ∀ b : ℕ, b < k →
    2 * (2*d*(d+2)+3) + 2^b * (∑ i, (digits q t p i+l) / 2^b % 2) <
      q + ∑ i, (digits q t p i+l) % (2^b)

theorem top_safe (hk : 0 < k) (hq : q = 2^k) (hg : Good d k v)
    (hv : ∀ i, v i < q) (i : Fin d) : d+3 ≤ v i ∧ v i + d+3 < q := by
  have h := hg (k-1) (by omega)
  rw [show k-(k-1) = 1 by omega, pow_one] at h
  have hs : ¬ bad d (2^(k-1)) (v i) := by
    intro hi
    have hp := Finset.card_pos.mpr
      (show (univ.filter fun j => bad d (2^(k-1)) (v j)).Nonempty from
        ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩)
    omega
  have hp : q = 2^(k-1) + 2^(k-1) := by
    rw [← Nat.mul_two, ← pow_succ, show k-1+1 = k by omega, hq]
  unfold bad at hs
  specialize hv i
  by_cases hx : v i < 2^(k-1)
  · rw [Nat.mod_eq_of_lt hx] at hs
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hs
    omega

/-- The end-around carry cannot wrap a single digit past the radix. -/
theorem no_wrap (hk : 0 < k) (hq : q = 2^k) (hg : Good d k v)
    (hv : ∀ i, v i < q) : ∀ i, v i + 1 < q := by
  intro i
  have := top_safe hk hq hg hv i
  omega

theorem pair_sum (p i : Fin d) (hq : q = q/2 + q/2) (ht : t i < q) :
    digits q t p (i,true) + digits q t p (i,false) +
      (if i=p then q/2 else 0) = q-1 := by
  simp only [digits, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> omega

theorem sum_digits (p : Fin d) (hq : q = q/2 + q/2) (ht : ∀ i, t i < q) :
    (∑ i, digits q t p i) + q/2 = d*(q-1) := by
  have h := Finset.sum_congr (s₁ := univ) rfl fun i _ => pair_sum p i hq (ht i)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ p (fun _ => q/2)] at h
  simpa only [Fintype.sum_prod_type, Fintype.sum_bool, mem_univ, ↓reduceIte,
    Finset.sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using h

/-- A complementary pair always has complementary remainders, even after
removing the most significant bit of a single digit. -/
private theorem complementary {B x y : ℕ} (hb : 0 < B) (h : B ∣ x+y+1) :
    x%B + y%B + 1 = B := by
  have hd : B ∣ x%B+y%B+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod (x%B+y%B) B 1, ← Nat.add_mod, Nat.mod_add_mod,
        Nat.mod_eq_zero_of_dvd h]
  have hx := Nat.mod_lt x hb
  have hy := Nat.mod_lt y hb
  obtain ⟨u, hu⟩ := hd
  by_cases hu0 : u = 0
  · rw [hu0, mul_zero] at hu
    omega
  by_cases hu1 : u = 1
  · rw [hu1, mul_one] at hu
    exact hu
  have := Nat.mul_le_mul_left B (show 2 ≤ u by omega)
  omega

private theorem add_small {B x l : ℕ} (h : x%B + l < B) :
    (x+l)/B = x/B ∧ (x+l)%B = x%B + l :=
  (Nat.div_mod_unique (show 0 < B by omega)).mpr
    ⟨by have := Nat.mod_add_div x B; omega, h⟩

theorem lower_unchanged {B : ℕ} (p i : Fin d) (hdiv : B ∣ q/2) :
    digits q t p (i,false) % B = t i % B := by
  simp only [digits, Bool.false_eq_true, ↓reduceIte]
  split_ifs with h
  · have hsub := Nat.sub_add_cancel h.2
    calc
      _ = ((t i - q/2) + q/2) % B := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, add_zero, Nat.mod_mod]
      _ = _ := by rw [hsub]
  · rw [Nat.sub_zero]

/-- At any binary scale, before a shift, the low parts sum to one less
than the scale. The next two bits are not both set. -/
theorem pair_binary (p i : Fin d) {b : ℕ} (hb : b < k) (hq : q = 2^k)
    (hti : t i < q) :
    let x := digits q t p (i,true)
    let y := digits q t p (i,false)
    let B := 2^b
    x % B + y % B + 1 = B ∧ B * (x / B % 2 + y / B % 2) ≤ B := by
  let x := digits q t p (i,true)
  let y := digits q t p (i,false)
  let B := 2^b
  have hhalf : q = 2^(k-1) * 2 := by rw [← pow_succ, show k-1+1 = k by omega, hq]
  have hsum : x+y+1 = 2^k ∨ x+y+1 = 2^(k-1) := by
    have he : x+y+(if i=p then q/2 else 0) = q-1 := pair_sum p i (by omega) hti
    have hp : 0 < 2^(k-1) := by positivity
    split_ifs at he <;> omega
  have hlow : x%B + y%B + 1 = B := by
    apply complementary (by unfold B; positivity)
    rcases hsum with h|h <;> rw [h] <;> exact pow_dvd_pow 2 (by omega)
  have hnext : x%(B*2) + y%(B*2) + 1 ≤ B*2 := by
    by_cases h : b+1 < k
    · apply le_of_eq
      apply complementary (by unfold B; positivity)
      unfold B
      rw [← pow_succ]
      rcases hsum with hs|hs <;> rw [hs] <;> exact pow_dvd_pow 2 (by omega)
    · have hh : B*2 = 2^k := by
        unfold B
        rw [← pow_succ, show b+1=k by omega]
      have := Nat.mod_le x (B*2)
      have := Nat.mod_le y (B*2)
      omega
  refine ⟨hlow,?_⟩
  change B * (x / B % 2 + y / B % 2) ≤ B
  rw [Nat.mul_add]
  rw [Nat.mod_mul, Nat.mod_mul] at hnext
  omega

/-- Uniform cost bound per digit pair, including those near a boundary. -/
theorem pair_cost (p i : Fin d) {b l : ℕ} (hb : b < k) (hq : q = 2^k)
    (hti : t i < q) (hcarry : v i ≤ t i ∧ t i ≤ v i+1) (hl : l ≤ d+1) :
    let x := digits q t p (i,true) + l
    let y := digits q t p (i,false) + l
    let B := 2^b
    B * (x/B%2 + y/B%2) ≤ x%B + y%B + 1 + (if bad d B (v i) then B*2 else 0) := by
  let x := digits q t p (i,true)
  let y := digits q t p (i,false)
  let B := 2^b
  change B * ((x+l)/B%2 + (y+l)/B%2) ≤
    (x+l)%B + (y+l)%B + 1 + (if bad d B (v i) then B*2 else 0)
  split_ifs with hi
  · have h : B * ((x+l)/B%2 + (y+l)/B%2) ≤ B * 2 :=
      Nat.mul_le_mul_left B (by omega)
    omega
  · have he : x%B+y%B+1=B ∧ B*(x/B%2+y/B%2) ≤ B := pair_binary p i hb hq hti
    have hhalf : q/2 = 2^(k-1) := by
      have hhalf : q = 2^(k-1)*2 := by rw [← pow_succ, show k-1+1 = k by omega, hq]
      omega
    have hdiv : B ∣ q/2 := by rw [hhalf]; exact pow_dvd_pow 2 (by omega)
    have hy : y%B = t i%B := lower_unchanged p i hdiv
    unfold bad at hi
    have hh := (add_small (x := v i) (B := B) (l := t i - v i) (by omega)).2
    rw [Nat.add_sub_of_le hcarry.1] at hh
    obtain ⟨hx1,hx2⟩ := add_small (x := x) (B := B) (l := l) (by omega)
    obtain ⟨hy1,hy2⟩ := add_small (x := y) (B := B) (l := l) (by omega)
    rw [hx1,hx2,hy1,hy2]
    omega

/-- Sum the pair bounds at a fixed scale. -/
theorem weight_bound (p : Fin d) {b l : ℕ} (hb : b < k) (hq : q = 2^k)
    (ht : ∀ i, t i < q) (hcarry : ∀ i, v i ≤ t i ∧ t i ≤ v i+1) (hl : l ≤ d+1) :
    let B := 2^b
    B * (∑ i, (digits q t p i+l)/B%2) ≤ (∑ i, (digits q t p i+l)%B) + d +
      (univ.filter fun i => bad d B (v i)).card * (B*2) := by
  have hsum := Finset.sum_le_sum (s := univ)
    fun i _ => pair_cost p i hb hq (ht i) (hcarry i) hl
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, card_univ, Fintype.card_fin,
    Nat.nsmul_eq_mul, mul_one] at hsum ⊢
  simpa only [Nat.mul_left_comm] using hsum

/-- All degree and binary-weight margins needed for Hasse
differentiation and square peeling. -/
theorem valid (p : Fin d) (hd : 3 ≤ d) (hq : q = 2^k) (hsize : 256*d^2 ≤ q)
    (hg : Good d k v) (hv : ∀ i, v i < q)
    (ht : ∀ i, v i ≤ t i ∧ t i ≤ v i+1) : Valid d k q t p := by
  have hmargin : 2*(2*(2*d*(d+2)+3)+d) < q := by nlinarith
  have hk : 0 < k := by
    by_contra h
    rw [show k = 0 by omega, pow_zero] at hq
    omega
  have heven : q = q/2 + q/2 := by
    have he : q = 2^(k-1)*2 := by rw [← pow_succ, show k-1+1 = k by omega, hq]
    omega
  have hti (i : Fin d) : t i < q := by
    have := no_wrap hk hq hg hv i
    specialize ht i
    omega
  have htot := sum_digits p heven hti
  refine ⟨hti, htot, ?_, ?_, ?_⟩
  · rintro ⟨i,b⟩
    have := top_safe hk hq hg hv i
    specialize ht i
    cases b <;> simp only [digits, Bool.false_eq_true, ↓reduceIte] <;> omega
  · have heq : (d-1)*q + q = d*q := by
      rw [← Nat.succ_mul, show (d-1).succ = d by omega]
    have heq' : d*(q-1) + d = d*q := by
      rw [← Nat.mul_succ, show (q-1).succ = q by omega]
    omega
  · intro l _ hl b hb
    have h := weight_bound p hb hq hti ht hl
    have hp : 0 < 2^b := by positivity
    have heq : 2^(k-b)*2^b = q := by
      rw [← pow_add, Nat.sub_add_cancel hb.le, hq]
    have hcount := (Nat.mul_lt_mul_right hp).mpr (hg b hb)
    rw [heq, Nat.mul_assoc] at hcount
    simp only [← Nat.mul_assoc _ _ 2] at h
    omega

end BinaryLog.Digits
