import RateSqrtTwelve
import Sqrt12.SphereSearch
import ECIdentity.Telescope
import ECIdentity.Support
import ECIdentity.Cone
import ECIdentity.Sector
import ECIdentity.Residue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 3–6: Parameter capacity, odd-step base-Y chain, and sphere-query bounds

This module proves the exact arithmetic and algebraic bridge between
`SqrtTwelveRate`'s rounded parameters (`a, d, g, k, A, B, Y`), the base-`Y`
odd-difference chain of Section 4.3 (`search.tex`), and the `2^(O(√n))` query
and degree bounds of Sections 4–6 (`K, N ≤ D_* Y^2`, `#queries ≤ D_*`).
-/

namespace Sqrt12.EllipticNetSphere

open Finset Real ECIdentity.Rate SqrtTwelveRate

section Parameters

/-- `1 ≤ a n` for `n > 1`. -/
theorem a_ge_one {n : ℕ} (hn : 1 < n) : 1 ≤ a n := by
  have h := a_positive hn
  exact_mod_cast (show (1 : ℝ) ≤ (a n : ℝ) by
    have : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn.le)
    exact this.trans (Nat.le_ceil _))

/-- `1 ≤ k n` for `n > 1`. -/
theorem k_ge_one {n : ℕ} (hn : 1 < n) : 1 ≤ k n := by
  have ha := a_positive hn
  exact Nat.ceil_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) / (2 * (a n : ℝ)))

/-- `Odd (B n)` for `n > 1` (since `B n = (2^(k n))^2 + 1` with `k n ≥ 1`). -/
theorem B_odd {n : ℕ} (hn : 1 < n) : Odd (B n) := by
  have hk := k_ge_one hn
  have hA : Even (A n) := by
    unfold A
    exact (show Even (2 : ℕ) from ⟨1, rfl⟩).pow_of_ne_zero (by omega)
  unfold B
  exact (hA.pow_of_ne_zero (by decide)).add_odd odd_one

/-- `B n ≥ 5` for `n > 1`. -/
theorem B_ge_five {n : ℕ} (hn : 1 < n) : 5 ≤ B n := by
  have hk := k_ge_one hn
  have hA : 2 ≤ A n := by
    unfold A
    exact (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by decide) hk
  unfold B
  nlinarith

/-- `Odd (Y n)` for `n > 1` (since `Y n = (B n)^(g n)`). -/
theorem Y_odd {n : ℕ} (hn : 1 < n) : Odd (Y n) :=
  (B_odd hn).pow

/-- Capacity of `a n` base-`B n` digits: `2 ^ n < (B n) ^ (a n)` for `n > 1` (`search.tex` line 37). -/
theorem B_pow_a_gt {n : ℕ} (hn : 1 < n) : 2 ^ n < (B n) ^ (a n) := by
  have ha := a_positive hn
  have hna : (n : ℝ) ≤ 2 * (k n : ℝ) * (a n : ℝ) := by
    have hk : (n : ℝ) / (2 * (a n : ℝ)) ≤ (k n : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ 2 * (a n : ℝ))
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    linarith
  have hna_nat : n ≤ 2 * k n * a n := by exact_mod_cast hna
  have hlt : 2 ^ (2 * k n) < B n := by
    unfold B A
    rw [← pow_mul, mul_comm (k n) 2]
    omega
  calc
    2 ^ n ≤ 2 ^ (2 * k n * a n) := Nat.pow_le_pow_right (by decide) hna_nat
    _ = (2 ^ (2 * k n)) ^ (a n) := pow_mul 2 (2 * k n) (a n)
    _ < (B n) ^ (a n) := Nat.pow_lt_pow_left hlt (by have := a_ge_one hn; omega)

/-- Capacity of `d n` base-`Y n` digits: `(B n) ^ (a n) ≤ (Y n) ^ (d n)` (`search.tex` line 37). -/
theorem Y_pow_d_ge {n : ℕ} (hn : 1 < n) : (B n) ^ (a n) ≤ (Y n) ^ (d n) := by
  have hd : 0 < d n := tuning.dim_pos hn
  have hgd : a n ≤ g n * d n := by
    have h1 : (a n : ℝ) / (d n : ℝ) ≤ (g n : ℝ) := Nat.le_ceil _
    have h2 : (a n : ℝ) ≤ (g n : ℝ) * (d n : ℝ) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (d n : ℝ))).mp h1
    exact_mod_cast h2
  unfold Y
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by have := B_ge_five hn; omega) hgd

/-- Upper bound on `a n`: `(a n : ℝ) ≤ √n + 1 ≤ 2 * √n` for `n > 1`. -/
theorem a_le_two_sqrt {n : ℕ} (hn : 1 < n) : (a n : ℝ) ≤ 2 * √(n : ℝ) := by
  have h1 : (a n : ℝ) < √(n : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have h2 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn.le)
  linarith

/-- Upper bound on `B n`: `(B n : ℝ) ≤ 2 ^ (√n + 3)` for `n > 1`, so `B n = 2^(O(√n))`! -/
theorem B_le_overhead {n : ℕ} (hn : 1 < n) :
    (B n : ℝ) ≤ (2 : ℝ) ^ (√(n : ℝ) + 3) := by
  have ha : √(n : ℝ) ≤ (a n : ℝ) := Nat.le_ceil _
  have hap := a_positive hn
  have hdiv : (n : ℝ) / (a n : ℝ) ≤ √(n : ℝ) := by
    rw [div_le_iff₀ hap]
    calc
      (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ √(n : ℝ) * (a n : ℝ) := mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)
  have hlog := (small_bounds hn).2
  have hpos : (0 : ℝ) < (B n : ℝ) := by have := B_ge_five hn; positivity
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hpos]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  linarith

/-- Upper bound on the total number of initial sphere queries `card_queryBox (a n) (B n)`:
`((queryBox (a n) (B n)).card : ℝ) ≤ 2 ^ (16 * √n)` for `n ≥ 4`! -/
theorem queryBox_overhead {n : ℕ} (hn : 4 ≤ n) :
    ((ECIdentity.Shell.queryBox (a n) (B n : ℤ)).card : ℝ) ≤ (2 : ℝ) ^ (16 * √(n : ℝ)) := by
  have hn1 : 1 < n := by omega
  have hsq : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hn
  have ha : (a n : ℝ) ≤ 2 * √(n : ℝ) := a_le_two_sqrt hn1
  have hB5 : 5 ≤ B n := B_ge_five hn1
  have hB : (B n : ℝ) ≤ (2 : ℝ) ^ (√(n : ℝ) + 3) := B_le_overhead hn1
  have hcard : (ECIdentity.Shell.queryBox (a n) (B n : ℤ)).card ≤
      a n * (10 * a n * B n) * (a n * B n ^ 2 + 1) := by
    rw [ECIdentity.Shell.card_queryBox]
    have h1 : (8 * (a n : ℤ) * (B n : ℤ) + 2).toNat ≤ 10 * a n * B n := by
      have ha1 := a_ge_one hn1
      rw [Int.toNat_le]
      push_cast
      nlinarith
    have h2 : (ECIdentity.Shell.budget (a n) (B n : ℤ) + 1).toNat ≤ a n * B n ^ 2 + 1 := by
      unfold ECIdentity.Shell.budget
      rw [Int.toNat_le]
      have hdiv : (((B n : ℤ) - 1) / 2) ^ 2 ≤ (B n : ℤ) ^ 2 := by
        have hle : ((B n : ℤ) - 1) / 2 ≤ (B n : ℤ) := by omega
        have hge : 0 ≤ ((B n : ℤ) - 1) / 2 := by omega
        nlinarith
      push_cast
      nlinarith [Int.natCast_nonneg (a n)]
    calc
      a n * ((8 * (a n : ℤ) * (B n : ℤ) + 2).toNat *
          (ECIdentity.Shell.budget (a n) (B n : ℤ) + 1).toNat)
        ≤ a n * ((10 * a n * B n) * (a n * B n ^ 2 + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = a n * (10 * a n * B n) * (a n * B n ^ 2 + 1) := by ring
  have hcard_r : ((ECIdentity.Shell.queryBox (a n) (B n : ℤ)).card : ℝ) ≤
      20 * (a n : ℝ) ^ 3 * (B n : ℝ) ^ 3 := by
    have h1 : ((ECIdentity.Shell.queryBox (a n) (B n : ℤ)).card : ℝ) ≤
        (a n : ℝ) * (10 * (a n : ℝ) * (B n : ℝ)) * ((a n : ℝ) * (B n : ℝ) ^ 2 + 1) := by
      exact_mod_cast hcard
    have ha1 : (1 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast a_ge_one hn1
    have hB1 : (1 : ℝ) ≤ (B n : ℝ) := by exact_mod_cast (by omega : 1 ≤ B n)
    have hplus : (a n : ℝ) * (B n : ℝ) ^ 2 + 1 ≤ 2 * (a n : ℝ) * (B n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hlin (x : ℝ) (hx : 0 ≤ x) : x ≤ 2 * (2 : ℝ) ^ x := by
    have h1 : x * Real.log 2 + 1 ≤ Real.exp (x * Real.log 2) := Real.add_one_le_exp _
    have h2 : (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hl : (1 : ℝ) / 2 ≤ Real.log 2 := log_two_lower
    rw [h2]
    nlinarith
  have hsq_le : √(n : ℝ) ≤ 2 * (2 : ℝ) ^ (√(n : ℝ)) := hlin _ (Real.sqrt_nonneg _)
  have ha3 : (a n : ℝ) ^ 3 ≤ 64 * (2 : ℝ) ^ (3 * √(n : ℝ)) := by
    calc
      (a n : ℝ) ^ 3 ≤ (2 * √(n : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) ha 3
      _ ≤ (2 * (2 * (2 : ℝ) ^ (√(n : ℝ)))) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = 64 * ((2 : ℝ) ^ (√(n : ℝ))) ^ (3 : ℕ) := by ring
      _ = 64 * (2 : ℝ) ^ (3 * √(n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 2; ring
  have hB3 : (B n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * √(n : ℝ) + 9) := by
    calc
      (B n : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (√(n : ℝ) + 3)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hB 3
      _ = (2 : ℝ) ^ (3 * √(n : ℝ) + 9) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
  have hconst : (1280 : ℝ) ≤ (2 : ℝ) ^ (11 : ℝ) := by norm_num
  calc
    ((ECIdentity.Shell.queryBox (a n) (B n : ℤ)).card : ℝ)
      ≤ 20 * (a n : ℝ) ^ 3 * (B n : ℝ) ^ 3 := hcard_r
    _ ≤ 20 * (64 * (2 : ℝ) ^ (3 * √(n : ℝ))) * (2 : ℝ) ^ (3 * √(n : ℝ) + 9) := by
        have h1 : 20 * (a n : ℝ) ^ 3 ≤ 20 * (64 * (2 : ℝ) ^ (3 * √(n : ℝ))) :=
          mul_le_mul_of_nonneg_left ha3 (by norm_num)
        exact mul_le_mul h1 hB3 (by positivity) (by positivity)
    _ = 1280 * ((2 : ℝ) ^ (3 * √(n : ℝ)) * (2 : ℝ) ^ (3 * √(n : ℝ) + 9)) := by ring
    _ ≤ (2 : ℝ) ^ (11 : ℝ) * (2 : ℝ) ^ (6 * √(n : ℝ) + 9) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show 3 * √(n : ℝ) + (3 * √(n : ℝ) + 9) = 6 * √(n : ℝ) + 9 by ring]
        exact mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (2 : ℝ) ^ (6 * √(n : ℝ) + 20) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
    _ ≤ (2 : ℝ) ^ (16 * √(n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)

end Parameters

section OddChain

/-- Split a natural digit `c` into a list of 0, 1, or 2 positive odd numbers
summing to `c`: `0 ↦ []`, odd `c ↦ [c]`, positive even `c ↦ [c - 1, 1]`. -/
def splitOdd (c : ℕ) : List ℕ :=
  if c = 0 then []
  else if c % 2 = 1 then [c]
  else [c - 1, 1]

theorem splitOdd_sum (c : ℕ) : (splitOdd c).sum = c := by
  unfold splitOdd
  split_ifs <;> simp <;> omega

theorem splitOdd_odd {c b : ℕ} (hb : b ∈ splitOdd c) : Odd b ∧ 0 < b ∧ b ≤ c := by
  unfold splitOdd at hb
  split_ifs at hb with h0 h1
  · simp at hb
  · simp at hb
    subst hb
    exact ⟨Nat.odd_iff.mpr h1, by omega, le_rfl⟩
  · simp at hb
    rcases hb with rfl | rfl
    · exact ⟨Nat.odd_iff.mpr (by omega), by omega, by omega⟩
    · exact ⟨odd_one, by decide, by omega⟩

theorem splitOdd_length (c : ℕ) : (splitOdd c).length ≤ 2 := by
  unfold splitOdd
  split_ifs <;> simp

/-- Base-`Y` odd-step decomposition of any integer `M < Y^d` (`search.tex` Section 4.3):
returns a list of `(digit, place)` pairs `(c_j, h_j)` with `c_j` odd, `0 < c_j < Y`,
`h_j < d`, length `≤ 2 * d`, and `∑ c_j * Y^(h_j) = M`. -/
def oddSteps (Y : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | d + 1, h, M =>
      ((splitOdd (M % Y)).map (fun c => (c, h))) ++ oddSteps Y d (h + 1) (M / Y)

theorem oddSteps_length (Y d h M : ℕ) : (oddSteps Y d h M).length ≤ 2 * d := by
  induction d generalizing h M with
  | zero => simp [oddSteps]
  | succ d ih =>
      simp only [oddSteps, List.length_append, List.length_map]
      have h1 := splitOdd_length (M % Y)
      have h2 := ih (h + 1) (M / Y)
      omega

theorem oddSteps_sum {Y : ℕ} (hY : 1 < Y) (d h M : ℕ) (hM : M < Y ^ d) :
    ((oddSteps Y d h M).map (fun p => p.1 * Y ^ p.2)).sum = M * Y ^ h := by
  induction d generalizing h M with
  | zero =>
      simp only [pow_zero] at hM
      have : M = 0 := by omega
      subst this
      simp [oddSteps]
  | succ d ih =>
      simp only [oddSteps, List.map_append, List.sum_append, List.map_map]
      have hdiv : M / Y < Y ^ d := by
        rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← pow_succ']
        exact hM
      have hfirst : ((splitOdd (M % Y)).map (fun x => x * Y ^ h)).sum = (M % Y) * Y ^ h := by
        have hlin (l : List ℕ) : (l.map (fun x => x * Y ^ h)).sum = l.sum * Y ^ h := by
          induction l with
          | nil => simp
          | cons a l ihl => simp [ihl, add_mul]
        rw [hlin, splitOdd_sum]
      change ((splitOdd (M % Y)).map (fun x => x * Y ^ h)).sum +
          ((oddSteps Y d (h + 1) (M / Y)).map (fun p => p.1 * Y ^ p.2)).sum = M * Y ^ h
      rw [hfirst, ih (h + 1) (M / Y) hdiv]
      have hmod := Nat.div_add_mod M Y
      calc
        M % Y * Y ^ h + M / Y * Y ^ (h + 1)
          = (Y * (M / Y) + M % Y) * Y ^ h := by rw [pow_succ]; ring
        _ = M * Y ^ h := by rw [hmod]

theorem oddSteps_props {Y : ℕ} (hY : 1 < Y) (d h M : ℕ)
    {p : ℕ × ℕ} (hp : p ∈ oddSteps Y d h M) :
    Odd p.1 ∧ 0 < p.1 ∧ p.1 < Y ∧ h ≤ p.2 ∧ p.2 < h + d := by
  induction d generalizing h M with
  | zero => simp [oddSteps] at hp
  | succ d ih =>
      simp only [oddSteps, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨c, hc, rfl⟩ | hrest
      · obtain ⟨hodd, hpos, hle⟩ := splitOdd_odd hc
        exact ⟨hodd, hpos, hle.trans_lt (Nat.mod_lt M (by omega)), le_rfl, by omega⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ih (h + 1) (M / Y) hrest
        exact ⟨h1, h2, h3, by omega, by omega⟩

end OddChain

end Sqrt12.EllipticNetSphere

#print axioms Sqrt12.EllipticNetSphere.B_odd
#print axioms Sqrt12.EllipticNetSphere.Y_odd
#print axioms Sqrt12.EllipticNetSphere.B_pow_a_gt
#print axioms Sqrt12.EllipticNetSphere.Y_pow_d_ge
#print axioms Sqrt12.EllipticNetSphere.B_le_overhead
#print axioms Sqrt12.EllipticNetSphere.queryBox_overhead
#print axioms Sqrt12.EllipticNetSphere.oddSteps_length
#print axioms Sqrt12.EllipticNetSphere.oddSteps_sum
#print axioms Sqrt12.EllipticNetSphere.oddSteps_props
