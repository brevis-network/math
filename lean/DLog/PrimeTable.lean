import DLog.Recover
import DLog.Auxiliary

/-!
# A bounded supply of valid auxiliary primes

An elementary least-common-multiple bound gives a finite search interval.
The product of the lifted bases is used to count excluded prime divisors.
-/

namespace DLog.PrimeTable

open Finset DLog.FiniteField DLog.Recover DLog.Auxiliary

/-- An explicit upper bound for the `k`th prime (counting from one). -/
def searchLimit (k : ℕ) : ℕ := 4 * (Nat.clog 2 (k + 1) + 1) * (k + 1)

/-- There are at least `k` primes up to `searchLimit k`. -/
theorem primes_sufficient (k : ℕ) :
    k ≤ (Nat.primesLE (searchLimit k)).card := by
  let L := Nat.clog 2 (k + 1)
  let D := 4 * (L + 1)
  let N := searchLimit k
  have hD : 0 < D := by unfold D; positivity
  have hN : N ≠ 0 := by unfold N searchLimit; positivity
  have hpow : N + 1 ≤ 2 ^ D := by
    have hL : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    have hk : k + 1 ≤ 2 ^ L := Nat.le_pow_clog (by decide) _
    change D * (k + 1) < 2 ^ D
    calc
      _ ≤ 4 * 2 ^ L * 2 ^ L := Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) hk
      _ = 2 ^ (2 + L + L) := by rw [pow_add, pow_add]; rfl
      _ < 2 ^ D := Nat.pow_lt_pow_right (by decide) (by unfold D; omega)
  have hprod : N.lcmUpto ≤ (2 ^ D) ^ N.primesLE.card := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    exact prod_le_pow_card _ _ _ fun r _ => (Nat.pow_log_le_self r hN).trans
      ((Nat.le_succ N).trans hpow)
  have h : 2 ^ N ≤ 2 ^ (D * (N.primesLE.card + 1)) := by
    apply (Chebyshev.two_pow_le_mul_lcmUpto N).trans
    rw [pow_mul, pow_succ']
    exact Nat.mul_le_mul hpow hprod
  have h' : D * (k + 1) ≤ D * (N.primesLE.card + 1) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  exact Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_left h' hD)

variable {p : ℕ}

/-- Product of the `d² + d` lifted bases used in the exclusion test. -/
def baseProduct (g h : (ZMod p)ˣ) (d B : ℕ) : ℕ :=
  (∏ a ∈ range d, ∏ j ∈ range d, liftedBase g B (a + j)) *
    ∏ j ∈ range d, liftedBase h⁻¹ B j

/-- At most this many primes are needed before exclusions. -/
def budget (p d : ℕ) : ℕ :=
  modulusCount p d + Nat.clog 2 p * (d ^ 2 + d) + 2

/-- Filter by divisibility. No factorization of the base product is necessary. -/
def eligible (g h : (ZMod p)ˣ) (d : ℕ) : Finset ℕ :=
  (Nat.primesLE (searchLimit (budget p d))).filter fun r =>
    r ≠ 2 ∧ r ≠ p ∧ ¬r ∣ baseProduct g h d (radix p d)

/-- The first `H + 2` eligible primes, in increasing order. -/
def table (g h : (ZMod p)ˣ) (d : ℕ) : List ℕ :=
  ((eligible g h d).sort (· ≤ ·)).take (modulusCount p d)

variable (g h : (ZMod p)ˣ) (d B : ℕ)

theorem valid_of_not_dvd {r : ℕ} (hr : ¬r ∣ baseProduct g h d B) :
    Valid g h d B r := by
  constructor
  · intro a ha j hj hdvd
    have hj' : liftedBase g B (a + j) ∣ ∏ k ∈ range d, liftedBase g B (a + k) :=
      dvd_prod_of_mem _ (mem_range.mpr hj)
    have ha' : (∏ k ∈ range d, liftedBase g B (a + k)) ∣
        ∏ i ∈ range d, ∏ k ∈ range d, liftedBase g B (i + k) :=
      dvd_prod_of_mem _ (mem_range.mpr ha)
    exact hr (dvd_mul_of_dvd_left ((hdvd.trans hj').trans ha') _)
  · intro j hj hdvd
    have hj' : liftedBase h⁻¹ B j ∣ ∏ k ∈ range d, liftedBase h⁻¹ B k :=
      dvd_prod_of_mem _ (mem_range.mpr hj)
    exact hr (dvd_mul_of_dvd_right (hdvd.trans hj') _)

section Supply

variable [Fact p.Prime]

theorem baseProduct_pos : 0 < baseProduct g h d B :=
  mul_pos (prod_pos fun _ _ => prod_pos fun _ _ => (liftedBase_bounds g _ _).1)
    (prod_pos fun _ _ => (liftedBase_bounds h⁻¹ _ _).1)

theorem baseProduct_le :
    baseProduct g h d B ≤ 2 ^ (Nat.clog 2 p * (d ^ 2 + d)) := by
  have hprod {f : ℕ → ℕ} {M : ℕ} (hf : ∀ i, f i ≤ M) :
      ∏ i ∈ range d, f i ≤ M ^ d := by
    simpa only [card_range] using prod_le_pow_card (range d) f M (fun i _ => hf i)
  have hp : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by decide) _
  calc
    baseProduct g h d B ≤ (p ^ d) ^ d * p ^ d :=
      Nat.mul_le_mul (hprod fun _ => hprod fun _ => (liftedBase_bounds g _ _).2.le)
        (hprod fun _ => (liftedBase_bounds h⁻¹ _ _).2.le)
    _ = p ^ (d ^ 2 + d) := by rw [← pow_mul, ← pow_add, sq]
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left hp _

/-- Number of distinct excluded prime divisors, with multiplicity ignored. -/
theorem excluded_le :
    (baseProduct g h d B).primeFactors.card ≤ Nat.clog 2 p * (d ^ 2 + d) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ ∏ r ∈ (baseProduct g h d B).primeFactors, r :=
      pow_card_le_prod _ _ _ fun _ hr => (Nat.prime_of_mem_primeFactors hr).two_le
    _ ≤ baseProduct g h d B := Nat.le_of_dvd (baseProduct_pos g h d B) (Nat.prod_primeFactors_dvd _)
    _ ≤ _ := baseProduct_le g h d B

theorem eligible_card : modulusCount p d ≤ (eligible g h d).card := by
  let prod := baseProduct g h d (radix p d)
  let bad := insert 2 (insert p prod.primeFactors)
  let allPrimes := Nat.primesLE (searchLimit (budget p d))
  have hbad : bad.card ≤ Nat.clog 2 p * (d ^ 2 + d) + 2 := by
    have h₁ := card_insert_le 2 (insert p prod.primeFactors)
    have h₂ := card_insert_le p prod.primeFactors
    have h₃ : prod.primeFactors.card ≤ Nat.clog 2 p * (d ^ 2 + d) :=
      excluded_le g h d (radix p d)
    unfold bad
    omega
  have hsub : allPrimes \ bad ⊆ eligible g h d := by
    intro r hmem
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hmem
    simp only [bad, mem_insert, not_or] at hn
    exact mem_filter.mpr ⟨hm, hn.1, hn.2.1, fun hdiv =>
      hn.2.2 ((Nat.prime_of_mem_primesLE hm).mem_primeFactors hdiv
        (baseProduct_pos g h d (radix p d)).ne')⟩
  have htotal : budget p d ≤ allPrimes.card := primes_sufficient _
  have hnum : allPrimes.card ≤ (allPrimes \ bad).card + bad.card :=
    card_le_card_sdiff_add_card
  unfold budget at htotal
  exact (show modulusCount p d ≤ (allPrimes \ bad).card by omega).trans (card_le_card hsub)

/-- The concrete table has the prescribed size, no repetitions, and all the
validity conditions. Each prime is below the explicit search limit. -/
theorem table_spec :
    (table g h d).SortedLT ∧ (table g h d).length = modulusCount p d ∧
    ∀ r ∈ table g h d, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ Valid g h d (radix p d) r ∧
      r ≤ searchLimit (budget p d) := by
  refine ⟨(sortedLT_sort (eligible g h d)).pairwise.take.sortedLT, ?_, ?_⟩
  · rw [table, List.length_take, length_sort, min_eq_left (eligible_card g h d)]
  · intro r hr
    have hm : r ∈ eligible g h d := (mem_sort (· ≤ ·)).mp (List.take_subset _ _ hr)
    obtain ⟨hmem, htwo, hne, hprod⟩ := mem_filter.mp hm
    have hprime := Nat.prime_of_mem_primesLE hmem
    exact ⟨hprime, hprime.odd_of_ne_two htwo, hne, valid_of_not_dvd g h d _ hprod,
      Nat.le_of_mem_primesLE hmem⟩

end Supply

/-- The number of candidates needed is at most twice the height plus four. -/
theorem budget_le (p d : ℕ) :
    budget p d + 1 ≤ 2 * height (Nat.clog 2 p) d (radix p d) + 5 := by
  have hB : 0 < radix p d := by unfold radix; positivity
  have h := Nat.mul_le_mul_left (Nat.clog 2 p) (Nat.add_le_add
    (Nat.le_mul_of_pos_right (d ^ 2) (Nat.pow_pos (n := 2) hB))
    (Nat.le_mul_of_pos_right d hB))
  unfold budget modulusCount height
  omega

private theorem height_le {n d B : ℕ} (hd : d ≤ n) (hB : B ≤ 2 ^ n) :
    height n d B ≤ 5 * (2 ^ n) ^ 5 := by
  let N := 2 ^ n
  have hN : 0 < N := by unfold N; positivity
  have hn : n ≤ N := Nat.lt_two_pow_self.le
  have hd' : d ≤ N := hd.trans hn
  calc
    height n d B ≤ 1 + 2 * N + N * (N ^ 2 * N ^ 2 + N * N) := by
      unfold height
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _) (Nat.mul_le_mul hn
        (Nat.add_le_add (Nat.mul_le_mul (Nat.pow_le_pow_left hd' _) (Nat.pow_le_pow_left hB _))
          (Nat.mul_le_mul hd' hB)))
    _ = 1 + 2 * N + (N ^ 5 + N ^ 3) := by ring
    _ ≤ 5 * N ^ 5 := by
      have h₀ : 1 ≤ N ^ 5 := Nat.pow_pos hN
      have h₁ : N ≤ N ^ 5 := by simpa using Nat.pow_le_pow_right hN (by decide : 1 ≤ 5)
      have h₃ : N ^ 3 ≤ N ^ 5 := Nat.pow_le_pow_right hN (by decide)
      omega

/-- In the allowed digit range, the search limit is linear in the height
times the input bit length, with a uniform explicit constant. -/
theorem searchLimit_le (p d : ℕ) (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p) :
    searchLimit (budget p d) ≤
      140 * (Nat.clog 2 p + 1) * height (Nat.clog 2 p) d (radix p d) := by
  let n := Nat.clog 2 p
  let H := height n d (radix p d)
  have hB : radix p d ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide) ((ceilDiv_le_iff_le_mul hd).mpr (Nat.le_mul_of_pos_left n hd))
  have hH : H ≤ 5 * (2 ^ n) ^ 5 := height_le hdn hB
  have hpos : 0 < H := by unfold H height; positivity
  have hk : budget p d + 1 ≤ 2 * H + 5 := budget_le p d
  have hl : Nat.clog 2 (budget p d + 1) ≤ 5 * n + 4 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, mul_comm 5 n, pow_mul, show (2 : ℕ) ^ 4 = 16 by decide]
    omega
  calc
    searchLimit (budget p d) ≤ 4 * (5 * n + 5) * (7 * H) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = 140 * (n + 1) * H := by ring

end DLog.PrimeTable
