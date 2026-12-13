import DLog.PairProducts
import DLog.PrimeTable

/-!
# Auxiliary primes for the paired ball lift

The finite table excludes primes dividing any one of the actual shifted
bases. The bound is uniform over the shift, the two group elements and the
ball dimension. It supplies the bit-size hypothesis of the product count.
-/

namespace DLog.PairPrimes

open Finset
open DLog.PairLimit (height digits)
open DLog.PairProducts (bitSize count count_le)

variable {p r k : ℕ}

/-- Paired filter dimension, signed-ball dimension, and their two bases. -/
abbrev dim (p : ℕ) := digits (Nat.clog 2 p)
abbrev axes (p : ℕ) := BallSearch.axes (Nat.clog 2 p)
abbrev baseX (p : ℕ) := BallSearch.ballBase (Nat.clog 2 p)
abbrev baseY (p : ℕ) := FiniteField.radix p (dim p)

/-- The bound for exclusions uses the largest ball dimension. -/
def candidates (p : ℕ) : ℕ :=
  height p + 2 + Nat.clog 2 p * (axes p * dim p + dim p) + 2

def limit (p : ℕ) : ℕ := PrimeTable.searchLimit (candidates p)

variable (g h : (ZMod p)ˣ) (C : ℤ)

/-- The product contains each of the `k*d+d` bases in the signed lift. -/
def baseProduct (k : ℕ) : ℕ :=
  (∏ i ∈ range k, ∏ j ∈ range (dim p), BallLift.baseU g (baseX p) (baseY p) i j) *
    ∏ j ∈ range (dim p),
      BallLift.baseV g h (baseX p) (baseY p) (axes p * baseX p) k C j

def Valid (k r : ℕ) : Prop :=
  (∀ i < k, ∀ j < dim p, ¬ r ∣ BallLift.baseU g (baseX p) (baseY p) i j) ∧
  ∀ j < dim p, ¬ r ∣ BallLift.baseV g h (baseX p) (baseY p) (axes p * baseX p) k C j

def eligible (k : ℕ) : Finset ℕ :=
  (Nat.primesLE (limit p)).filter fun r =>
    r ≠ 2 ∧ r ≠ p ∧ ¬ r ∣ baseProduct g h C k

/-- First H+2 eligible primes in ascending order. -/
def table (k : ℕ) : List ℕ :=
  ((eligible g h C k).sort (· ≤ ·)).take (height p + 2)

theorem valid_of_not_dvd (hr : ¬ r ∣ baseProduct g h C k) : Valid g h C k r := by
  constructor
  · intro i hi j hj hdiv
    have hj' : BallLift.baseU g (baseX p) (baseY p) i j ∣
        ∏ l ∈ range (dim p), BallLift.baseU g (baseX p) (baseY p) i l :=
      dvd_prod_of_mem _ (mem_range.mpr hj)
    have hi' : (∏ l ∈ range (dim p), BallLift.baseU g (baseX p) (baseY p) i l) ∣
        ∏ a ∈ range k, ∏ l ∈ range (dim p), BallLift.baseU g (baseX p) (baseY p) a l :=
      dvd_prod_of_mem _ (mem_range.mpr hi)
    exact hr (dvd_mul_of_dvd_left ((hdiv.trans hj').trans hi') _)
  · intro j hj hdiv
    have hj' : BallLift.baseV g h (baseX p) (baseY p) (axes p * baseX p) k C j ∣
        ∏ l ∈ range (dim p),
          BallLift.baseV g h (baseX p) (baseY p) (axes p * baseX p) k C l :=
      dvd_prod_of_mem _ (mem_range.mpr hj)
    exact hr (dvd_mul_of_dvd_right (hdiv.trans hj') _)

theorem table_length_le (k : ℕ) : (table g h C k).length ≤ height p + 2 := by
  rw [table, List.length_take]
  exact min_le_left _ _

theorem table_mem_limit (hr : r ∈ table g h C k) : r ≤ limit p := by
  have hm : r ∈ eligible g h C k := (mem_sort (· ≤ ·)).mp (List.take_subset _ _ hr)
  exact Nat.le_of_mem_primesLE (mem_filter.mp hm).1

section Supply

variable [Fact p.Prime]

theorem baseProduct_pos (k : ℕ) : 0 < baseProduct g h C k :=
  mul_pos (prod_pos fun _ _ => prod_pos fun _ _ => (BallLift.baseU_bounds g _ _ _ _).1)
    (prod_pos fun _ _ => (BallLift.baseV_bounds g h _ _ _ _ _ _).1)

theorem baseProduct_le (k : ℕ) :
    baseProduct g h C k ≤ 2 ^ (Nat.clog 2 p * (k * dim p + dim p)) := by
  have hprod {f : ℕ → ℕ} {d M : ℕ} (hf : ∀ i, f i ≤ M) :
      ∏ i ∈ range d, f i ≤ M ^ d := by
    simpa only [card_range] using prod_le_pow_card (range d) f M (fun i _ => hf i)
  have hp := Nat.le_pow_clog (by decide : 1 < 2) p
  calc
    baseProduct g h C k ≤ (p ^ dim p) ^ k * p ^ dim p :=
      Nat.mul_le_mul (hprod fun _ => hprod fun _ => (BallLift.baseU_bounds g _ _ _ _).2.le)
        (hprod fun _ => (BallLift.baseV_bounds g h _ _ _ _ _ _).2.le)
    _ = p ^ (k * dim p + dim p) := by rw [← pow_mul, ← pow_add, mul_comm (dim p)]
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left hp _

theorem excluded_le (hk : k ≤ axes p) :
    (baseProduct g h C k).primeFactors.card ≤ Nat.clog 2 p * (axes p * dim p + dim p) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ ∏ r ∈ (baseProduct g h C k).primeFactors, r :=
      pow_card_le_prod _ _ _ fun _ hr => (Nat.prime_of_mem_primeFactors hr).two_le
    _ ≤ baseProduct g h C k :=
      Nat.le_of_dvd (baseProduct_pos g h C k) (Nat.prod_primeFactors_dvd _)
    _ ≤ _ := (baseProduct_le g h C k).trans
      (Nat.pow_le_pow_right (by decide) (by gcongr))

theorem eligible_card (hk : k ≤ axes p) :
    height p + 2 ≤ (eligible g h C k).card := by
  let prod := baseProduct g h C k
  let bad := insert 2 (insert p prod.primeFactors)
  let allPrimes := Nat.primesLE (limit p)
  have hbad : bad.card ≤ Nat.clog 2 p * (axes p * dim p + dim p) + 2 := by
    have h₁ := card_insert_le 2 (insert p prod.primeFactors)
    have h₂ := card_insert_le p prod.primeFactors
    have h₃ : prod.primeFactors.card ≤ Nat.clog 2 p * (axes p * dim p + dim p) :=
      excluded_le g h C hk
    unfold bad
    omega
  have hsub : allPrimes \ bad ⊆ eligible g h C k := by
    intro r hr
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hr
    simp only [bad, mem_insert, not_or] at hn
    exact mem_filter.mpr ⟨hm, hn.1, hn.2.1, fun hdiv =>
      hn.2.2 ((Nat.prime_of_mem_primesLE hm).mem_primeFactors hdiv
        (baseProduct_pos g h C k).ne')⟩
  have htotal : candidates p ≤ allPrimes.card := PrimeTable.primes_sufficient _
  have hnum : allPrimes.card ≤ (allPrimes \ bad).card + bad.card := card_le_card_sdiff_add_card
  unfold candidates at htotal
  exact (show height p + 2 ≤ (allPrimes \ bad).card by omega).trans (card_le_card hsub)

theorem table_spec (hk : k ≤ axes p) :
    (table g h C k).SortedLT ∧ (table g h C k).length = height p + 2 ∧
    ∀ r ∈ table g h C k, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ Valid g h C k r ∧ r ≤ limit p := by
  refine ⟨(sortedLT_sort (eligible g h C k)).pairwise.take.sortedLT, ?_, ?_⟩
  · rw [table, List.length_take, length_sort, min_eq_left (eligible_card g h C hk)]
  · intro r hr
    have hm : r ∈ eligible g h C k := (mem_sort (· ≤ ·)).mp (List.take_subset _ _ hr)
    obtain ⟨hmem, htwo, hne, hprod⟩ := mem_filter.mp hm
    have hprime := Nat.prime_of_mem_primesLE hmem
    exact ⟨hprime, hprime.odd_of_ne_two htwo, hne, valid_of_not_dvd g h C hprod,
      Nat.le_of_mem_primesLE hmem⟩

end Supply

/-! ## A uniform bound on the scanned integers -/

theorem height_pos (p : ℕ) : 0 < height p := by
  rw [PairLimit.height_eq]
  omega

theorem candidates_le (p : ℕ) : candidates p + 1 ≤ 2 * height p + 5 := by
  have hw : 0 < axes p * baseX p :=
    Nat.mul_pos (BallSearch.axes_pos _) (by unfold baseX BallSearch.ballBase; positivity)
  have hy : 0 < baseY p := by unfold baseY FiniteField.radix; positivity
  have h : axes p * dim p ≤ 2 * axes p * dim p * (axes p * baseX p) * baseY p :=
    ((Nat.mul_le_mul_right _ (by omega : axes p ≤ 2 * axes p)).trans
      (Nat.le_mul_of_pos_right _ hw)).trans (Nat.le_mul_of_pos_right _ hy)
  have h' : Nat.clog 2 p * (axes p * dim p + dim p) ≤ height p := by
    rw [PairLimit.height_eq]
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add h (Nat.le_mul_of_pos_right _ hy))).trans
      (Nat.le_add_left _ _)
  unfold candidates
  omega

theorem height_pow (hn : 9 ≤ Nat.clog 2 p) : height p ≤ 2 ^ (9 * Nat.clog 2 p) := by
  let n := Nat.clog 2 p
  have hn' : 9 ≤ n := hn
  have ha : BallLimit.outer n ≤ n := by
    rw [BallLimit.outer_eq_axes (by omega)]
    unfold BallSearch.axes
    have := Nat.sqrt_le_self (n - 1)
    omega
  have hd : 0 < digits n := lt_of_lt_of_le (by decide) (PairLimit.digits_bounds hn').1
  have hy : BallLimit.radix n (digits n) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide)
      ((ceilDiv_le_iff_le_mul hd).mpr (Nat.le_mul_of_pos_left _ hd))
  refine (PairLimit.height_le hn).trans ?_
  calc
    _ ≤ 2 ^ (2 * n) * (2 ^ n) ^ 6 * 2 ^ n :=
      Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ha))
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6)) hy
    _ = 2 ^ (9 * n) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

theorem limit_le (hn : 9 ≤ Nat.clog 2 p) : limit p ≤ Nat.clog 2 p ^ 4 * height p := by
  let n := Nat.clog 2 p
  have hn' : 9 ≤ n := hn
  have hp := height_pos p
  have hh : height p ≤ 2 ^ (9 * n) := height_pow hn
  have hc := candidates_le p
  have hl : Nat.clog 2 (candidates p + 1) ≤ 9 * n + 3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    omega
  have hs : 4 * (9 * n + 4) * 7 ≤ n ^ 4 := by
    have hm := Nat.mul_le_mul_right n (Nat.pow_le_pow_left hn' 3)
    rw [show n ^ 4 = n ^ 3 * n by ring]
    omega
  calc
    limit p ≤ 4 * (9 * n + 4) * (7 * height p) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = 4 * (9 * n + 4) * 7 * height p := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hs

/-- A finite linear estimate suffices. It avoids a separate lower threshold
for the asymptotic statement that the auxiliary bit length is sublinear. -/
theorem bitSize_le (hn : 9 ≤ Nat.clog 2 p) (hr : r ≤ limit p) :
    bitSize (Nat.clog 2 p) r ≤ 14 * Nat.clog 2 p := by
  let n := Nat.clog 2 p
  have h : r ≤ 2 ^ (13 * n) := by
    refine (hr.trans (limit_le hn)).trans ?_
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4)
      (height_pow hn)).trans_eq ?_
    rw [← pow_mul, ← pow_add]
    change 2 ^ (n * 4 + 9 * n) = 2 ^ (13 * n)
    congr 1
    ring
  have hc := Nat.clog_le_of_le_pow h
  unfold bitSize
  omega

/-- Keep a sharper bound for the auxiliary bit length when the input
is large. The previous uniform linear bound is sufficient for counting. -/
theorem auxiliary_bits (hn : 9 ≤ Nat.clog 2 p) (hr : r ≤ limit p) :
    let n := Nat.clog 2 p
    Nat.clog 2 r ≤ 2 * axes p + 10 * Nat.clog 2 n + (n ⌈/⌉ dim p) := by
  intro n
  have hn' : 9 ≤ n := hn
  have hh : height p ≤ 2 ^ (2 * axes p) * n ^ 6 * baseY p := by
    have hu := PairLimit.height_le hn
    dsimp only at hu
    rw [BallLimit.outer_eq_axes (by omega)] at hu
    exact hu
  apply Nat.clog_le_of_le_pow
  refine (hr.trans (limit_le hn)).trans ?_
  calc
    _ ≤ n ^ 4 * (2 ^ (2 * axes p) * n ^ 6 * baseY p) := Nat.mul_le_mul_left _ hh
    _ = 2 ^ (2 * axes p) * n ^ 10 * baseY p := by ring
    _ ≤ 2 ^ (2 * axes p) * (2 ^ Nat.clog 2 n) ^ 10 * baseY p :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.le_pow_clog (by decide) _) _))
    _ = _ := by
      rw [← pow_mul, mul_comm (Nat.clog 2 n) 10, ← pow_add, pow_add _ (_ + _) _]
      rfl

private theorem small_log {n : ℕ} (hn : 1024 ≤ n) : 32 * Nat.clog 2 n ≤ n := by
  have h (q : ℕ) (hq : 32 ≤ q) : 32 * (q + 1) ≤ 2 ^ q := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ q _ ih => rw [pow_succ]; omega
  have hq : 32 ≤ n / 32 := by omega
  have he : Nat.clog 2 n ≤ n / 32 :=
    Nat.clog_le_of_le_pow ((show n ≤ 32 * (n / 32 + 1) by omega).trans (h _ hq))
  omega

theorem bitSize_le_double (hn : 1024 ≤ Nat.clog 2 p) (hr : r ≤ limit p) :
    bitSize (Nat.clog 2 p) r ≤ 2 * Nat.clog 2 p := by
  let n := Nat.clog 2 p
  have hn' : 1024 ≤ n := hn
  have ha : 16 * axes p ≤ n := by
    apply Nat.mul_self_le_mul_self_iff.mp
    have hs : axes p ^ 2 ≤ 4 * n := BallSearch.axes_upper (by omega)
    nlinarith [Nat.mul_le_mul_right n hn']
  have hd : 2 ≤ dim p := (PairLimit.digits_bounds (by omega)).1
  have hy : n ⌈/⌉ dim p ≤ (n + 1) / 2 := by
    apply (ceilDiv_le_iff_le_mul (by omega : 0 < dim p)).mpr
    refine le_trans ?_ (Nat.mul_le_mul_right _ hd)
    omega
  have he := small_log hn'
  have hb : Nat.clog 2 r ≤ 2 * axes p + 10 * Nat.clog 2 n + (n ⌈/⌉ dim p) :=
    auxiliary_bits (by omega) hr
  change n + Nat.clog 2 r ≤ 2 * n
  omega

theorem table_bitSize [Fact p.Prime] (hn : 9 ≤ Nat.clog 2 p)
    (hk : k ≤ axes p) (hr : r ∈ table g h C k) :
    bitSize (Nat.clog 2 p) r ≤ 14 * Nat.clog 2 p :=
  bitSize_le hn ((table_spec g h C hk).2.2 r hr).2.2.2.2

theorem count_le_scan (hn : 9 ≤ Nat.clog 2 p) (hr : r ≤ limit p)
    (L : Fin (dim p) → ℕ) (hL : ∀ i, L i ≤ baseY p) :
    count (bitSize (Nat.clog 2 p) r) L ≤ PairLimit.products (Nat.clog 2 p) (2 ^ 59) 1 :=
  count_le hn ((bitSize_le hn hr).trans (by omega)) L hL

theorem count_le_table [Fact p.Prime] (hn : 9 ≤ Nat.clog 2 p)
    (hk : k ≤ axes p) (hr : r ∈ table g h C k)
    (L : Fin (dim p) → ℕ) (hL : ∀ i, L i ≤ baseY p) :
    count (bitSize (Nat.clog 2 p) r) L ≤ PairLimit.products (Nat.clog 2 p) (2 ^ 59) 1 :=
  count_le_scan hn ((table_spec g h C hk).2.2 r hr).2.2.2.2 L hL

end DLog.PairPrimes
