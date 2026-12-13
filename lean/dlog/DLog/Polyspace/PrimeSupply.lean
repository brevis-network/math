import DLog.Polyspace.FieldInput
import DLog.Polyspace.ContinuousCost

/-!
# Auxiliary primes within the prescribed search cap

The unshifted input has field size at most `2^n`, at most `n` digits,
radix at most `2^n` and coefficient mass at most `2^(2*n)`. We give an
explicit uniform threshold `n ≥ 32`. The bounds apply for growing degree.

The finite quota in `BlockSupply` is computed before the shift. We prove
that its search limit fits the cap charged by the continuous cost model.
The cap admits a shift with the entire floor-log credit reserve of the
paper. The stronger theorem `FieldInput.canonical_supply` shows that
the first successful shift in the finite algorithm already has this
reserve in its own pool. The bounds in `FieldInput.prepared_caps` concern
the specific prime list and block moduli used by the solver.
-/

namespace PrefixBlocks.Input

open Finset
open scoped Classical

noncomputable section

variable {p m n : ℕ} (I : Input p m)

/-- The common cutoff for the shift and prime scans. -/
def paperCap (n : ℕ) : ℕ := (I.exponent + 1) * (n + 1)^10

private theorem degree_bound (hp : p.Prime) (hq : p^m ≤ 2^n) : m ≤ n :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hp.two_le m).trans hq)

private theorem cap_monomial {x : ℕ} (hx : x ≤ 2^(4*n)) (a k : ℕ) :
    2^a * x * (n+1)^k ≤ 2^(a + 4*n + n*k) := by
  have hn : n + 1 ≤ 2^n := Nat.lt_two_pow_self
  rw [pow_add, pow_add, pow_mul 2 n]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) (Nat.pow_le_pow_left hn _)

/-- The exponent parameter is large as an integer but short in binary. -/
theorem exponent_bits (hd : I.d ≤ n) (hb : I.B ≤ 2^n) :
    I.exponent + 1 ≤ 2^(4*n) := by
  have hB : I.B ≤ I.B^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ I.radix
  have hd' : I.d + 1 ≤ 2^n := (Nat.succ_le_succ hd).trans Nat.lt_two_pow_self
  calc
    I.exponent + 1 ≤ (I.d + 1)^2 * I.B^2 := by
      unfold exponent
      nlinarith only [Nat.one_le_pow 2 I.B I.radix, Nat.mul_le_mul_left I.d hB,
        Nat.zero_le (I.d * I.B^2)]
    _ ≤ (2^n)^2 * (2^n)^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hd' _)
      (Nat.pow_le_pow_left hb _)
    _ = 2^(4*n) := by rw [← pow_mul, ← pow_add]; congr 1; omega

theorem paperCap_bits (hd : I.d ≤ n) (hb : I.B ≤ 2^n) :
    Nat.clog 2 (I.paperCap n) ≤ 14*n := by
  have h := cap_monomial (I.exponent_bits hd hb) 0 10
  rw [pow_zero, one_mul, show 0 + 4*n + n*10 = 14*n by omega] at h
  exact Nat.clog_le_of_le_pow h

private theorem sites_le (hd : I.d ≤ n) : I.sites ≤ (n+1)^2 := by
  exact (Nat.add_le_add (Nat.pow_le_pow_left hd 2) hd).trans (by nlinarith)

private theorem exclusions_le (hm : m ≤ n) (hq : p^m ≤ 2^n) (hd : I.d ≤ n) :
    I.exclusions ≤ 4 * (n+1)^3 := by
  have hs := I.sites_le hd
  have h₁ := Nat.mul_le_mul hs (Nat.clog_le_of_le_pow hq)
  have h₂ := Nat.mul_le_mul hs ((Nat.sub_le m 1).trans hm)
  calc
    I.exclusions ≤ (n+1)^2*n + 2*((n+1)^2*n) + 3 := by unfold exclusions; omega
    _ ≤ 4*(n+1)^3 := by nlinarith

private theorem fixedBits_le (hm : m ≤ n) (hq : p^m ≤ 2^n) :
    I.fixedBits ≤ 8 * (I.exponent+1) * (n+1)^2 := by
  have hm' : m ≤ 2^n := hm.trans Nat.lt_two_pow_self.le
  have h₁ := Nat.clog_le_of_le_pow hq
  have h₂ := Nat.clog_le_of_le_pow hm'
  have h₃ := Nat.mul_le_mul hm' hq
  rw [← pow_add] at h₃
  have h₄ := Nat.mul_le_mul_left I.exponent (Nat.clog_le_of_le_pow h₃)
  calc
    I.fixedBits ≤ (4 + 4*n + I.exponent*(n+n))*(2*n) := by
      unfold fixedBits
      apply Nat.mul_le_mul <;> omega
    _ ≤ (4 * (I.exponent+1) * (n+1))*(2*(n+1)) := by
      apply Nat.mul_le_mul
      · nlinarith
      · omega
    _ = _ := by ring

private theorem bitSlope_le (hm : m ≤ n) :
    I.bitSlope ≤ 4 * (I.exponent+1) * (n+1)^2 := by
  have h₁ := Nat.mul_le_mul_right I.exponent ((Nat.sub_le m 1).trans hm)
  calc
    I.bitSlope ≤ (n*I.exponent + 2*n)*(2*n) := by
      unfold bitSlope
      apply Nat.mul_le_mul <;> omega
    _ ≤ (2 * (I.exponent+1) * (n+1))*(2*(n+1)) := by
      apply Nat.mul_le_mul
      · nlinarith
      · omega
    _ = _ := by ring

/-- Bound the shift-independent budget before multiplying by its log. -/
theorem budgetBase_le (hn : 3 ≤ n) (hm : m ≤ n) (hq : p^m ≤ 2^n)
    (hd : I.d ≤ n) (hg : I.growth ≤ 2^(2*n)) :
    I.budgetBase ≤ 32 * (I.exponent+1) * (n+1)^3 := by
  have ho : I.overhead + 4 ≤ 4*(n+1) := by
    have h₁ := Nat.clog_le_of_le_pow hq
    have h₂ := Nat.clog_le_of_le_pow hg
    unfold overhead
    omega
  calc
    I.budgetBase ≤ 4*(n+1)^3 + 4*n + 8*(I.exponent+1)*(n+1)^2 +
        (4*(I.exponent+1)*(n+1)^2)*(4*(n+1)) :=
      Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (I.exclusions_le hm hq hd) (Nat.mul_le_mul_left _ hm))
        (I.fixedBits_le hm hq)) (Nat.mul_le_mul (I.bitSlope_le hm) ho)
    _ ≤ _ := by
      have h₁ : (n+1)^3 ≤ (I.exponent+1)*(n+1)^3 :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have h₂ : n ≤ (n+1)^3 :=
        (Nat.le_succ n).trans (Nat.le_self_pow (by decide : 3 ≠ 0) (n+1))
      have h₃ := Nat.mul_le_mul_left (I.exponent+1)
        (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 2 ≤ 3))
      nlinarith only [h₁,h₂,h₃]

theorem quota_le (hn : 3 ≤ n) (hm : m ≤ n) (hq : p^m ≤ 2^n)
    (hd : I.d ≤ n) (hb : I.B ≤ 2^n) (hg : I.growth ≤ 2^(2*n)) :
    I.quota ≤ 2048 * (I.exponent+1) * (n+1)^4 := by
  have he := I.exponent_bits hd hb
  have h := I.budgetBase_le hn hm hq hd hg
  have hlog := Nat.clog_le_of_le_pow (h.trans (cap_monomial he 5 3))
  have h₁ : 8*(1 + Nat.clog 2 I.budgetBase) ≤ 64*(n+1) := by omega
  exact (Nat.mul_le_mul h h₁).trans_eq (by ring)

/-- The elementary finite prime bound still fits the common cap after
removing all exclusions and requiring a further factor of 4m. -/
theorem searchLimit_le_paperCap (hn : 32 ≤ n) (hm : m ≤ n) (hq : p^m ≤ 2^n)
    (hd : I.d ≤ n) (hb : I.B ≤ 2^n) {k : ℕ}
    (hk : k ≤ 2048 * (I.exponent+1) * (n+1)^4) :
    I.searchLimit k ≤ I.paperCap n := by
  let t := I.sites * Nat.clog 2 (p^m) + 4*m*k + 2*(I.sites*(m-1)) + 2
  have ht : t + 1 ≤ 2^14 * (I.exponent+1) * (n+1)^5 := by
    have h₁ : (n+1)^3 ≤ (I.exponent+1)*(n+1)^5 :=
      (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 3 ≤ 5)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    calc
      t + 1 = I.exclusions + 4*m*k := by unfold t exclusions; ring
      _ ≤ 4*(n+1)^3 + 4*(n+1)*(2048*(I.exponent+1)*(n+1)^4) :=
        Nat.add_le_add (I.exclusions_le hm hq hd)
          (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (hm.trans (Nat.le_succ _))) hk)
      _ ≤ _ := by nlinarith only [h₁, Nat.zero_le ((I.exponent+1)*(n+1)^5)]
  have hc := Nat.clog_le_of_le_pow (ht.trans (cap_monomial (I.exponent_bits hd hb) 14 5))
  have hlog : Nat.clog 2 (t+1) + 1 ≤ 10 * (n+1) := by omega
  have hpow : 655360 ≤ (n+1)^4 :=
    (by decide : 655360 ≤ 33^4).trans (Nat.pow_le_pow_left (by omega) _)
  calc
    I.searchLimit k = 4 * (Nat.clog 2 (t+1) + 1) * (t+1) := rfl
    _ ≤ 4 * (10 * (n+1)) * (2^14 * (I.exponent+1) * (n+1)^5) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hlog) ht
    _ = (I.exponent + 1) * (n+1)^6 * 655360 := by ring
    _ ≤ (I.exponent + 1) * (n+1)^6 * (n+1)^4 := Nat.mul_le_mul_left _ hpow
    _ = I.paperCap n := by unfold paperCap; ring

/-- The quota and the search length use only the original input. -/
theorem searchLimit_quota_le [Fact p.Prime] (hn : 32 ≤ n) (hq : p^m ≤ 2^n)
    (hd : I.d ≤ n) (hb : I.B ≤ 2^n) (hg : I.growth ≤ 2^(2*n)) :
    I.searchLimit I.quota ≤ (I.exponent + 1) * (n+1)^10 := by
  have hm := degree_bound (Fact.out : p.Prime) hq
  exact I.searchLimit_le_paperCap hn hm hq hd hb (I.quota_le (by omega) hm hq hd hb hg)

/-- The digit exponent written as a rectangular degree budget equals the
expanded expression used by the time and space analysis. -/
theorem continuous_paperCap (hd : I.d = DLog.ContinuousCost.digits n)
    (hb : I.B = DLog.ContinuousCost.radix n) :
    I.paperCap n = DLog.ContinuousCost.limit n := by
  unfold paperCap exponent DLog.ContinuousCost.limit DLog.ContinuousCost.exponent
  rw [hd, hb]
  ring

/-- The shift and prime cap matches the parameter schedule of the
polynomial-space algorithm. -/
theorem continuous_limit_le [Fact p.Prime] (hn : 32 ≤ n) (hq : p^m ≤ 2^n)
    (hd : I.d = DLog.ContinuousCost.digits n)
    (hb : I.B = DLog.ContinuousCost.radix n) (hg : I.growth ≤ 2^(2*n)) :
    I.searchLimit I.quota ≤ DLog.ContinuousCost.limit n := by
  have hd' : 0 < DLog.ContinuousCost.digits n ∧ DLog.ContinuousCost.digits n ≤ n :=
    DLog.Cost.dimension_bounds (by omega) 3
  have hb' : I.B ≤ 2^n := by
    rw [hb, DLog.ContinuousCost.radix]
    exact Nat.pow_le_pow_right (by decide)
      ((ceilDiv_le_iff_le_mul hd'.1).mpr (Nat.le_mul_of_pos_left _ hd'.1))
  rw [← I.continuous_paperCap hd hb]
  exact I.searchLimit_quota_le hn hq (hd.trans_le hd'.2) hb' hg

/-- The growth factor at every shift in the larger interval is at most 2^(16n). -/
theorem shifted_growth_bits (hn : 1 ≤ n) (hq : p^m ≤ 2^n) (hd : I.d ≤ n)
    (hb : I.B ≤ 2^n) (hg : I.growth ≤ 2^(2*n)) {b : ℕ} (h : b < I.paperCap n) :
    Nat.clog 2 (I.shift b).growth ≤ 16*n := by
  have hr : b ≤ 2^(14*n) := h.le.trans
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (I.paperCap_bits hd hb)))
  have ht : b * p^m ≤ 2^(15*n) := by
    rw [show 15*n = 14*n+n by omega, pow_add]
    exact Nat.mul_le_mul hr hq
  apply Nat.clog_le_of_le_pow
  calc
    (I.shift b).growth ≤ I.growth + b * p^m := I.growth_shift b
    _ ≤ 2^(15*n) + 2^(15*n) :=
      Nat.add_le_add (hg.trans (Nat.pow_le_pow_right (by decide) (by omega))) ht
    _ = 2^(15*n+1) := by rw [pow_succ, mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- A uniform bound for both thresholds and a reserve of one additional
prime for each bit in the cap. -/
theorem shifted_quota_le (hn : 1 ≤ n) (hm : m ≤ n) (hq : p^m ≤ 2^n) (hd : I.d ≤ n)
    (hb : I.B ≤ 2^n) (hg : I.growth ≤ 2^(2*n)) {b : ℕ} (h : b < I.paperCap n) :
    (I.shift b).totalBits + (I.shift b).localBits + Nat.clog 2 (I.paperCap n) ≤
      128 * (I.exponent+1) * (n+1)^3 := by
  have h₁ : (n+1)^2 ≤ (n+1)^3 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have h₂ : n ≤ (n+1)^2 := by nlinarith
  have h₃ : (n+1)^3 ≤ (I.exponent+1)*(n+1)^3 :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h₄ := Nat.mul_le_mul_left (I.exponent+1) h₁
  have h₅ := (I.shifted_growth_bits hn hq hd hb hg h).trans
    (show 16*n ≤ 16*(n+1) by omega)
  rw [I.credit_eq]
  calc
    _ ≤ 8 * (I.exponent+1) * (n+1)^2 +
        4 * (I.exponent+1) * (n+1)^2 * (16*(n+1)) + 14*n :=
      Nat.add_le_add (Nat.add_le_add (I.fixedBits_le hm hq)
        (Nat.mul_le_mul (I.bitSlope_le hm) h₅)) (I.paperCap_bits hd hb)
    _ ≤ _ := by nlinarith only [h₁,h₂,h₃,h₄,Nat.zero_le ((I.exponent+1)*(n+1)^3)]

/-- Each retained prime has a canonical least admissible root. -/
theorem pool_spec {r R : ℕ} (hr : r ∈ I.pool R) :
    r.Prime ∧ Odd r ∧ r ≠ p ∧ r ≤ R ∧
    IsLeast (↑(I.roots r) : Set ℕ) (DLog.Auxiliary.firstIndex (I.roots r)) ∧
    I.usableRoot I.F (Stock.point I r) := by
  obtain ⟨hm,ho,hn,he⟩ := mem_filter.mp hr
  have hmin := DLog.Auxiliary.firstIndex_mem he
  refine ⟨Nat.prime_of_mem_primesLE hm, ho, hn, Nat.le_of_mem_primesLE hm,
    ⟨hmin, ?_⟩, (mem_filter.mp hmin).2⟩
  intro a ha
  rw [DLog.Auxiliary.firstIndex, dif_pos he]
  exact min'_le _ _ ha

/-- One bit per prime is always a valid lower bound on floor-log credit. -/
theorem pool_credit (R : ℕ) :
    (I.pool R).card ≤ ∑ r ∈ I.pool R, Nat.log 2 r := by
  calc
    (I.pool R).card = ∑ _r ∈ I.pool R, (1 : ℕ) := by simp
    _ ≤ _ := sum_le_sum fun _ hr => Nat.log_pos (by decide) (I.pool_spec hr).1.two_le

/-- A single shift supplies both thresholds, including the additional
bit-length reserve, for all the actual digit polynomials at once. -/
theorem paper_supply [Fact p.Prime] (hn : 32 ≤ n) (hq : p^m ≤ 2^n)
    (hd : I.d ≤ n) (hb : I.B ≤ 2^n) (hg : I.growth ≤ 2^(2*n)) :
    ∃ b < I.paperCap n,
      let S := (I.shift b).pool (I.paperCap n)
      let need := (I.shift b).totalBits + (I.shift b).localBits + Nat.clog 2 (I.paperCap n)
      need ≤ S.card ∧ need ≤ ∑ r ∈ S, Nat.log 2 r ∧
        ∀ r ∈ S, r.Prime ∧ Odd r ∧ r ≠ p ∧ r ≤ I.paperCap n ∧
          (I.shift b).usableRoot (I.shift b).F (Stock.point (I.shift b) r) := by
  have hm := degree_bound (Fact.out : p.Prime) hq
  let k := 128 * (I.exponent+1) * (n+1)^3
  have hk : k ≤ 2048 * (I.exponent+1) * (n+1)^4 :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
  have hcap := I.searchLimit_le_paperCap hn hm hq hd hb hk
  obtain ⟨b,hs,S,hS,hs'⟩ := I.supply k
  have hshift := hs.trans_le hcap
  have hsub : S ⊆ (I.shift b).pool (I.paperCap n) := by
    intro r hr
    obtain ⟨hp,ho,hn',hl,huse⟩ := hs' r hr
    let _ : NeZero r := NeZero.of_pos hp.pos
    obtain ⟨t,ht⟩ := (I.usable_shift b r).mpr huse
    refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hl.trans hcap,hp⟩, ho, hn',
      ⟨t.val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt t),?_⟩⟩⟩
    rwa [ZMod.natCast_zmod_val]
  have hneed := (I.shifted_quota_le (by omega) hm hq hd hb hg hshift).trans
    (hS.trans (card_le_card hsub))
  refine ⟨b, hshift, hneed, hneed.trans ((I.shift b).pool_credit _), ?_⟩
  intro r hr
  obtain ⟨h₁,h₂,h₃,h₄,_,h₅⟩ := (I.shift b).pool_spec hr
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

/-- In the one-bit-per-prime grouping, the exact number of primes per
block is polynomial in the input bit length at every candidate shift. -/
theorem shifted_localBits_le (hn : 1 ≤ n) (hm : m ≤ n) (hq : p^m ≤ 2^n)
    (hd : I.d ≤ n) (hb : I.B ≤ 2^n) (hg : I.growth ≤ 2^(2*n)) {b : ℕ}
    (h : b < I.paperCap n) :
    (I.shift b).localBits ≤ 68 * (n+1)^3 := by
  have hlog := I.shifted_growth_bits hn hq hd hb hg h
  have h₂ := Nat.clog_le_of_le_pow (hm.trans Nat.lt_two_pow_self.le)
  have hz : 2*m-2 ≤ 2*n := by omega
  calc
    (I.shift b).localBits ≤ (n+n + 2*n*(16*n))*(2*n) := by
      unfold localBits
      exact Nat.mul_le_mul
        (Nat.add_le_add (Nat.add_le_add hm h₂) (Nat.mul_le_mul hz hlog)) (by omega)
    _ ≤ 68*(n+1)^3 := by nlinarith only [Nat.zero_le (n^2), Nat.zero_le n, Nat.zero_le (n^3)]

/-- A block modulus fits in at most a polynomial number of bits, even for
the coarse rule that takes a fixed number of primes per block. -/
theorem block_bits_le (hn : 1 ≤ n) (hm : m ≤ n) (hq : p^m ≤ 2^n)
    (hd : I.d ≤ n) (hb : I.B ≤ 2^n) (hg : I.growth ≤ 2^(2*n)) {b : ℕ}
    (h : b < I.paperCap n) {W : ℕ} (hw : W ≤ I.paperCap n ^ (I.shift b).localBits) :
    Nat.clog 2 W ≤ 1000 * (n+1)^4 := by
  have hr := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (I.paperCap_bits hd hb))
  have hh := I.shifted_localBits_le hn hm hq hd hb hg h
  apply Nat.clog_le_of_le_pow
  refine hw.trans ((Nat.pow_le_pow_left hr _).trans ?_)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 14*(n+1) * (68*(n+1)^3) := Nat.mul_le_mul (by omega) hh
    _ = 952*(n+1)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- All four bounds for the canonical choice of shift and blocks.
This assertion concerns the same prime list used by `Input.algorithm`. -/
theorem prepared_caps [Fact p.Prime] (hn : 32 ≤ n) (hq : p^m ≤ 2^n)
    (hd : I.d ≤ n) (hb : I.B ≤ 2^n) (hg : I.growth ≤ 2^(2*n)) :
    I.selected < I.paperCap n ∧ I.prepared.primes.length ≤ I.paperCap n ∧
    (∀ r ∈ I.prepared.primes, r.Prime ∧ Odd r ∧ r ≠ p ∧ r ≤ I.paperCap n) ∧
    (∀ i, Nat.clog 2 (I.prepared.block i).modulus ≤ 1000 * (n+1)^4) := by
  have hm := degree_bound (Fact.out : p.Prime) hq
  have hl : I.limit ≤ I.paperCap n := I.searchLimit_quota_le hn hq hd hb hg
  obtain ⟨hs,hpr,hw⟩ := I.prepared_bounds
  refine ⟨hs.trans_le hl, ?_, ?_, ?_⟩
  · have sub : I.prepared.primes.toFinset ⊆ Icc 1 (I.paperCap n) := by
      intro r hr
      obtain ⟨hp,_,_,hr'⟩ := hpr r (List.mem_toFinset.mp hr)
      exact mem_Icc.mpr ⟨hp.pos, hr'.trans hl⟩
    simpa only [List.toFinset_card_of_nodup I.prepared.nodup, Nat.card_Icc,
      Nat.add_sub_cancel] using card_le_card sub
  · intro r hr
    obtain ⟨hp,ho,he,hr'⟩ := hpr r hr
    exact ⟨hp,ho,he,hr'.trans hl⟩
  · intro i
    exact I.block_bits_le (by omega) hm hq hd hb hg (hs.trans_le hl)
      ((hw i).trans (Nat.pow_le_pow_left hl _))

/-- The finite quota has slack for the bit length of the paper cap.
Here n is the actual binary logarithm ceiling of the field size. -/
theorem quota_reserve (hn : n = Nat.clog 2 (p^m)) (hd : I.d ≤ n) (hb : I.B ≤ 2^n)
    {b : ℕ} (h : b < I.limit) :
    (I.shift b).totalBits + (I.shift b).localBits + Nat.clog 2 (I.paperCap n) ≤ I.quota := by
  have h₁ : I.fixedBits + I.bitSlope*I.overhead ≤ I.budgetBase := by
    unfold budgetBase
    rw [mul_add]
    omega
  have h₂ : I.bitSlope*4 ≤ I.budgetBase := by
    unfold budgetBase
    rw [mul_add]
    omega
  have hz : 4*n ≤ I.budgetBase := by
    have hf : 4*n ≤ I.fixedBits := by
      calc
        4*n = 2*n*2 := by ring
        _ ≤ I.fixedBits := by
          unfold fixedBits
          have hm := I.hm
          apply Nat.mul_le_mul <;> omega
    omega
  have hcap : Nat.clog 2 (I.paperCap n) ≤ 4*I.budgetBase := by
    have := I.paperCap_bits hd hb
    omega
  rw [I.credit_eq]
  calc
    _ ≤ I.fixedBits + I.bitSlope * (I.overhead + 4*Nat.clog 2 I.quota) + 4*I.budgetBase :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (I.growth_log h)) _) hcap
    _ = (I.fixedBits + I.bitSlope*I.overhead) +
        I.bitSlope*4*Nat.clog 2 I.quota + 4*I.budgetBase := by ring
    _ ≤ I.budgetBase + I.budgetBase * Nat.clog 2 I.quota + 4*I.budgetBase :=
      Nat.add_le_add_right (Nat.add_le_add h₁ (Nat.mul_le_mul_right _ h₂)) _
    _ = I.budgetBase * (5 + Nat.clog 2 I.quota) := by ring
    _ ≤ I.quota := Nat.mul_le_mul_left _ (by have := I.quota_log; omega)

end

end PrefixBlocks.Input

namespace PrefixBlocks.FieldInput

open Finset

noncomputable section

variable {p m : ℕ} [Fact p.Prime] (R : FieldInput p m)

/-- The search limit for the raw input is below the cap of the cost model. -/
theorem search_limit (hn : 32 ≤ bits p m) :
    R.input.limit ≤ DLog.ContinuousCost.limit (bits p m) :=
  R.input.continuous_limit_le hn (Nat.le_pow_clog (by decide) _) rfl rfl R.growth

/-- The canonical plan requires no hypotheses on auxiliary data. -/
theorem prepared_caps (hn : 32 ≤ bits p m) :
    R.input.selected < DLog.ContinuousCost.limit (bits p m) ∧
    R.input.prepared.primes.length ≤ DLog.ContinuousCost.limit (bits p m) ∧
    (∀ r ∈ R.input.prepared.primes,
      r.Prime ∧ Odd r ∧ r ≠ p ∧ r ≤ DLog.ContinuousCost.limit (bits p m)) ∧
    (∀ i, Nat.clog 2 (R.input.prepared.block i).modulus ≤ 1000 * (bits p m+1)^4) := by
  have h := R.input.prepared_caps hn (Nat.le_pow_clog (by decide) _)
    R.digit_bounds.2 R.radix_le R.growth
  rw [R.input.continuous_paperCap (n := bits p m) rfl rfl] at h
  exact h

/-- Discharge the per-prime size condition of `ContinuousCost.plan_main`. -/
theorem prime_limit (hn : 32 ≤ bits p m) (r : ℕ) (hr : r ∈ R.input.prepared.primes) :
    r ≤ DLog.ContinuousCost.limit (bits p m) :=
  ((R.prepared_caps hn).2.2.1 r hr).2.2.2

/-- The actual first successful shift supplies the full reserve, even
when restricted to the smaller prime pool used in the algorithm. The
prime list of the prepared plan is a subset of this pool. -/
theorem canonical_supply (hn : 32 ≤ bits p m) :
    let cap := DLog.ContinuousCost.limit (bits p m)
    let J := R.input.shift R.input.selected
    let S := J.pool R.input.limit
    let need := J.totalBits + J.localBits + Nat.clog 2 cap
    R.input.selected < cap ∧ need ≤ S.card ∧ need ≤ ∑ r ∈ S, Nat.log 2 r ∧
      R.input.prepared.primes.toFinset ⊆ S ∧
      ∀ r ∈ S, r.Prime ∧ Odd r ∧ r ≠ p ∧ r ≤ cap ∧
        IsLeast (↑(J.roots r) : Set ℕ) (DLog.Auxiliary.firstIndex (J.roots r)) ∧
        J.usableRoot J.F (Stock.point J r) := by
  obtain ⟨h₁,h₂⟩ := R.input.selected_spec
  have hneed := (R.input.quota_reserve (n := bits p m) rfl R.digit_bounds.2
    R.radix_le h₁).trans h₂
  rw [R.input.continuous_paperCap (n := bits p m) rfl rfl] at hneed
  have hh := R.search_limit hn
  refine ⟨h₁.trans_le hh, hneed, hneed.trans ((R.input.shift _).pool_credit _), ?_, ?_⟩
  · intro r hr
    have hm : r ∈ R.input.stock.retained := by
      simpa only [Input.prepared, Stock.plan, sort_toFinset] using hr
    exact R.input.stock.retained_subset hm
  · intro r hr
    obtain ⟨hpr,ho,hne,hl,hmin,hroot⟩ := (R.input.shift _).pool_spec hr
    exact ⟨hpr,ho,hne,hl.trans hh,hmin,hroot⟩

/-- The larger paper search also supplies the stated floor-log credit.
Here the shift is quantified separately from the quota used by the plan. -/
theorem paper_supply (hn : 32 ≤ bits p m) :
    ∃ b < DLog.ContinuousCost.limit (bits p m),
      let J := R.input.shift b
      let cap := DLog.ContinuousCost.limit (bits p m)
      let S := J.pool cap
      let need := J.totalBits + J.localBits + Nat.clog 2 cap
      need ≤ S.card ∧ need ≤ ∑ r ∈ S, Nat.log 2 r ∧
        ∀ r ∈ S, r.Prime ∧ Odd r ∧ r ≠ p ∧ r ≤ cap ∧
          J.usableRoot J.F (Stock.point J r) := by
  have h := R.input.paper_supply hn (Nat.le_pow_clog (by decide) _)
    R.digit_bounds.2 R.radix_le R.growth
  rw [R.input.continuous_paperCap (n := bits p m) rfl rfl] at h
  exact h

end
end PrefixBlocks.FieldInput
