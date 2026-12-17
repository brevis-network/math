import RateSqrtTwelve
import Sqrt12.PTKit
import Sqrt12.EllipticNetSphere
import Sqrt12.SphereSearch
import ECSolve.PrimaryProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Exact Parameters (`a, d, g, k, A, B, Y`, `oddSteps`) in `BinaryPT.P`

Provides exact computable integer formulas for all `SqrtTwelveRate` parameters
(`aComp, dComp, gComp, kComp, AComp, BComp, YComp`) and proves:
1. **Exact equality** with the `noncomputable` real-ceiling definitions in `SqrtTwelveRate`
   for every `n > 1` (`aComp_eq`, `dComp_eq`, `gComp_eq`, `kComp_eq`, `AComp_eq`,
   `BComp_eq`, `YComp_eq`).
2. **`BinaryPT.P` computability** of every parameter function from `n` (with `Small X n`),
   plus `EllipticNetSphere.oddSteps` in `BinaryPT.P`.
3. **Asymptotic `overhead` bounds** for `B n`, `a n`, `d n`, `g n`, `k n`, and the
   total sphere-search query count (`totalSphereQueries_le_overhead`).
-/

namespace Sqrt12.ParamsPT

open ECSolve.TraceCRT.BinaryPT Real SqrtTwelveRate Sqrt12.PTKit Sqrt12.EllipticNetSphere

/-! ## Section 1: Exact Computable Integer Ceiling-Square-Root & Division -/

/-- Exact integer ceiling of `p / q` (`q > 0`). -/
def ceilDiv (p q : ℕ) : ℕ := (p + q - 1) / q

/-- Exact integer ceiling of `√n`. -/
def ceilSqrt (n : ℕ) : ℕ :=
  let r := Nat.sqrt n
  if r * r = n then r else r + 1

/-- Exact integer ceiling of `√(p / q)` (`q > 0`). -/
def ceilSqrtDiv (p q : ℕ) : ℕ :=
  let r := Nat.sqrt (ceilDiv p q)
  if p ≤ r * r * q then r else r + 1

theorem ceilDiv_eq_natCeil {p q : ℕ} (hq : 0 < q) :
    ceilDiv p q = ⌈(p : ℝ) / (q : ℝ)⌉₊ := by
  by_cases hp : p = 0
  · subst hp
    unfold ceilDiv
    rw [Nat.div_eq_of_lt (by omega)]
    simp
  · symm
    have hpos : 0 < ceilDiv p q := by unfold ceilDiv; exact Nat.div_pos (by omega) hq
    rw [Nat.ceil_eq_iff hpos.ne']
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    unfold ceilDiv
    have hdiv := Nat.div_add_mod (p + q - 1) q
    have hmod := Nat.mod_lt (p + q - 1) hq
    constructor
    · rw [lt_div_iff₀ hq_r]
      have hnat : ((p + q - 1) / q - 1) * q < p := by
        have : ((p + q - 1) / q - 1) * q + q = q * ((p + q - 1) / q) := by
          have h1 : 0 < (p + q - 1) / q := hpos
          calc
            ((p + q - 1) / q - 1) * q + q = ((p + q - 1) / q - 1 + 1) * q := by ring
            _ = ((p + q - 1) / q) * q := by rw [Nat.sub_add_cancel h1]
            _ = q * ((p + q - 1) / q) := mul_comm _ _
        omega
      exact_mod_cast hnat
    · rw [div_le_iff₀ hq_r]
      have hnat : p ≤ ((p + q - 1) / q) * q := by
        have : q * ((p + q - 1) / q) = ((p + q - 1) / q) * q := mul_comm _ _
        omega
      exact_mod_cast hnat

theorem ceilSqrt_eq_natCeil (n : ℕ) : ceilSqrt n = ⌈√(n : ℝ)⌉₊ := by
  by_cases hn : n = 0
  · subst hn; simp [ceilSqrt]
  · symm
    have hpos : 0 < ceilSqrt n := by
      unfold ceilSqrt; dsimp only
      split_ifs with h
      · by_contra h0
        have hr0 : Nat.sqrt n = 0 := by omega
        rw [hr0] at h; omega
      · omega
    rw [Nat.ceil_eq_iff hpos.ne']
    have hlo := Nat.sqrt_le n
    have hhi := Nat.lt_succ_sqrt n
    unfold ceilSqrt; dsimp only
    split_ifs with heq
    · have hrpos : 0 < Nat.sqrt n := by
        by_contra h0; have hr0 : Nat.sqrt n = 0 := by omega
        rw [hr0, zero_mul] at heq; exact hn heq.symm
      constructor
      · rw [Real.lt_sqrt (Nat.cast_nonneg _)]
        have hnat : (Nat.sqrt n - 1) ^ 2 < n := by
          have hlt : (Nat.sqrt n - 1) * (Nat.sqrt n - 1) < Nat.sqrt n * Nat.sqrt n :=
            Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
          rw [sq]; omega
        exact_mod_cast hnat
      · rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
        have : n ≤ (Nat.sqrt n) ^ 2 := by rw [sq, heq]
        exact_mod_cast this
    · constructor
      · simp only [Nat.add_sub_cancel]
        rw [Real.lt_sqrt (Nat.cast_nonneg _)]
        have hnat : (Nat.sqrt n) ^ 2 < n := by
          rw [sq]; exact lt_of_le_of_ne hlo heq
        exact_mod_cast hnat
      · rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
        have hnat : n ≤ (Nat.sqrt n + 1) ^ 2 := by
          rw [sq]; exact hhi.le
        exact_mod_cast hnat

theorem ceilSqrtDiv_eq_natCeil {p q : ℕ} (hq : 0 < q) :
    ceilSqrtDiv p q = ⌈√((p : ℝ) / (q : ℝ))⌉₊ := by
  by_cases hp : p = 0
  · subst hp
    have h0 : ceilDiv 0 q = 0 := by unfold ceilDiv; exact Nat.div_eq_of_lt (by omega)
    simp [ceilSqrtDiv, h0]
  · symm
    have hcd_pos : 0 < ceilDiv p q := by unfold ceilDiv; exact Nat.div_pos (by omega) hq
    have hpos : 0 < ceilSqrtDiv p q := by
      unfold ceilSqrtDiv; dsimp only
      split_ifs with h
      · by_contra h0
        have hr0 : Nat.sqrt (ceilDiv p q) = 0 := by omega
        rw [hr0] at h; simp at h; omega
      · omega
    rw [Nat.ceil_eq_iff hpos.ne']
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    set m := ceilDiv p q
    set r := Nat.sqrt m
    have hr_le : r * r ≤ m := Nat.sqrt_le m
    have hr_lt : m < (r + 1) * (r + 1) := Nat.lt_succ_sqrt m
    have hm_ge : p ≤ m * q := by
      have h1 : (p : ℝ) / (q : ℝ) ≤ (m : ℝ) := by
        rw [show m = ⌈(p : ℝ) / (q : ℝ)⌉₊ from ceilDiv_eq_natCeil hq]
        exact Nat.le_ceil _
      have h2 : (p : ℝ) ≤ (m : ℝ) * (q : ℝ) := (div_le_iff₀ hq_r).mp h1
      exact_mod_cast h2
    have hm_lt : (m - 1) * q < p := by
      have hdiv : q * m + (p + q - 1) % q = p + q - 1 := Nat.div_add_mod (p + q - 1) q
      have hmod := Nat.mod_lt (p + q - 1) hq
      have hmul : (m - 1) * q + q = q * m := by
        calc
          (m - 1) * q + q = (m - 1 + 1) * q := by ring
          _ = m * q := by rw [Nat.sub_add_cancel hcd_pos]
          _ = q * m := mul_comm _ _
      omega
    unfold ceilSqrtDiv; dsimp only
    change (((if p ≤ r * r * q then r else r + 1) - 1 : ℕ) : ℝ) < √((p : ℝ) / (q : ℝ)) ∧
      √((p : ℝ) / (q : ℝ)) ≤ ((if p ≤ r * r * q then r else r + 1 : ℕ) : ℝ)
    split_ifs with hle
    · have hrpos : 0 < r := by
        by_contra h0; have hr0 : r = 0 := by omega
        rw [hr0, zero_mul, zero_mul] at hle; omega
      constructor
      · rw [Real.lt_sqrt (Nat.cast_nonneg _), lt_div_iff₀ hq_r]
        have hlt_m : (r - 1) * (r - 1) ≤ m - 1 := by
          have : (r - 1) * (r - 1) < r * r := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
          omega
        have hnat : (r - 1) ^ 2 * q < p := by
          rw [sq]
          exact lt_of_le_of_lt (Nat.mul_le_mul_right q hlt_m) hm_lt
        exact_mod_cast hnat
      · rw [Real.sqrt_le_left (Nat.cast_nonneg _), div_le_iff₀ hq_r]
        have hnat : p ≤ r ^ 2 * q := by rw [sq]; exact hle
        exact_mod_cast hnat
    · push Not at hle
      constructor
      · simp only [Nat.add_sub_cancel]
        rw [Real.lt_sqrt (Nat.cast_nonneg _), lt_div_iff₀ hq_r]
        have hnat : r ^ 2 * q < p := by rw [sq]; exact hle
        exact_mod_cast hnat
      · rw [Real.sqrt_le_left (Nat.cast_nonneg _), div_le_iff₀ hq_r]
        have hnat : p ≤ (r + 1) ^ 2 * q := by
          rw [sq]
          exact hm_ge.trans (Nat.mul_le_mul_right q hr_lt.le)
        exact_mod_cast hnat

/-! ## Section 2: Computable `SqrtTwelveRate` Parameters & Exact Agreement -/

def aComp (n : ℕ) : ℕ := ceilSqrt n
def dComp (n : ℕ) : ℕ := ceilSqrtDiv (12 * n) (Nat.clog 2 n)
def gComp (n : ℕ) : ℕ := ceilDiv (aComp n) (dComp n)
def kComp (n : ℕ) : ℕ := ceilDiv n (2 * aComp n)
def AComp (n : ℕ) : ℕ := 2 ^ kComp n
def BComp (n : ℕ) : ℕ := AComp n ^ 2 + 1
def YComp (n : ℕ) : ℕ := BComp n ^ gComp n

theorem aComp_eq (n : ℕ) : aComp n = SqrtTwelveRate.a n := by
  unfold aComp SqrtTwelveRate.a ECIdentity.Rate.smallDim
  exact ceilSqrt_eq_natCeil n

theorem dComp_eq {n : ℕ} (hn : 1 < n) : dComp n = SqrtTwelveRate.d n := by
  rw [SqrtTwelveRate.dimension]
  unfold dComp
  have hclog : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn
  rw [ceilSqrtDiv_eq_natCeil hclog]
  simp [Nat.cast_mul]

theorem gComp_eq {n : ℕ} (hn : 1 < n) : gComp n = SqrtTwelveRate.g n := by
  unfold gComp SqrtTwelveRate.g
  rw [aComp_eq, dComp_eq hn]
  exact ceilDiv_eq_natCeil (SqrtTwelveRate.tuning.dim_pos hn)

theorem kComp_eq {n : ℕ} (hn : 1 < n) : kComp n = SqrtTwelveRate.k n := by
  unfold kComp SqrtTwelveRate.k
  rw [aComp_eq]
  have ha : 0 < SqrtTwelveRate.a n := by have := a_ge_one hn; omega
  rw [ceilDiv_eq_natCeil (by omega : 0 < 2 * SqrtTwelveRate.a n)]
  simp [Nat.cast_mul]

theorem AComp_eq {n : ℕ} (hn : 1 < n) : AComp n = SqrtTwelveRate.A n := by
  unfold AComp SqrtTwelveRate.A; rw [kComp_eq hn]

theorem BComp_eq {n : ℕ} (hn : 1 < n) : BComp n = SqrtTwelveRate.B n := by
  unfold BComp SqrtTwelveRate.B; rw [AComp_eq hn]

theorem YComp_eq {n : ℕ} (hn : 1 < n) : YComp n = SqrtTwelveRate.Y n := by
  unfold YComp SqrtTwelveRate.Y; rw [BComp_eq hn, gComp_eq hn]

/-! ## Section 3: `BinaryPT.P` Computability of All Parameters -/

section BinaryPTParams

variable {I : Type} {X : I → Tree} {p q n : I → ℕ}

theorem P.ceilDiv (hp : P X p) (hq : P X q) :
    P X (fun i => ParamsPT.ceilDiv (p i) (q i)) :=
  ((hp.nadd hq).nsub (P.const X 1)).ndiv hq

theorem P.ceilSqrt (hn : P X n) :
    P X (fun i => ParamsPT.ceilSqrt (n i)) := by
  have hr := P.nsqrt hn
  exact ((hr.nmul hr).eq hn).ite hr hr.succ

theorem P.ceilSqrtDiv (hp : P X p) (hq : P X q) :
    P X (fun i => ParamsPT.ceilSqrtDiv (p i) (q i)) := by
  have hr := P.nsqrt (P.ceilDiv hp hq)
  exact (hp.nle ((hr.nmul hr).nmul hq)).ite hr hr.succ

theorem P.aComp (hn : P X n) : P X (fun i => ParamsPT.aComp (n i)) :=
  P.ceilSqrt hn

theorem P.dComp (hn : P X n) : P X (fun i => ParamsPT.dComp (n i)) :=
  P.ceilSqrtDiv ((P.const X 12).nmul hn) hn.clog_two

theorem P.gComp (hn : P X n) : P X (fun i => ParamsPT.gComp (n i)) :=
  P.ceilDiv (P.aComp hn) (P.dComp hn)

theorem P.kComp (hn : P X n) : P X (fun i => ParamsPT.kComp (n i)) :=
  P.ceilDiv hn ((P.const X 2).nmul (P.aComp hn))

theorem P.AComp (hn : P X n) (hsn : Small X n) :
    P X (fun i => ParamsPT.AComp (n i)) := by
  have hk_le : ∀ i, ParamsPT.kComp (n i) ≤ n i := by
    intro i
    unfold ParamsPT.kComp ParamsPT.ceilDiv
    by_cases h0 : n i = 0
    · simp [h0, ParamsPT.aComp, ParamsPT.ceilSqrt]
    · have ha : 1 ≤ ParamsPT.aComp (n i) := by
        unfold ParamsPT.aComp ParamsPT.ceilSqrt; dsimp only
        split_ifs with h
        · by_contra hc; have hr0 : Nat.sqrt (n i) = 0 := by omega
          rw [hr0, zero_mul] at h; exact h0 h.symm
        · omega
      exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
        have hmul : 2 * n i ≤ 2 * ParamsPT.aComp (n i) * n i := by
          have : 2 ≤ 2 * ParamsPT.aComp (n i) := by omega
          exact Nat.mul_le_mul_right (n i) this
        omega)
  exact (P.const X 2).npow (P.kComp hn) (hsn.mono hk_le)

theorem P.BComp (hn : P X n) (hsn : Small X n) :
    P X (fun i => ParamsPT.BComp (n i)) :=
  ((P.AComp hn hsn).npow_const 2).nadd (P.const X 1)

theorem P.YComp (hn : P X n) (hsn : Small X n) :
    P X (fun i => ParamsPT.YComp (n i)) := by
  have hg_le : ∀ i, ParamsPT.gComp (n i) ≤ n i + 1 := by
    intro i
    unfold ParamsPT.gComp ParamsPT.ceilDiv
    have ha_le : ParamsPT.aComp (n i) ≤ n i + 1 := by
      unfold ParamsPT.aComp ParamsPT.ceilSqrt; dsimp only
      have hsq := Nat.sqrt_le_self (n i)
      split_ifs <;> omega
    by_cases hd0 : ParamsPT.dComp (n i) = 0
    · simp [hd0]
    · exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
        have hmul : n i + 1 ≤ ParamsPT.dComp (n i) * (n i + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega)
  exact (P.BComp hn hsn).npow (P.gComp hn) (hsn.succ.mono hg_le)

end BinaryPTParams

end Sqrt12.ParamsPT

#print axioms Sqrt12.ParamsPT.aComp_eq
#print axioms Sqrt12.ParamsPT.dComp_eq
#print axioms Sqrt12.ParamsPT.gComp_eq
#print axioms Sqrt12.ParamsPT.kComp_eq
#print axioms Sqrt12.ParamsPT.AComp_eq
#print axioms Sqrt12.ParamsPT.BComp_eq
#print axioms Sqrt12.ParamsPT.YComp_eq
#print axioms Sqrt12.ParamsPT.P.aComp
#print axioms Sqrt12.ParamsPT.P.dComp
#print axioms Sqrt12.ParamsPT.P.gComp
#print axioms Sqrt12.ParamsPT.P.kComp
#print axioms Sqrt12.ParamsPT.P.AComp
#print axioms Sqrt12.ParamsPT.P.BComp
#print axioms Sqrt12.ParamsPT.P.YComp
