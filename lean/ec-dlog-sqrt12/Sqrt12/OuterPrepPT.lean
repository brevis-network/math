import Sqrt12.OuterBudgets
import Sqrt12.DenomMemoBase
import ECSolve.PrimaryFull
import ECSolve.PrimaryMaster
import ECSolve.NormalizeSetup
import ECSolve.NormalizeRoute
import ECSolve.Wire
import Mathlib.Tactic

/-!
# Outer Threshold, `X_pad` Setup, Small-Order Fast Path, Postprocessing, & Curve Prep (`OuterPrepPT`)

Provides all `BinaryPT.P` preprocessing, small-order solving, postprocessing, and curve/column/`nzGrid`
setup needed by `OuterQueryVM` and `OuterMachine`:

1. **`outerQ0` & `outerQ0_spec`**:
   Unified threshold combining `CurveSetupPT.asymptotic_threshold`,
   `CurveSetupPT.overhead_mul_Y_sq_lt_pow (C := 1300)`, and `OuterParams.outer_innerCall_budgets`.
2. **`LargeInput`, `X_pad`, & `small_X_pad`**:
   Pads `D.word` with `padTreeOv (bits D.q)` (`width ≤ overhead 5 n`), making every
   `overhead C n`-bounded quantity `Small X_pad`!
3. **`smallOrderAndLog` & `outerPost`**:
   - `smallOrderAndLog D` runs `Normalize.trial` up to `8 * a * B` in `BinaryPT.P X_pad`:
     returns `some ans` (exact odd answer) when `addOrderOf V.P ≤ 8 * a * B`, or `none`
     (certifying `8 * a * B < addOrderOf V.P`, `Beyond V.P s`, `Long V.P`, `12 * s + 6 < addOrderOf V.P`).
   - `outerPost D oddAns = Primary.complete D (Count.annihilator D) oddAns` in `BinaryPT.P`
     without padding, recovering `Primary.reference D` (`OrderAndSearchAt` and `SearchAt`).
4. **`BigInput`, `sphereNzGrid`, & `curvePrep`**:
   Computes the chart input `C`, greedy shifts `sphereShifts`, linear-leading Tate seeds
   `sphereSeedsLinear`, column entries `(w, x, y)`, pair units `W(t_i + t_j)`, and the
   `3^(s - 1) × (2*(s - 1) + 13)` Boolean `nzGrid` matching `DenomMemoBase.NzGridMatches` —
   ALL in `BinaryPT.P X_pad`!
-/

namespace Sqrt12.OuterPrepPT

open Finset Filter Real BigOperators
open ECSolve ECSolve.Primary ECSolve.TraceCRT.BinaryPT
open ECSolve.Normalize ECSolve.Normalize.Bits
open ECIdentity.Rate ECIdentity.Search
open SqrtTwelveRate
open Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.CurveSetupPT Sqrt12.BranchPrepPT
open Sqrt12.ChartSeedLinear Sqrt12.CurveNetBridge Sqrt12.CurveNetBridgePT
open Sqrt12.ExplicitDenom Sqrt12.DenomMemoVM Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.EllipticNetSphere
open scoped ECSolve.Columns.Bits

/-! ## Section 1: Unified Asymptotic Threshold `outerQ0` -/

section Threshold

/-- Concrete threshold `outerQ0 ≥ 4` (using `C := 1301` so `+ 12` has massive room!). -/
noncomputable def outerQ0 : ℕ :=
  let Q₁ := Classical.choose CurveSetupPT.asymptotic_threshold
  let N₁ := Classical.choose (CurveSetupPT.overhead_mul_Y_sq_lt_pow (C := 1301) (by norm_num))
  let N_min := Classical.choose OuterBudgets.outer_innerCall_budgets
  max Q₁ (2 ^ max N₁ N_min)

theorem outerQ0_ge_four : 4 ≤ outerQ0 := by
  unfold outerQ0
  exact le_trans (Classical.choose_spec CurveSetupPT.asymptotic_threshold).1 (le_max_left _ _)

theorem outerQ0_spec {q : ℕ} (hq : outerQ0 ≤ q) :
    let n := ECIdentity.Rate.bits q
    let s := sphereCols (a n) (d n) (g n)
    4 ≤ q ∧
    900 ≤ n ∧
    Classical.choose OuterBudgets.outer_innerCall_budgets ≤ n ∧
    2 * s + 12 ≤ q ∧
    max 17 (12 * s + 6) < 8 * a n * B n ∧
    2 * (q + 1) < (B n) ^ (a n) ∧
    2 * (q + 1) < (Y n) ^ (d n) ∧
    overhead 1300 n * (Y n : ℝ) ^ 2 + 12 < (q : ℝ) := by
  intro n s
  set Q₁ := Classical.choose CurveSetupPT.asymptotic_threshold
  have hQ₁ := Classical.choose_spec CurveSetupPT.asymptotic_threshold
  set N₁ := Classical.choose (CurveSetupPT.overhead_mul_Y_sq_lt_pow (C := 1301) (by norm_num))
  have hN₁ := Classical.choose_spec (CurveSetupPT.overhead_mul_Y_sq_lt_pow (C := 1301) (by norm_num))
  set N_min := Classical.choose OuterBudgets.outer_innerCall_budgets
  have hq4 : 4 ≤ q := le_trans outerQ0_ge_four hq
  have hq1 : Q₁ ≤ q := le_trans (le_max_left _ _) hq
  have hq2p : 2 ^ max N₁ N_min ≤ q := le_trans (le_max_right _ _) hq
  obtain ⟨hn900, _, hcut, hBa, hYd, _⟩ := hQ₁.2 q hq1
  have hclog_ge : max N₁ N_min ≤ Nat.clog 2 q := by
    by_contra hlt; push Not at hlt
    have h1 : q ≤ 2 ^ (Nat.clog 2 q) := Nat.le_pow_clog (by decide) q
    have h2 : 2 ^ (Nat.clog 2 q) < 2 ^ max N₁ N_min := Nat.pow_lt_pow_right (by decide) hlt
    omega
  have hn_ge : max N₁ N_min ≤ n := by dsimp only [n, ECIdentity.Rate.bits]; omega
  have hN₁_le : N₁ ≤ n := le_trans (le_max_left _ _) hn_ge
  have hNmin_le : N_min ≤ n := le_trans (le_max_right _ _) hn_ge
  have hoh := hN₁.2 n hN₁_le
  have hpow_q : ((2 ^ (n - 4) : ℕ) : ℝ) < (q : ℝ) := by
    exact_mod_cast two_pow_bits_sub_four_lt_q (by omega)
  have hY1 : (1 : ℝ) ≤ (Y n : ℝ) ^ 2 := by
    have hB5 := B_ge_five (by omega : 1 < n)
    have h1 : 1 ≤ Y n := by unfold Y; exact Nat.one_le_pow _ _ (by omega)
    exact one_le_pow₀ (by exact_mod_cast h1 : (1 : ℝ) ≤ (Y n : ℝ))
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have hoh_q : overhead 1300 n * (Y n : ℝ) ^ 2 + 12 < (q : ℝ) := by
    have hcast : ((2 ^ (n - 4) : ℕ) : ℝ) = (2 : ℝ) ^ (n - 4 : ℕ) := by push_cast; rfl
    have h10 : (10 : ℝ) ≤ overhead 1300 n * (Y n : ℝ) ^ 2 := by
      have h10o : (10 : ℝ) ≤ overhead 5 n := nat_const_le_overhead (by omega) (by decide)
      exact (h10o.trans (overhead_mono (show (5:ℝ) ≤ 1300 by norm_num))).trans
        (le_mul_of_one_le_right (overhead_pos _ _).le hY1)
    have h2x : 2 * (overhead 1300 n * (Y n : ℝ) ^ 2) ≤ overhead 1301 n * (Y n : ℝ) ^ 2 := by
      calc 2 * (overhead 1300 n * (Y n : ℝ) ^ 2)
          ≤ overhead 1 n * (overhead 1300 n * (Y n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h2_ov (mul_nonneg (overhead_pos _ _).le (sq_nonneg _))
        _ = (overhead 1 n * overhead 1300 n) * (Y n : ℝ) ^ 2 := by ring
        _ = overhead 1301 n * (Y n : ℝ) ^ 2 := by rw [overhead_mul]; norm_num
    linarith
  have hs_le_q : 2 * s + 12 ≤ q := by
    have h1 : (s : ℝ) ≤ 14 * √(n : ℝ) + 5 := sphereCols_le_overhead (by omega)
    have hsq : (30 : ℝ) ≤ √(n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
    have hoh_big : 2 * (14 * √(n : ℝ) + 5) ≤ overhead 1300 n := by
      unfold overhead
      have hlog : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hexp : 1 + 1300 * √(n : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ (1300 * √(n : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
        linarith [Real.add_one_le_exp (1300 * √(n : ℝ) * Real.log 2)]
      nlinarith
    have hlt_r : ((2 * s + 12 : ℕ) : ℝ) < (q : ℝ) := by
      push_cast
      have hmul : overhead 1300 n ≤ overhead 1300 n * (Y n : ℝ) ^ 2 :=
        le_mul_of_one_le_right (overhead_pos _ _).le hY1
      linarith
    exact_mod_cast hlt_r.le
  exact ⟨hq4, hn900, hNmin_le, hs_le_q, hcut, hBa, hYd, hoh_q⟩

end Threshold

/-! ## Section 2: `LargeInput`, `X_pad`, & `Small X_pad` Combinators -/

section PaddedInput

/-- Large-field inputs satisfying `outerQ0 ≤ D.q`. -/
abbrev LargeInput : Type := { D : CurveInput // outerQ0 ≤ D.q }

/-- Padded input tree `Tree.pair D.word (encode (padTreeOv (bits D.q)))`. -/
def X_pad (D : LargeInput) : Tree :=
  Tree.pair D.val.word (encode (padTreeOv (ECIdentity.Rate.bits D.val.q)))

theorem X_pad_eq_encode (D : LargeInput) :
    X_pad D = encode (D.val, padTreeOv (ECIdentity.Rate.bits D.val.q)) := rfl

theorem padLenOv_le_X_pad_width (D : LargeInput) :
    padLenOv (ECIdentity.Rate.bits D.val.q) ≤ (X_pad D).width := by
  have hw : (X_pad D).width = D.val.word.width + (encode (padTreeOv (ECIdentity.Rate.bits D.val.q))).width + 1 := rfl
  have hp := padTreeOv_width_ge (ECIdentity.Rate.bits D.val.q)
  omega

theorem X_pad_width_le_overhead (D : LargeInput) :
    ((X_pad D).width : ℝ) ≤ overhead 5 (ECIdentity.Rate.bits D.val.q) := by
  set n := ECIdentity.Rate.bits D.val.q
  have hspec := outerQ0_spec D.property
  have hn900 : 900 ≤ n := hspec.2.1
  have hn4 : 4 ≤ n := by omega
  have hq2 : 2 ≤ D.val.q := by have := hspec.1; omega
  have hw : (X_pad D).width = D.val.word.width + (encode (padTreeOv n)).width + 1 := rfl
  have hDw : D.val.word.width ≤ 42 * n + 23 := by
    have h1 := D.val.width_le
    have hsz : D.val.q.size ≤ n := by
      apply Nat.size_le.mpr
      have := two_mul_q_succ_lt_two_pow_bits hq2
      dsimp only [n]; omega
    omega
  have hpw := padTreeOv_width_le n
  have hpl := padLenOv_le_two_overhead n
  have hn4_ov : (n : ℝ) ≤ overhead 4 n := nat_le_overhead_four (by omega)
  have h1_ov : (1 : ℝ) ≤ overhead 1 n := one_le_overhead (by norm_num)
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
  have h50 : (50 : ℝ) ≤ overhead 1 n := by
    have : (50 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by norm_num
    exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have htot : ((X_pad D).width : ℝ) ≤ 42 * (n : ℝ) + 25 + 4 * (padLenOv n : ℝ) := by
    have hnat : (X_pad D).width ≤ 42 * n + 25 + 4 * padLenOv n := by omega
    exact_mod_cast hnat
  have h42n : 42 * (n : ℝ) + 25 ≤ 43 * overhead 4 n := by
    have h14 : (1 : ℝ) ≤ overhead 4 n := one_le_overhead (by norm_num)
    have h25n : (25 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 25 ≤ n by omega)
    linarith
  have h8o : 4 * (padLenOv n : ℝ) ≤ 8 * overhead 4 n := by
    have h14 := overhead_mono (n := n) (show (1:ℝ) ≤ 4 by norm_num)
    linarith
  have h51 : (51 : ℝ) ≤ overhead 1 n := by
    have : (51 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by norm_num
    exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  calc ((X_pad D).width : ℝ)
      ≤ 51 * overhead 4 n := by linarith
    _ ≤ overhead 1 n * overhead 4 n := mul_le_mul_of_nonneg_right h51 (overhead_pos _ _).le
    _ = overhead 5 n := by rw [overhead_mul]; norm_num

/-- Every function bounded by `overhead C (bits D.q)` is `Small X_pad`! -/
theorem small_X_pad {f : LargeInput → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ D : LargeInput, (f D : ℝ) ≤ overhead C (ECIdentity.Rate.bits D.val.q)) :
    Small X_pad f :=
  small_of_le_overhead hC padLenOv_le_X_pad_width hf

theorem P_X_pad_D : P X_pad (fun D : LargeInput => D.val) :=
  P.of_raw (P.input X_pad).raw.left

theorem P_X_pad_projected : P X_pad (fun D : LargeInput => Primary.projected D.val) :=
  Primary.projected_pt.pull P_X_pad_D

theorem P_X_pad_q : P X_pad (fun D : LargeInput => D.val.q) :=
  InputBits.order (InputBits.presentation P_X_pad_D)

theorem P_X_pad_bits : P X_pad (fun D : LargeInput => ECIdentity.Rate.bits D.val.q) := by
  have hq := P_X_pad_q
  -- `bits q = 3 + Nat.clog 2 q`, and for `q ≥ 4`, `Nat.clog 2 q = (q - 1).size`!
  have hsz : P X_pad (fun D : LargeInput => (D.val.q - 1).size) :=
    (hq.nsub (P.const X_pad 1)).size
  exact ((P.const X_pad 3).nadd hsz).congr fun D => by
    have hq4 : 4 ≤ D.val.q := (outerQ0_spec D.property).1
    have hcl : Nat.clog 2 D.val.q = (D.val.q - 1).size := by
      apply le_antisymm
      · apply Nat.clog_le_of_le_pow
        have := Nat.lt_size_self (D.val.q - 1); omega
      · apply Nat.size_le.mpr
        have := Nat.le_pow_clog (by decide : 1 < 2) D.val.q; omega
    unfold ECIdentity.Rate.bits
    rw [hcl]

theorem small_X_pad_bits : Small X_pad (fun D : LargeInput => ECIdentity.Rate.bits D.val.q) :=
  small_X_pad (C := 4) (by norm_num) fun D =>
    nat_le_overhead_four (by have := (outerQ0_spec D.property).2.1; omega)

theorem P_X_pad_a : P X_pad (fun D : LargeInput => aComp (ECIdentity.Rate.bits D.val.q)) :=
  ParamsPT.P.aComp P_X_pad_bits

theorem P_X_pad_d : P X_pad (fun D : LargeInput => dComp (ECIdentity.Rate.bits D.val.q)) :=
  ParamsPT.P.dComp P_X_pad_bits

theorem P_X_pad_g : P X_pad (fun D : LargeInput => gComp (ECIdentity.Rate.bits D.val.q)) :=
  ParamsPT.P.gComp P_X_pad_bits

theorem P_X_pad_A : P X_pad (fun D : LargeInput => AComp (ECIdentity.Rate.bits D.val.q)) :=
  ParamsPT.P.AComp P_X_pad_bits small_X_pad_bits

theorem P_X_pad_B : P X_pad (fun D : LargeInput => BComp (ECIdentity.Rate.bits D.val.q)) :=
  ParamsPT.P.BComp P_X_pad_bits small_X_pad_bits

theorem P_X_pad_Y : P X_pad (fun D : LargeInput => YComp (ECIdentity.Rate.bits D.val.q)) :=
  ParamsPT.P.YComp P_X_pad_bits small_X_pad_bits

theorem P_X_pad_s : P X_pad (fun D : LargeInput =>
    sphereCols (aComp (ECIdentity.Rate.bits D.val.q))
      (dComp (ECIdentity.Rate.bits D.val.q)) (gComp (ECIdentity.Rate.bits D.val.q))) :=
  (((P_X_pad_g.nmul P_X_pad_d).nadd ((P.const X_pad 2).nmul P_X_pad_a)).nadd (P.const X_pad 5)).nadd P_X_pad_d

theorem small_X_pad_s : Small X_pad (fun D : LargeInput =>
    sphereCols (aComp (ECIdentity.Rate.bits D.val.q))
      (dComp (ECIdentity.Rate.bits D.val.q)) (gComp (ECIdentity.Rate.bits D.val.q))) :=
  small_X_pad (C := 6) (by norm_num) fun D => by
    set n := ECIdentity.Rate.bits D.val.q
    have hn900 : 900 ≤ n := (outerQ0_spec D.property).2.1
    have hn1 : 1 < n := by omega
    rw [aComp_eq, dComp_eq hn1, gComp_eq hn1]
    have hs := sphereCols_le_overhead (by omega : 4 ≤ n)
    have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
    have h15' : (15 : ℝ) ≤ overhead 4 n := by
      have : (15 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
      exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    calc (sphereCols (a n) (d n) (g n) : ℝ)
        ≤ 15 * √(n : ℝ) := by linarith
      _ ≤ overhead 4 n * overhead 2 n := mul_le_mul h15' (sqrt_le_overhead_two (by omega)) (Real.sqrt_nonneg _) (overhead_pos _ _).le
      _ = overhead 6 n := by rw [overhead_mul]; norm_num

theorem small_X_pad_8aB : Small X_pad (fun D : LargeInput =>
    8 * aComp (ECIdentity.Rate.bits D.val.q) * BComp (ECIdentity.Rate.bits D.val.q)) :=
  small_X_pad (C := 10) (by norm_num) fun D => by
    set n := ECIdentity.Rate.bits D.val.q
    have hn900 : 900 ≤ n := (outerQ0_spec D.property).2.1
    have hn1 : 1 < n := by omega
    rw [aComp_eq, BComp_eq hn1]
    have ha := a_le_two_sqrt hn1
    have hB := B_le_overhead_three (by omega : 4 ≤ n)
    have h16 : (16 : ℝ) ≤ overhead 5 n := nat_const_le_overhead (by omega) (by decide)
    push_cast
    calc 8 * (a n : ℝ) * (B n : ℝ)
        ≤ 16 * √(n : ℝ) * overhead 3 n := by
          have := mul_le_mul (show 8 * (a n : ℝ) ≤ 16 * √(n : ℝ) by linarith) hB (Nat.cast_nonneg _) (by positivity)
          exact this
      _ ≤ overhead 5 n * overhead 2 n * overhead 3 n := by
          have h1 := mul_le_mul h16 (sqrt_le_overhead_two (n := n) (by omega)) (Real.sqrt_nonneg _) (overhead_pos _ _).le
          exact mul_le_mul_of_nonneg_right h1 (overhead_pos _ _).le
      _ = overhead 10 n := by rw [overhead_mul, overhead_mul]; norm_num

theorem small_X_pad_3pow : Small X_pad (fun D : LargeInput =>
    3 ^ (sphereCols (aComp (ECIdentity.Rate.bits D.val.q))
      (dComp (ECIdentity.Rate.bits D.val.q)) (gComp (ECIdentity.Rate.bits D.val.q)) - 1)) :=
  small_X_pad (C := 30) (by norm_num) fun D => by
    set n := ECIdentity.Rate.bits D.val.q
    have hn900 : 900 ≤ n := (outerQ0_spec D.property).2.1
    have hn1 : 1 < n := by omega
    rw [aComp_eq, dComp_eq hn1, gComp_eq hn1]
    have hs := sphereCols_le_overhead (by omega : 4 ≤ n)
    have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
    have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
    push_cast
    calc (3 : ℝ) ^ (sphereCols (a n) (d n) (g n) - 1)
        ≤ ((2 : ℝ) ^ (2 : ℝ)) ^ (sphereCols (a n) (d n) (g n) - 1) := pow_le_pow_left₀ (by norm_num) h3 _
      _ = (2 : ℝ) ^ (2 * ((sphereCols (a n) (d n) (g n) - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ overhead 30 n := by
            unfold overhead
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hle : ((sphereCols (a n) (d n) (g n) - 1 : ℕ) : ℝ) ≤ (sphereCols (a n) (d n) (g n) : ℝ) := by
              exact_mod_cast Nat.sub_le _ _
            linarith

end PaddedInput

/-! ## Section 3: Small-Order Fast Path (`smallOrderAndLog`) & Postprocessing (`outerPost`) -/

section SmallAndPost

/-- Small-order fast path on any `D : CurveInput`:
checks if `addOrderOf V.P ≤ 8 * aComp n * BComp n` on `(V, m) = projected D`.
Returns `some (r, log)` when small, `none` when `8 * a * B < addOrderOf V.P`. -/
def smallOrderAndLog (D : CurveInput) : Option Answer :=
  let V := (Primary.projected D).1
  let n := ECIdentity.Rate.bits D.q
  let lim := 8 * aComp n * BComp n
  match (Normalize.trial V.P 0 lim V.P).map Nat.succ with
  | some r => some (r, Normalize.trial V.P V.Q r 0)
  | none => none

set_option linter.constructorNameAsVariable false in
theorem smallOrderAndLog_P : P X_pad (fun D : LargeInput => smallOrderAndLog D.val) := by
  have hV := P_X_pad_projected.fst
  have hF := InputBits.presentation hV
  have hf := InputBits.field hF
  have hW := InputBits.curve hV
  have hP := InputBits.base hV
  have hQ := InputBits.target hV
  have hlim : P X_pad (fun D : LargeInput =>
      8 * aComp (ECIdentity.Rate.bits D.val.q) * BComp (ECIdentity.Rate.bits D.val.q)) :=
    ((P.const X_pad 8).nmul P_X_pad_a).nmul P_X_pad_B
  have hshort : P X_pad (fun D : LargeInput =>
      (Normalize.trial (Primary.projected D.val).1.P 0
        (8 * aComp (ECIdentity.Rate.bits D.val.q) * BComp (ECIdentity.Rate.bits D.val.q))
        (Primary.projected D.val).1.P).map Nat.succ) :=
    (trial_program hf hW hP (point_zero X_pad _) hP hlim small_X_pad_8aB).optionMap
      (f := fun _ => Nat.succ) (fun {_ _ _} _ {_} h => h.succ)
  refine hshort.optionCases ?_ ?_ |>.congr fun D => by
    unfold smallOrderAndLog; rfl
  · intro J Y σ hσ hnone
    exact (P.const Y (none : Option Answer)).congr fun j => by
      dsimp only; rw [hnone j]
  · intro J Y σ hσ r hr_eq hr
    have hsr : Small Y r := (small_X_pad_8aB.pull hσ).mono fun j => by
      have hspec := Normalize.trial_spec (Primary.projected (σ j).val).1.P 0
        (Primary.projected (σ j).val).1.P
        (8 * aComp (ECIdentity.Rate.bits (σ j).val.q) * BComp (ECIdentity.Rate.bits (σ j).val.q))
      have hhe := hr_eq j
      cases ht : Normalize.trial (Primary.projected (σ j).val).1.P 0
          (8 * aComp (ECIdentity.Rate.bits (σ j).val.q) * BComp (ECIdentity.Rate.bits (σ j).val.q))
          (Primary.projected (σ j).val).1.P with
      | none => rw [ht] at hhe; cases hhe
      | some k =>
        rw [ht] at hhe hspec
        simp only [Option.map_some, Option.some.injEq] at hhe
        rw [← hhe]; exact hspec.1
    have hlog := trial_program (hf.pull hσ) (hW.pull hσ) (hP.pull hσ) (hQ.pull hσ)
      (point_zero Y _) hr hsr
    exact (hr.pair hlog).some.congr fun j => by
      dsimp only; rw [hr_eq j]

set_option linter.constructorNameAsVariable false in
theorem smallOrderAndLog_some {D : CurveInput} {ans : Answer}
    (h : smallOrderAndLog D = some ans) :
    Correct (Primary.projected D).1.P (Primary.projected D).1.Q ans := by
  set V := (Primary.projected D).1
  set lim := 8 * aComp (ECIdentity.Rate.bits D.q) * BComp (ECIdentity.Rate.bits D.q)
  unfold smallOrderAndLog at h
  change (match (Normalize.trial V.P 0 lim V.P).map Nat.succ with
    | some r => some (r, Normalize.trial V.P V.Q r 0)
    | none => none) = some ans at h
  cases ht : Normalize.trial V.P 0 lim V.P with
  | none => rw [ht] at h; cases h
  | some k =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst ans
    have hs := Normalize.trial_spec V.P 0 V.P lim
    rw [ht] at hs
    have hz : (k + 1) • V.P = 0 := by rw [succ_nsmul, add_comm]; exact hs.2.1
    have hpos := addOrderOf_pos_iff.mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k + 1, Nat.succ_pos _, hz⟩)
    have he : V.P + (addOrderOf V.P - 1) • V.P = 0 := by
      rw [add_comm, ← succ_nsmul, Nat.sub_add_cancel hpos, addOrderOf_nsmul_eq_zero]
    have hlo := hs.2.2 _ he
    have hord : k + 1 = addOrderOf V.P :=
      le_antisymm (by omega) (addOrderOf_le_of_nsmul_eq_zero (Nat.succ_pos _) hz)
    refine ⟨hord, ?_⟩
    have hlog := Normalize.trial_spec V.P V.Q 0 (k + 1)
    cases htl : Normalize.trial V.P V.Q (k + 1) 0 with
    | none =>
      rw [htl] at hlog
      rintro ⟨i, hi⟩
      apply hlog (i % addOrderOf V.P) (by rw [hord]; exact Nat.mod_lt _ hpos)
      rwa [zero_add, mod_addOrderOf_nsmul]
    | some j =>
      rw [htl] at hlog
      exact valid_hit (by rw [← hord]; exact hlog.1) (by simpa only [zero_add] using hlog.2.1)

theorem smallOrderAndLog_none {D : CurveInput} (hQ : outerQ0 ≤ D.q)
    (h : smallOrderAndLog D = none) :
    let V := (Primary.projected D).1
    let n := ECIdentity.Rate.bits D.q
    let s := sphereCols (a n) (d n) (g n)
    8 * a n * B n < addOrderOf V.P ∧
    Normalize.Beyond V.P s ∧
    Long V.P ∧
    12 * s + 6 < addOrderOf V.P ∧
    9 ≤ Fintype.card V.K := by
  intro V n s
  have hspec := outerQ0_spec hQ
  have hn900 : 900 ≤ n := hspec.2.1
  have hn1 : 1 < n := by omega
  have hcut : max 17 (12 * s + 6) < 8 * a n * B n := hspec.2.2.2.2.1
  set lim := 8 * aComp n * BComp n
  have hlim_eq : lim = 8 * a n * B n := by dsimp only [lim]; rw [aComp_eq, BComp_eq hn1]
  unfold smallOrderAndLog at h
  have ht : Normalize.trial V.P 0 lim V.P = none := by
    cases htr : Normalize.trial V.P 0 lim V.P with
    | none => rfl
    | some k => simp [V, n, lim, htr] at h
  have hs := Normalize.trial_spec V.P 0 V.P lim
  rw [ht] at hs
  have hno : ∀ i, 0 < i → i ≤ lim → i • V.P ≠ 0 := by
    intro i hi hle
    cases i with
    | zero => omega
    | succ i' =>
      rw [succ_nsmul, add_comm]
      exact hs i' (by omega)
  have hready := Primary.projected_ready D
  have hpos := addOrderOf_pos_iff.mpr
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hready.positive, hready.base⟩)
  have hgt_lim : lim < addOrderOf V.P :=
    lt_of_not_ge fun hle => hno _ hpos hle (addOrderOf_nsmul_eq_zero V.P)
  have hgt_8aB : 8 * a n * B n < addOrderOf V.P := hlim_eq ▸ hgt_lim
  have hbey : Normalize.Beyond V.P s := fun i hi hle =>
    hno i hi (by unfold Normalize.cutoff at hle; omega)
  have hlong : Long V.P := hbey.long
  have h12 : 12 * s + 6 < addOrderOf V.P := lt_of_le_of_lt (le_max_right _ _) (hcut.trans hgt_8aB)
  have hcard : 9 ≤ Fintype.card V.K := hbey.field
  exact ⟨hgt_8aB, hbey, hlong, h12, hcard⟩

/-- Postprocessing combining the odd answer with the 2-primary and `p`-primary answers. -/
def outerPost (D : CurveInput) (oddAns : Answer) : Answer :=
  Primary.complete D (Count.annihilator D) oddAns

theorem outerPost_P :
    P (fun p : CurveInput × Answer => encode p) (fun p => outerPost p.1 p.2) := by
  have hD : P (fun p : CurveInput × Answer => encode p) (fun p => p.1) := (P.input _).fst
  have hz : P (fun p : CurveInput × Answer => encode p) (fun p => p.2) := (P.input _).snd
  have hann : P (fun p : CurveInput × Answer => encode p) (fun p => Count.annihilator p.1) :=
    Count.annihilator_pt.pull hD
  exact Primary.Program.complete hD hann hz

theorem outerPost_correct {D : CurveInput} {oddAns : Answer}
    (hodd : Correct (Primary.projected D).1.P (Primary.projected D).1.Q oddAns) :
    outerPost D oddAns = Primary.reference D :=
  Primary.complete_eq hodd

end SmallAndPost

/-! ## Section 4: `nzGrid` Construction & Curve Preparation in `BinaryPT.P X_pad` -/

section CurvePrep

/-- List-encoded signed off-axis vector matching `ExplicitDenom.signedVec 0 (decodeSignedListAux (offAxes m) code) k`. -/
def signedCodeVecList (m code : ℕ) (k : ℤ) : List ℤ :=
  k :: (List.range m).map fun j =>
    let d := (code / 3 ^ j) % 3
    if d = 1 then (1 : ℤ) else if d = 2 then (-1 : ℤ) else 0

/-- Negated + shifted list matching `axis 0 - signedVec 0 (decodeSignedListAux (offAxes m) code) k`. -/
def signedCodeShiftList (m code : ℕ) (k : ℤ) : List ℤ :=
  (1 - k) :: (List.range m).map fun j =>
    let d := (code / 3 ^ j) % 3
    if d = 1 then (-1 : ℤ) else if d = 2 then (1 : ℤ) else 0

private lemma decodeSignedListAux_offAxes_sum (m code : ℕ) :
    ∀ (i : Fin (m + 1)),
      ((decodeSignedListAux (offAxes m) code).map fun p =>
          (if p.2 then (1 : ℤ) else -1) • ECIdentity.Uniqueness.axis p.1).sum i =
        if i.val = 0 then 0
        else
          let d := (code / 3 ^ (i.val - 1)) % 3
          if d = 1 then 1 else if d = 2 then -1 else 0 := by
  -- Prove for general starting offset `off = (List.finRange m).map ...` via induction on `k`!
  have hgen : ∀ (k : ℕ) (c : ℕ) (f : Fin k → Fin (m + 1))
      (hf : ∀ a b : Fin k, f a = f b → a = b) (i : Fin (m + 1)),
      ((decodeSignedListAux (List.ofFn f) c).map fun p =>
          (if p.2 then (1 : ℤ) else -1) • ECIdentity.Uniqueness.axis p.1).sum i =
        if h : ∃ a : Fin k, f a = i then
          let a := Classical.choose h
          let d := (c / 3 ^ a.val) % 3
          if d = 1 then 1 else if d = 2 then -1 else 0
        else 0 := by
    intro k
    induction k with
    | zero =>
      intro c f _ i
      simp [decodeSignedListAux]
    | succ k ih =>
      intro c f hf i
      rw [List.ofFn_succ, decodeSignedListAux]
      have hfi : ∀ a b : Fin k, f a.succ = f b.succ → a = b := fun a b h =>
        Fin.succ_injective _ (hf a.succ b.succ h)
      have htail := ih (c / 3) (fun a => f a.succ) hfi i
      have hdiv : ∀ a : Fin k, (c / 3) / 3 ^ a.val = c / 3 ^ a.succ.val := fun a => by
        rw [Nat.div_div_eq_div_mul, Fin.val_succ, pow_succ']
      by_cases h0 : f 0 = i
      · have hnot : ¬ ∃ a : Fin k, f a.succ = i := by
          rintro ⟨a, ha⟩
          exact Fin.succ_ne_zero a (hf a.succ 0 (ha.trans h0.symm))
        rw [dif_neg hnot] at htail
        have hex : ∃ a : Fin (k + 1), f a = i := ⟨0, h0⟩
        rw [dif_pos hex]
        have hch : Classical.choose hex = 0 := hf _ 0 ((Classical.choose_spec hex).trans h0.symm)
        rw [hch]; simp only [Fin.val_zero, pow_zero, Nat.div_one]
        have hmod : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
        rcases hmod with hm | hm | hm
        · simp only [hm, Nat.zero_ne_one, OfNat.zero_ne_ofNat, ↓reduceIte]; exact htail
        · simp only [hm, ↓reduceIte, List.map_cons, List.sum_cons, Pi.add_apply, htail, add_zero, one_smul, h0]
          simp [ECIdentity.Uniqueness.axis]
        · simp only [hm, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, List.map_cons, List.sum_cons, Pi.add_apply, htail, add_zero,
            Bool.false_eq_true, neg_smul, one_smul, Pi.neg_apply, h0]
          simp [ECIdentity.Uniqueness.axis]
      · have hne : ∀ s : ℤ, (s • ECIdentity.Uniqueness.axis (f 0)) i = 0 := fun s => by
          simp [ECIdentity.Uniqueness.axis, Ne.symm h0]
        have hmod : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
        have hlhs :
            (List.map (fun (p : Fin (m + 1) × Bool) => (if p.2 = true then (1 : ℤ) else -1) • ECIdentity.Uniqueness.axis p.1)
              (match c % 3 with
               | 1 => (f 0, true) :: decodeSignedListAux (List.ofFn fun i : Fin k => f i.succ) (c / 3)
               | 2 => (f 0, false) :: decodeSignedListAux (List.ofFn fun i : Fin k => f i.succ) (c / 3)
               | _ => decodeSignedListAux (List.ofFn fun i : Fin k => f i.succ) (c / 3))).sum i =
            if h : ∃ a : Fin k, f a.succ = i then
              let a := Classical.choose h
              let d := (c / 3 / 3 ^ (a : ℕ)) % 3
              if d = 1 then (1 : ℤ) else if d = 2 then -1 else 0
            else 0 := by
          rcases hmod with hm | hm | hm
          · simp only [hm, htail]
          · simp only [hm, List.map_cons, List.sum_cons, Pi.add_apply, ↓reduceIte, hne, zero_add, htail]
          · simp only [hm, List.map_cons, List.sum_cons, Pi.add_apply, Bool.false_eq_true, ↓reduceIte, hne, zero_add, htail]
        refine hlhs.trans ?_
        by_cases hex' : ∃ a : Fin k, f a.succ = i
        · have hex : ∃ a : Fin (k + 1), f a = i := let ⟨a, ha⟩ := hex'; ⟨a.succ, ha⟩
          rw [dif_pos hex', dif_pos hex]
          have hch : Classical.choose hex = (Classical.choose hex').succ :=
            hf _ _ ((Classical.choose_spec hex).trans (Classical.choose_spec hex').symm)
          rw [hch]; dsimp only; rw [hdiv]
        · have hnot : ¬ ∃ a : Fin (k + 1), f a = i := by
            rintro ⟨a, ha⟩
            cases a using Fin.cases with
            | zero => exact h0 ha
            | succ a' => exact hex' ⟨a', ha⟩
          rw [dif_neg hex', dif_neg hnot]
  have hoff : offAxes m = List.ofFn (fun a : Fin m => a.succ) := by
    unfold offAxes
    rw [List.finRange_succ, List.filter_cons]
    simp [List.filter_map, Function.comp_def, List.ofFn_eq_map]
  intro i
  rw [hoff, hgen m code (fun a : Fin m => a.succ) (fun _ _ h => Fin.succ_injective _ h) i]
  by_cases hi0 : i.val = 0
  · rw [if_pos hi0, dif_neg]
    rintro ⟨a, ha⟩
    have := congrArg Fin.val ha; simp at this; omega
  · rw [if_neg hi0]
    have hex : ∃ a : Fin m, a.succ = i :=
      ⟨⟨i.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [dif_pos hex]
    have hch : (Classical.choose hex).val = i.val - 1 := by
      have := congrArg Fin.val (Classical.choose_spec hex); simp at this; omega
    dsimp only; rw [hch]

theorem signedCodeVecList_eq (m code : ℕ) (k : ℤ) :
    signedCodeVecList m code k =
      List.ofFn (signedVec (0 : Fin (m + 1)) (decodeSignedListAux (offAxes m) code) k) := by
  apply List.ext_getElem
  · simp [signedCodeVecList]
  · intro i h1 h2
    simp only [signedCodeVecList, List.length_cons, List.length_map, List.length_range] at h1
    simp only [List.getElem_ofFn]
    unfold signedVec
    simp only [Pi.add_apply]
    rw [decodeSignedListAux_offAxes_sum]
    simp only [Pi.smul_apply, zsmul_eq_mul]
    cases i with
    | zero =>
      simp [signedCodeVecList, ECIdentity.Uniqueness.axis]
    | succ j =>
      simp [signedCodeVecList, ECIdentity.Uniqueness.axis, Fin.ext_iff]

theorem signedCodeShiftList_eq (m code : ℕ) (k : ℤ) :
    signedCodeShiftList m code k =
      List.ofFn (ECIdentity.Uniqueness.axis (0 : Fin (m + 1)) -
        signedVec (0 : Fin (m + 1)) (decodeSignedListAux (offAxes m) code) k) := by
  apply List.ext_getElem
  · simp [signedCodeShiftList]
  · intro i h1 h2
    simp only [signedCodeShiftList, List.length_cons, List.length_map, List.length_range] at h1
    simp only [List.getElem_ofFn, Pi.sub_apply]
    unfold signedVec
    simp only [Pi.add_apply]
    rw [decodeSignedListAux_offAxes_sum]
    simp only [Pi.smul_apply, zsmul_eq_mul]
    cases i with
    | zero =>
      simp [signedCodeShiftList, ECIdentity.Uniqueness.axis]
    | succ j =>
      simp only [signedCodeShiftList, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
        Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ECIdentity.Uniqueness.axis,
        Pi.single_eq_of_ne (show (⟨j + 1, by omega⟩ : Fin (m + 1)) ≠ 0 by simp [Fin.ext_iff]),
        mul_zero, add_zero, zero_sub]
      split_ifs <;> ring

/-- Precomputed `3^(s-1) × (2*(s-1)+13)` Boolean `nzGrid` for `sphereNz C a d g B Y`. -/
def sphereNzGrid {K : Type*} [Field K] [DecidableEq K] (C : Chart.Input K)
    (a d g B Y : ℕ) : List (List (Bool × Bool)) :=
  let s := sphereCols a d g
  let m := s - 1
  (List.range (3 ^ m)).map fun (code : ℕ) =>
    (List.range (2 * m + 13)).map fun (kIdx : ℕ) =>
      let k : ℤ := -(2 * (m : ℤ) + 6) + (kIdx : ℤ)
      (decide (C.evalW (evalMatrixList C a d g B Y (signedCodeShiftList m code k)) ≠ 0),
       decide (C.evalW (evalMatrixList C a d g B Y (signedCodeVecList m code k)) ≠ 0))

theorem sphereNzGrid_matches {K : Type*} [Field K] [DecidableEq K] (C : Chart.Input K)
    (a d g B Y : ℕ) :
    let s := sphereCols a d g
    let m := s - 1
    let eqS : m + 1 = s := Nat.sub_add_cancel (sphereCols_pos a d g)
    NzGridMatches m (fun v => sphereNz C a d g B Y (v ∘ (finCongr eqS).symm))
      (sphereNzGrid C a d g B Y) := by
  intro s m eqS
  refine ⟨by simp [sphereNzGrid, s, m], fun code hcode => ?_⟩
  have hrow : (sphereNzGrid C a d g B Y).getD code [] =
      (List.range (2 * m + 13)).map fun (kIdx : ℕ) =>
        let k : ℤ := -(2 * (m : ℤ) + 6) + (kIdx : ℤ)
        (decide (C.evalW (evalMatrixList C a d g B Y (signedCodeShiftList m code k)) ≠ 0),
         decide (C.evalW (evalMatrixList C a d g B Y (signedCodeVecList m code k)) ≠ 0)) := by
    unfold sphereNzGrid
    rw [List.getD_eq_getElem _ _ (by simp [s, m, hcode]), List.getElem_map, List.getElem_range]
  rw [hrow]
  refine ⟨by simp, fun kIdx hkIdx => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [hkIdx]), List.getElem_map, List.getElem_range]
  set k : ℤ := -(2 * (m : ℤ) + 6) + (kIdx : ℤ)
  have hof : ∀ f : Fin (m + 1) → ℤ,
      List.ofFn f = List.ofFn (f ∘ (finCongr eqS).symm) := fun f => by
    apply List.ext_getElem
    · simp [eqS]
    · intro i h1 h2; simp only [List.getElem_ofFn]; rfl
  have h1 : evalMatrixList C a d g B Y (signedCodeShiftList m code k) =
      ECIdentity.Pullback.matrix (sphereShiftedCol C a d g B Y)
        ((ECIdentity.Uniqueness.axis (0 : Fin (m + 1)) -
          signedVec (0 : Fin (m + 1)) (decodeSignedListAux (offAxes m) code) k) ∘ (finCongr eqS).symm) := by
    rw [signedCodeShiftList_eq, hof, evalMatrixList_eq]
  have h2 : evalMatrixList C a d g B Y (signedCodeVecList m code k) =
      ECIdentity.Pullback.matrix (sphereShiftedCol C a d g B Y)
        ((signedVec (0 : Fin (m + 1)) (decodeSignedListAux (offAxes m) code) k) ∘ (finCongr eqS).symm) := by
    rw [signedCodeVecList_eq, hof, evalMatrixList_eq]
  dsimp only
  rw [h1, h2]
  rfl

theorem signedCodeVecList_P {I : Type} {X : I → Tree} {m code : I → ℕ} {k : I → ℤ}
    (hm : P X m) (hsm : Small X m) (hc : P X code) (hk : P X k) :
    P X (fun i => signedCodeVecList (m i) (code i) (k i)) := by
  have htail : P X (fun i => (List.range (m i)).map fun j =>
      let d := (code i / 3 ^ j) % 3
      if d = 1 then (1 : ℤ) else if d = 2 then (-1 : ℤ) else 0) := by
    refine (hm.range hsm).map fun {J Y τ} hτ j hj hjp => ?_
    have hj_sm : Small Y j := (hsm.pull hτ).mono fun t => (List.mem_range.mp (hj t)).le
    have hpow := (P.const Y 3).npow hjp hj_sm
    have hd := ((hc.pull hτ).ndiv hpow).nmod (P.const Y 3)
    exact (hd.eq (P.const Y 1)).ite (P.const Y (1 : ℤ))
      ((hd.eq (P.const Y 2)).ite (P.const Y (-1 : ℤ)) (P.const Y (0 : ℤ)))
  exact hk.cons htail

theorem signedCodeShiftList_P {I : Type} {X : I → Tree} {m code : I → ℕ} {k : I → ℤ}
    (hm : P X m) (hsm : Small X m) (hc : P X code) (hk : P X k) :
    P X (fun i => signedCodeShiftList (m i) (code i) (k i)) := by
  have htail : P X (fun i => (List.range (m i)).map fun j =>
      let d := (code i / 3 ^ j) % 3
      if d = 1 then (-1 : ℤ) else if d = 2 then (1 : ℤ) else 0) := by
    refine (hm.range hsm).map fun {J Y τ} hτ j hj hjp => ?_
    have hj_sm : Small Y j := (hsm.pull hτ).mono fun t => (List.mem_range.mp (hj t)).le
    have hpow := (P.const Y 3).npow hjp hj_sm
    have hd := ((hc.pull hτ).ndiv hpow).nmod (P.const Y 3)
    exact (hd.eq (P.const Y 1)).ite (P.const Y (-1 : ℤ))
      ((hd.eq (P.const Y 2)).ite (P.const Y (1 : ℤ)) (P.const Y (0 : ℤ)))
  exact ((P.const X (1 : ℤ)).isub hk).cons htail

theorem sphereNzGrid_P {I : Type} {X : I → Tree} {K : I → Type}
    [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]
    {C : ∀ i, Chart.Input (K i)} {a d g B Y : I → ℕ}
    (hK : PField X K) (hC : P X (fun i => Columns.Bits.source (C i)))
    (ha : P X a) (hd : P X d) (hg : P X g) (hB : P X B) (hY : P X Y)
    (hs_sm : Small X (fun i => sphereCols (a i) (d i) (g i)))
    (h3_sm : Small X (fun i => 3 ^ (sphereCols (a i) (d i) (g i) - 1))) :
    P X (fun i => sphereNzGrid (C i) (a i) (d i) (g i) (B i) (Y i)) := by
  have hs : P X (fun i => sphereCols (a i) (d i) (g i)) :=
    (((hg.nmul hd).nadd ((P.const X 2).nmul ha)).nadd (P.const X 5)).nadd hd
  have hm : P X (fun i => sphereCols (a i) (d i) (g i) - 1) := hs.nsub (P.const X 1)
  have hm_sm : Small X (fun i => sphereCols (a i) (d i) (g i) - 1) := hs_sm.sub _
  have h3p : P X (fun i => 3 ^ (sphereCols (a i) (d i) (g i) - 1)) := (P.const X 3).npow hm hm_sm
  refine (h3p.range h3_sm).map (f := fun i (code : ℕ) =>
      (List.range (2 * (sphereCols (a i) (d i) (g i) - 1) + 13)).map fun (kIdx : ℕ) =>
        let k : ℤ := -(2 * ((sphereCols (a i) (d i) (g i) - 1 : ℕ) : ℤ) + 6) + (kIdx : ℤ)
        (decide ((C i).evalW (evalMatrixList (C i) (a i) (d i) (g i) (B i) (Y i) (signedCodeShiftList (sphereCols (a i) (d i) (g i) - 1) code k)) ≠ 0),
         decide ((C i).evalW (evalMatrixList (C i) (a i) (d i) (g i) (B i) (Y i) (signedCodeVecList (sphereCols (a i) (d i) (g i) - 1) code k)) ≠ 0)))
    fun {J Y' τ} hτ code _ hcode => ?_
  have h2m13 : P Y' (fun j => 2 * (sphereCols (a (τ j)) (d (τ j)) (g (τ j)) - 1) + 13) :=
    ((P.const Y' 2).nmul (hm.pull hτ)).nadd (P.const Y' 13)
  have h2m13_sm : Small Y' (fun j => 2 * (sphereCols (a (τ j)) (d (τ j)) (g (τ j)) - 1) + 13) :=
    ((Small.const Y' 2).mul (hm_sm.pull hτ)).add (Small.const Y' 13)
  refine (h2m13.range h2m13_sm).map (f := fun j (kIdx : ℕ) =>
      let k : ℤ := -(2 * ((sphereCols (a (τ j)) (d (τ j)) (g (τ j)) - 1 : ℕ) : ℤ) + 6) + (kIdx : ℤ)
      (decide ((C (τ j)).evalW (evalMatrixList (C (τ j)) (a (τ j)) (d (τ j)) (g (τ j)) (B (τ j)) (Y (τ j))
          (signedCodeShiftList (sphereCols (a (τ j)) (d (τ j)) (g (τ j)) - 1) (code j) k)) ≠ 0),
       decide ((C (τ j)).evalW (evalMatrixList (C (τ j)) (a (τ j)) (d (τ j)) (g (τ j)) (B (τ j)) (Y (τ j))
          (signedCodeVecList (sphereCols (a (τ j)) (d (τ j)) (g (τ j)) - 1) (code j) k)) ≠ 0)))
    fun {L Z σ} hσ kIdx _ hkIdx => ?_
  have hcomp := hτ.trans hσ
  have hk : P Z (fun u => -(2 * ((sphereCols (a (τ (σ u))) (d (τ (σ u))) (g (τ (σ u))) - 1 : ℕ) : ℤ) + 6) +
      (kIdx u : ℤ)) :=
    (((((P.const Z (2 : ℤ)).imul (hm.pull hcomp).intCast).iadd (P.const Z (6 : ℤ))).ineg).iadd hkIdx.intCast)
  have hsh := signedCodeShiftList_P (hm.pull hcomp) (hm_sm.pull hcomp) (hcode.pull hσ) hk
  have hvc := signedCodeVecList_P (hm.pull hcomp) (hm_sm.pull hcomp) (hcode.pull hσ) hk
  have hb1 := sphereNzList_P (hK.pull hcomp) (hC.pull hcomp) (ha.pull hcomp) (hd.pull hcomp)
    (hg.pull hcomp) (hB.pull hcomp) (hY.pull hcomp) (hs_sm.pull hcomp) hsh
  have hb2 := sphereNzList_P (hK.pull hcomp) (hC.pull hcomp) (ha.pull hcomp) (hd.pull hcomp)
    (hg.pull hcomp) (hB.pull hcomp) (hY.pull hcomp) (hs_sm.pull hcomp) hvc
  exact hb1.pair hb2

/-- Large inputs that pass the small-order fast path (`8 * a * B < addOrderOf V.P`). -/
abbrev BigInput : Type := { D : LargeInput // smallOrderAndLog D.val = none }

/-- Padded tree for `BigInput`. -/
def X_big (D : BigInput) : Tree := X_pad D.val

theorem sub_X_big : TraceCRT.BinaryPT.Sub X_pad X_big Subtype.val :=
  Sub.reindex X_pad Subtype.val

/-- Canonical `Normalize.Route` and `Chart.Input` on any `D : BigInput`. -/
def bigChartInput (D : BigInput) : Chart.Input (Primary.projected D.val.val).1.K :=
  let V := (Primary.projected D.val.val).1
  let m := (Primary.projected D.val.val).2
  let hnone := smallOrderAndLog_none D.val.property D.property
  ((hnone.2.1.route m V.Q).ready).input

/-- Precomputed curve data bundled as a packed tree for `OuterQueryVM`! -/
def bigCurvePrep (D : BigInput) :=
  let V := (Primary.projected D.val.val).1
  let m := (Primary.projected D.val.val).2
  let n := ECIdentity.Rate.bits D.val.val.q
  let a := aComp n
  let d := dComp n
  let g := gComp n
  let B := BComp n
  let Y := YComp n
  let s := sphereCols a d g
  let u := Normalize.select m V.P V.Q
  let C := bigChartInput D
  let shList : List ℕ := List.ofFn (sphereShifts C a d g B Y)
  let zList : List V.K := List.ofFn (sphereSeedsLinear V.presentation C.a C.r C.s s)
  let entriesList : List (Columns.Entry V.K) :=
    List.ofFn fun i => Columns.entry C.evalW Chart.Input.first C.a (sphereShiftedCol C a d g B Y i)
  let pairUnitsList : List (List V.K) :=
    List.ofFn fun i => List.ofFn fun j =>
      C.evalW (sphereShiftedCol C a d g B Y i + sphereShiftedCol C a d g B Y j)
  let nzGrid := sphereNzGrid C a d g B Y
  (u, (Columns.Bits.source C, (shList, (zList, (entriesList, (pairUnitsList, nzGrid))))))

theorem bigCurvePrep_P : P X_big bigCurvePrep := by
  have hD := P_X_pad_D.pull sub_X_big
  have hproj := P_X_pad_projected.pull sub_X_big
  have hV := hproj.fst
  have hm := hproj.snd
  have hF := InputBits.presentation hV
  have hf := InputBits.field hF
  have hW := InputBits.curve hV
  have hP := InputBits.base hV
  have hQ := InputBits.target hV
  have ha := P_X_pad_a.pull sub_X_big
  have hd := P_X_pad_d.pull sub_X_big
  have hg := P_X_pad_g.pull sub_X_big
  have hB := P_X_pad_B.pull sub_X_big
  have hY := P_X_pad_Y.pull sub_X_big
  have hs := P_X_pad_s.pull sub_X_big
  have hs_sm := small_X_pad_s.pull sub_X_big
  have h3_sm := small_X_pad_3pow.pull sub_X_big
  have hu := select_program hf hW hP hQ hm
  have hQ' := selected_point hf hW hP hQ hu
  have hC : P X_big (fun D : BigInput => Columns.Bits.source (bigChartInput D)) :=
    input_program hf hW hP hQ' fun D => ((smallOrderAndLog_none D.val.property D.property).2.1.route
      (Primary.projected D.val.val).2 (Primary.projected D.val.val).1.Q).ready
  have hsh : P X_big (fun D : BigInput => List.ofFn (sphereShifts (bigChartInput D)
      (aComp (ECIdentity.Rate.bits D.val.val.q)) (dComp (ECIdentity.Rate.bits D.val.val.q))
      (gComp (ECIdentity.Rate.bits D.val.val.q)) (BComp (ECIdentity.Rate.bits D.val.val.q))
      (YComp (ECIdentity.Rate.bits D.val.val.q)))) :=
    P.ofFn hs hs_sm fun {_ _ _} hτ _ hi => sphereShifts_P hf hC ha hd hg hB hY hs_sm hτ hi
  have hCa : P X_big (fun D : BigInput => (bigChartInput D).a) := hC.fst
  have hCr : P X_big (fun D : BigInput => (bigChartInput D).r) := hC.snd.fst
  have hCs : P X_big (fun D : BigInput => (bigChartInput D).s) := hC.snd.snd.fst
  have hz : P X_big (fun D : BigInput => List.ofFn (sphereSeedsLinear (Primary.projected D.val.val).1.presentation
      (bigChartInput D).a (bigChartInput D).r (bigChartInput D).s
      (sphereCols (aComp (ECIdentity.Rate.bits D.val.val.q)) (dComp (ECIdentity.Rate.bits D.val.val.q))
        (gComp (ECIdentity.Rate.bits D.val.val.q))))) :=
    P.ofFn hs hs_sm fun {_ _ _} hτ _ hi => sphereSeedsLinear_P hF hCa hCr hCs hs hs_sm hτ hi
  have hent : P X_big (fun D : BigInput => List.ofFn fun i =>
      Columns.entry (bigChartInput D).evalW Chart.Input.first (bigChartInput D).a
        (sphereShiftedCol (bigChartInput D) (aComp (ECIdentity.Rate.bits D.val.val.q))
          (dComp (ECIdentity.Rate.bits D.val.val.q)) (gComp (ECIdentity.Rate.bits D.val.val.q))
          (BComp (ECIdentity.Rate.bits D.val.val.q)) (YComp (ECIdentity.Rate.bits D.val.val.q)) i)) :=
    P.ofFn hs hs_sm fun {_ _ _} hτ _ hi => sphereEntries_P hf hC ha hd hg hB hY hs_sm hτ hi
  have hpair : P X_big (fun D : BigInput =>
      List.ofFn fun i : Fin (sphereCols (aComp (ECIdentity.Rate.bits D.val.val.q))
          (dComp (ECIdentity.Rate.bits D.val.val.q)) (gComp (ECIdentity.Rate.bits D.val.val.q))) =>
        List.ofFn fun j : Fin (sphereCols (aComp (ECIdentity.Rate.bits D.val.val.q))
            (dComp (ECIdentity.Rate.bits D.val.val.q)) (gComp (ECIdentity.Rate.bits D.val.val.q))) =>
          (bigChartInput D).evalW
            (sphereShiftedCol (bigChartInput D) (aComp (ECIdentity.Rate.bits D.val.val.q))
              (dComp (ECIdentity.Rate.bits D.val.val.q)) (gComp (ECIdentity.Rate.bits D.val.val.q))
              (BComp (ECIdentity.Rate.bits D.val.val.q)) (YComp (ECIdentity.Rate.bits D.val.val.q)) i +
             sphereShiftedCol (bigChartInput D) (aComp (ECIdentity.Rate.bits D.val.val.q))
              (dComp (ECIdentity.Rate.bits D.val.val.q)) (gComp (ECIdentity.Rate.bits D.val.val.q))
              (BComp (ECIdentity.Rate.bits D.val.val.q)) (YComp (ECIdentity.Rate.bits D.val.val.q)) j)) := by
    refine P.ofFn hs hs_sm fun {J Y' τ} hτ i hi => ?_
    exact P.ofFn (hs.pull hτ) (hs_sm.pull hτ) fun {L Z σ} hσ j hj =>
      spherePairUnit_P hf hC ha hd hg hB hY hs_sm (hτ.trans hσ) (hi.pull hσ) hj
  have hnz := sphereNzGrid_P hf hC ha hd hg hB hY hs_sm h3_sm
  exact hu.pair (hC.pair (hsh.pair (hz.pair (hent.pair (hpair.pair hnz)))))

end CurvePrep

end Sqrt12.OuterPrepPT

#print axioms Sqrt12.OuterPrepPT.outerQ0_spec
#print axioms Sqrt12.OuterPrepPT.X_pad_width_le_overhead
#print axioms Sqrt12.OuterPrepPT.smallOrderAndLog_P
#print axioms Sqrt12.OuterPrepPT.smallOrderAndLog_some
#print axioms Sqrt12.OuterPrepPT.smallOrderAndLog_none
#print axioms Sqrt12.OuterPrepPT.outerPost_P
#print axioms Sqrt12.OuterPrepPT.outerPost_correct
#print axioms Sqrt12.OuterPrepPT.sphereNzGrid_matches
#print axioms Sqrt12.OuterPrepPT.bigCurvePrep_P
