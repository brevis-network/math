import Sqrt12.OuterQueryGroupVM1
import Mathlib.Tactic

/-!
# Query-Level `GroupRunCtx` Construction, `BinaryPT.P` Computability, & Budgets (`OuterQueryBuildPT`)

Provides the `BinaryPT.P` group-context builder and all concrete `GroupRunCtx.Ok` / `MaskCtx.Ok` /
width / inner-call budget proofs consumed by `OuterQueryVM.lean`:

1. **`QueryArg`, `QueryInput`, `X_query`**:
   Valid sphere query inputs `(D : BigInput, (isLog, k₀, center, H_sh))` with `X_query_width_le_overhead`.
2. **`groupPadExp`, `groupPadLen`, `groupPadTree`**:
   Fixed polynomial-of-`padLenOv n` padding tree dominating BOTH `overhead 7200 n` and
   `overhead C_W n` from `OuterBudgets.outer_innerCall_budgets`!
3. **`buildGroupRunCtx` & `P_buildGroupRunCtx`**:
   Builds the exact `GroupRunCtx` for `(D, (isLog, k₀, center, H_sh), j, σIdx)` in `BinaryPT.P`
   using `OuterNodeBuildPT`, `OuterGroupPT`, `OuterVMKit`, and `SphereGroupExp`.
4. **`buildGroupRunCtx_ok`, `buildGroupRunCtx_budgets`, & `buildGroupRunCtx_width_le_overhead`**:
   Discharges ALL fields of `GroupRunCtx.Ok`, `MaskCtx.Ok`, `(W_node, L_node, S0_node)` inner-call
   budgets, `N < p^m`, and `GroupRunCtx` bit-tree width `≤ overhead C n`!
-/

namespace Sqrt12.OuterQueryBuildPT

open Finset BigOperators Polynomial PowerSeries
open ECSolve ECSolve.Primary ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open ECIdentity ECIdentity.Rate ECIdentity.Sector
open SqrtTwelveRate
open Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.EllipticNetSphere Sqrt12.TateSphereBridge
open Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.GroupLayout Sqrt12.NodeInputBridge
open Sqrt12.SphereGroupExp Sqrt12.SphereGroupBridge Sqrt12.SphereRecovery
open Sqrt12.CurveNetBridge Sqrt12.CurveNetBridgePT Sqrt12.CurveSetupPT Sqrt12.BranchPrepPT
open Sqrt12.ArrayScanVM Sqrt12.InnerMachine Sqrt12.OuterParams Sqrt12.OuterBudgets
open Sqrt12.OuterPrepPT Sqrt12.OuterGroupPT Sqrt12.OuterNodeBuildPT Sqrt12.OuterFieldBridge
open Sqrt12.OuterVMKit Sqrt12.OuterBranchVM1 Sqrt12.OuterNodeEvalVM Sqrt12.OuterQueryHelpers
open Sqrt12.OuterQueryGroupVM
open scoped ECSolve.Columns.Bits

/-! ## Section 1: Query Input Subtype & `groupPadTree` -/

section QueryAndPad

/-- Unbundled sphere query arguments `(isLog, k₀, center, H_sh)`. -/
abbrev QueryArg := Bool × ℕ × ℤ × ℤ

/-- Validated query input `(D, (isLog, k₀, center, H_sh))` satisfying all preconditions of `queryProg_spec`. -/
abbrev QueryInput := { q : BigInput × QueryArg //
  let n := ECIdentity.Rate.bits q.1.val.val.q
  q.2.2.1 ≤ aComp n ∧
  0 ≤ q.2.2.2.2 ∧
  q.2.2.2.2 ≤ ECIdentity.Shell.budget (aComp n) (BComp n : ℤ) ∧
  q.2.2.2.1.natAbs < (BComp n) ^ (2 * aComp n + 4) }

/-- Packed input tree `encode (X_big D, (isLog, k₀, center, H_sh))` carried on the outer tape. -/
def X_query (q : QueryInput) : Tree :=
  encode (X_big q.val.1, q.val.2)

theorem sub_X_big_of_query : TraceCRT.BinaryPT.Sub X_big X_query (fun q => q.val.1) :=
  P.of_raw (P.input X_query).raw.left

theorem P_X_query_arg : P X_query (fun q => q.val.2) :=
  P.of_raw (P.input X_query).raw.right

theorem padLenOv_le_X_query_width (q : QueryInput) :
    padLenOv (ECIdentity.Rate.bits q.val.1.val.val.q) ≤ (X_query q).width := by
  have hw : (X_query q).width = (X_big q.val.1).width + (encode q.val.2).width + 1 := rfl
  have hp := padLenOv_le_X_pad_width q.val.1.val
  change padLenOv (ECIdentity.Rate.bits q.val.1.val.val.q) ≤ (X_big q.val.1).width at hp
  omega

theorem small_X_query {f : QueryInput → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ q : QueryInput, (f q : ℝ) ≤ overhead C (ECIdentity.Rate.bits q.val.1.val.val.q)) :
    Small X_query f :=
  small_of_le_overhead hC padLenOv_le_X_query_width hf

/-- Uniform `overhead 12 n` width bound on `X_query q`. -/
theorem X_query_width_le_overhead (q : QueryInput) :
    ((X_query q).width : ℝ) ≤ overhead 12 (ECIdentity.Rate.bits q.val.1.val.val.q) := by
  set D := q.val.1
  set n := ECIdentity.Rate.bits D.val.val.q
  have hspec := outerQ0_spec D.val.property
  have hn900 : 900 ≤ n := hspec.2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
  have hXb : ((X_big D).width : ℝ) ≤ overhead 5 n := X_pad_width_le_overhead D.val
  have ha_eq : aComp n = SqrtTwelveRate.a n := aComp_eq n
  have hB_eq : BComp n = SqrtTwelveRate.B n := BComp_eq hn1
  have ha_le : (aComp n : ℝ) ≤ 2 * √(n : ℝ) := ha_eq ▸ a_le_two_sqrt hn1
  have hB_le : (BComp n : ℝ) ≤ overhead 3 n := hB_eq ▸ B_le_overhead_three hn4
  have hB_ge5 : 5 ≤ BComp n := hB_eq ▸ B_ge_five hn1
  have hBsz : (BComp n).size ≤ 3 * n + 4 := by
    have h1 : (BComp n : ℝ) < (2 : ℝ) ^ (3 * n + 4 : ℕ) := by
      have hsq_le : √(n : ℝ) ≤ (n : ℝ) := by nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
      have hexp : 3 * √(n : ℝ) < (3 * n + 4 : ℕ) := by push_cast; linarith
      calc (BComp n : ℝ) ≤ overhead 3 n := hB_le
        _ < (2 : ℝ) ^ ((3 * n + 4 : ℕ) : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
        _ = (2 : ℝ) ^ (3 * n + 4 : ℕ) := Real.rpow_natCast 2 _
    exact Nat.size_le.mpr (by exact_mod_cast h1)
  have hwi : (encode q.val.2.1).width ≤ 2 := by cases q.val.2.1 <;> decide
  have hwk0 : (encode q.val.2.2.1).width ≤ n + 2 := by
    rw [width_encode_nat]
    have h1 : q.val.2.2.1.size ≤ q.val.2.2.1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have h2 : (aComp n : ℝ) ≤ (n : ℝ) := by nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
    have h3 : q.val.2.2.1 ≤ n := q.property.1.trans (by exact_mod_cast h2)
    omega
  have hwc : (encode q.val.2.2.2.1).width ≤ (2 * aComp n + 4) * (3 * n + 4) + 6 := by
    have hlt : q.val.2.2.2.1.natAbs < 2 ^ ((2 * aComp n + 4) * (3 * n + 4)) := by
      calc q.val.2.2.2.1.natAbs < (BComp n) ^ (2 * aComp n + 4) := q.property.2.2.2
        _ ≤ (2 ^ (3 * n + 4)) ^ (2 * aComp n + 4) :=
            Nat.pow_le_pow_left ((Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) hBsz)) _
        _ = 2 ^ ((2 * aComp n + 4) * (3 * n + 4)) := by rw [← pow_mul, mul_comm]
    have hsz : q.val.2.2.2.1.natAbs.size ≤ (2 * aComp n + 4) * (3 * n + 4) := Nat.size_le.mpr hlt
    have habs : |q.val.2.2.2.1| ≤ (2 : ℤ) ^ q.val.2.2.2.1.natAbs.size := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast (Nat.lt_size_self _).le
    have hw := ECSolve.Integral.width_int_of_bound habs
    omega
  have hwH : (encode q.val.2.2.2.2).width ≤ 10 * n + 20 := by
    have hH_le : q.val.2.2.2.2.natAbs ≤ aComp n * (BComp n) ^ 2 := by
      have h0 := q.property.2.1
      have h1 := q.property.2.2.1
      unfold ECIdentity.Shell.budget at h1
      have hhalf : ((BComp n : ℤ) - 1) / 2 ≤ (BComp n : ℤ) := by omega
      have hsq : (((BComp n : ℤ) - 1) / 2) ^ 2 ≤ (BComp n : ℤ) ^ 2 := pow_le_pow_left₀ (by omega) hhalf 2
      have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℤ) (aComp n))
      have hnat : (q.val.2.2.2.2.natAbs : ℤ) ≤ ((aComp n * (BComp n) ^ 2 : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg h0]; push_cast; linarith
      exact Int.ofNat_le.mp hnat
    have ha_lt : aComp n < 2 ^ n := by
      have h1 : (aComp n : ℝ) ≤ (n : ℝ) := by nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
      exact (show aComp n ≤ n by exact_mod_cast h1).trans_lt Nat.lt_two_pow_self
    have hlt : q.val.2.2.2.2.natAbs < 2 ^ (n + 2 * (3 * n + 4)) := by
      calc q.val.2.2.2.2.natAbs ≤ aComp n * (BComp n) ^ 2 := hH_le
        _ < 2 ^ n * (2 ^ (3 * n + 4)) ^ 2 := by
            have hB2 : (BComp n) ^ 2 ≤ (2 ^ (3 * n + 4)) ^ 2 :=
              Nat.pow_le_pow_left ((Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) hBsz)) 2
            exact Nat.mul_lt_mul_of_lt_of_le' ha_lt hB2 (pow_pos (by omega) 2)
        _ = 2 ^ (n + 2 * (3 * n + 4)) := by rw [← pow_mul, mul_comm (3 * n + 4) 2, ← pow_add]
    have hsz : q.val.2.2.2.2.natAbs.size ≤ n + 2 * (3 * n + 4) := Nat.size_le.mpr hlt
    have habs : |q.val.2.2.2.2| ≤ (2 : ℤ) ^ q.val.2.2.2.2.natAbs.size := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast (Nat.lt_size_self _).le
    have hw := ECSolve.Integral.width_int_of_bound habs
    omega
  have hw_arg : (encode q.val.2).width ≤ (2 * aComp n + 4) * (3 * n + 4) + 11 * n + 35 := by
    have h1 : (encode q.val.2).width =
        (encode q.val.2.1).width + ((encode q.val.2.2.1).width +
          ((encode q.val.2.2.2.1).width + (encode q.val.2.2.2.2).width + 1) + 1) + 1 := rfl
    omega
  have hw_arg_r : ((encode q.val.2).width : ℝ) ≤ overhead 11 n := by
    have h1 : ((encode q.val.2).width : ℝ) ≤ (2 * (aComp n : ℝ) + 4) * (3 * (n : ℝ) + 4) + 11 * (n : ℝ) + 35 := by
      exact_mod_cast hw_arg
    have h2 : (2 * (aComp n : ℝ) + 4) * (3 * (n : ℝ) + 4) + 11 * (n : ℝ) + 35 ≤ 64 * (n : ℝ) ^ 2 := by
      have ha_n : (aComp n : ℝ) ≤ (n : ℝ) := by nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
      have hn1' : (900 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn900
      nlinarith
    have hn4_ov : (n : ℝ) ≤ overhead 4 n := nat_le_overhead_four (by omega)
    have hn2_ov : (n : ℝ) ^ 2 ≤ overhead 8 n := by
      calc (n : ℝ) ^ 2 ≤ (overhead 4 n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn4_ov 2
        _ = overhead 8 n := by rw [overhead_pow]; norm_num
    have h64 : (64 : ℝ) ≤ overhead 3 n := by
      have : (64 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by norm_num
      exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    calc ((encode q.val.2).width : ℝ) ≤ 64 * (n : ℝ) ^ 2 := h1.trans h2
      _ ≤ overhead 3 n * overhead 8 n := mul_le_mul h64 hn2_ov (sq_nonneg _) (overhead_pos _ _).le
      _ = overhead 11 n := by rw [overhead_mul]; norm_num
  have hpair : (X_query q).width = (X_big D).width + (encode q.val.2).width + 1 := rfl
  have h5_11 : overhead 5 n ≤ overhead 11 n := overhead_mono (by norm_num)
  have h1_11 : (1 : ℝ) ≤ overhead 11 n := one_le_overhead (by norm_num)
  have h3_1 : (3 : ℝ) ≤ overhead 1 n := by
    have : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
    exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  rw [hpair]; push_cast
  calc ((X_big D).width : ℝ) + ((encode q.val.2).width : ℝ) + 1
      ≤ 3 * overhead 11 n := by linarith
    _ ≤ overhead 1 n * overhead 11 n := mul_le_mul_of_nonneg_right h3_1 (overhead_pos _ _).le
    _ = overhead 12 n := by rw [overhead_mul]; norm_num

/-- Extracted width constant `C_W` from `OuterBudgets.outer_innerCall_budgets`. -/
noncomputable def innerBudgetsCW : ℝ :=
  Classical.choose (Classical.choose_spec OuterBudgets.outer_innerCall_budgets).2

/-- Extracted inner space constant `C_S0` from `OuterBudgets.outer_innerCall_budgets`. -/
noncomputable def innerBudgetsCS0 : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec OuterBudgets.outer_innerCall_budgets).2)

/-- Extracted inner time constant `C_L0` from `OuterBudgets.outer_innerCall_budgets`. -/
noncomputable def innerBudgetsCL0 : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec OuterBudgets.outer_innerCall_budgets).2))

/-- Fixed global constant exponent `groupPadExp` so `(padLenOv n) ^ groupPadExp` dominates
BOTH `overhead 7200 n` AND `overhead innerBudgetsCW n`. -/
noncomputable def groupPadExp : ℕ :=
  max 7200 (Nat.ceil innerBudgetsCW)

/-- Group-level padding length `(padLenOv n) ^ groupPadExp`. -/
noncomputable def groupPadLen (n : ℕ) : ℕ :=
  (padLenOv n) ^ groupPadExp

/-- Group-level padding word `List.replicate (groupPadLen n) false`. -/
noncomputable def groupPadTree (n : ℕ) : List Bool :=
  List.replicate (groupPadLen n) false

theorem overhead_le_groupPadLen {C : ℝ} (hC : 0 ≤ C) (hCle : Nat.ceil C ≤ groupPadExp) (n : ℕ) :
    overhead C n ≤ (groupPadLen n : ℝ) := by
  have h1 := overhead_le_padLenOv_pow hC n
  have hge1 : (1 : ℝ) ≤ (padLenOv n : ℝ) := by exact_mod_cast padLenOv_pos n
  calc overhead C n ≤ (padLenOv n : ℝ) ^ Nat.ceil C := h1
    _ ≤ (padLenOv n : ℝ) ^ groupPadExp := pow_le_pow_right₀ hge1 hCle
    _ = (groupPadLen n : ℝ) := by unfold groupPadLen; push_cast; rfl

theorem groupPadLen_le_overhead {n : ℕ} (hn : 4 ≤ n) :
    (groupPadLen n : ℝ) ≤ overhead (2 * (groupPadExp : ℝ)) n := by
  have hpl := padLenOv_le_two_overhead n
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have hle2 : (padLenOv n : ℝ) ≤ overhead 2 n := by
    calc (padLenOv n : ℝ) ≤ 2 * overhead 1 n := hpl
      _ ≤ overhead 1 n * overhead 1 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
      _ = overhead 2 n := by rw [overhead_mul]; norm_num
  unfold groupPadLen; rw [Nat.cast_pow]
  calc (padLenOv n : ℝ) ^ groupPadExp ≤ (overhead 2 n) ^ groupPadExp :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle2 groupPadExp
    _ = overhead (2 * (groupPadExp : ℝ)) n := overhead_pow 2 n groupPadExp

theorem P_groupPadTree {I : Type} {X : I → Tree} {q : I → QueryInput}
    (hq : TraceCRT.BinaryPT.Sub X_query X q) :
    P X (fun i => groupPadTree (ECIdentity.Rate.bits (q i).val.1.val.val.q)) := by
  have hD : TraceCRT.BinaryPT.Sub X_big X (fun i => (q i).val.1) := sub_X_big_of_query.pull hq
  have hn := (P_X_pad_bits.pull sub_X_big).pull hD
  have hsn := (small_X_pad_bits.pull sub_X_big).pull hD
  have hpl := OuterParams.P.padLenOv hn hsn
  have hlen : P X (fun i => groupPadLen (ECIdentity.Rate.bits (q i).val.1.val.val.q)) :=
    hpl.npow (P.const X groupPadExp) (Small.const X groupPadExp)
  have hslen : Small X (fun i => groupPadLen (ECIdentity.Rate.bits (q i).val.1.val.val.q)) := by
    have hsm_pl : Small X (fun i => padLenOv (ECIdentity.Rate.bits (q i).val.1.val.val.q)) :=
      (small_X_query (C := 2) (by norm_num) fun q0 => by
        have hspec := outerQ0_spec q0.val.1.val.property
        have h2_ov : (2 : ℝ) ≤ overhead 1 (ECIdentity.Rate.bits q0.val.1.val.val.q) :=
          two_le_overhead le_rfl (by have := hspec.2.1; omega)
        calc (padLenOv (ECIdentity.Rate.bits q0.val.1.val.val.q) : ℝ)
            ≤ 2 * overhead 1 _ := padLenOv_le_two_overhead _
          _ ≤ overhead 1 _ * overhead 1 _ := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
          _ = overhead 2 _ := by rw [overhead_mul]; norm_num).pull hq
    obtain ⟨k, hk⟩ := hsm_pl
    refine ⟨k * groupPadExp, fun i => ?_⟩
    unfold groupPadLen
    calc (padLenOv (ECIdentity.Rate.bits (q i).val.1.val.val.q)) ^ groupPadExp
        ≤ (((X i).width + 2) ^ k) ^ groupPadExp := Nat.pow_le_pow_left (hk i) groupPadExp
      _ = ((X i).width + 2) ^ (k * groupPadExp) := (pow_mul _ _ _).symm
  exact P_replicate hlen hslen (P.const X false)

end QueryAndPad

/-! ## Section 2: `BinaryPT.P` Builders for Odd Chain, Affine/Quad Forms, & `GroupRunCtx` -/

section GroupBuildHelpers

private lemma list_finRange_map_eq {α : Type*} (m : ℕ) (f : ℕ → α) :
    (List.finRange m).map (fun i => f i.val) = (List.range m).map f := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl

private lemma upperPairs_map_eq {α : Type*} (m : ℕ) (f : ℕ → ℕ → α) :
    (upperPairs m).map (fun p => f p.1.val p.2.val) =
      (List.range m).flatMap fun i =>
        ((List.range m).filter fun j => decide (i < j)).map fun j => f i j := by
  unfold upperPairs
  rw [List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
  rw [List.map_map]
  simp only [Function.comp_def]
  rw [List.filter_map, List.map_map]
  rfl

private lemma oddSteps_eq_flatMap (Y d h₀ M : ℕ) :
    oddSteps Y d h₀ M =
      (List.range d).flatMap fun k =>
        (splitOdd ((M / Y ^ k) % Y)).map fun c => (c, h₀ + k) := by
  induction d generalizing h₀ M with
  | zero => simp [oddSteps]
  | succ d ih =>
    rw [oddSteps, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, ih (h₀ + 1) (M / Y)]
    simp only [pow_zero, Nat.div_one, add_zero]
    congr 1
    refine congrArg List.flatten (List.map_congr_left fun k _ => ?_)
    simp only [Nat.div_div_eq_div_mul, ← pow_succ']
    congr 1; funext c; exact Prod.ext rfl (by omega)

theorem P_oddSteps {I : Type} {X : I → Tree} {Y d M : I → ℕ}
    (hY : P X Y) (hd : P X d) (hsd : Small X d) (hM : P X M) :
    P X (fun i => oddSteps (Y i) (d i) 0 (M i)) := by
  have hfm : P X (fun i => (List.range (d i)).flatMap fun k =>
      (splitOdd ((M i / (Y i) ^ k) % Y i)).map fun c => (c, 0 + k)) := by
    refine (hd.range hsd).flatMap fun {J Z σ} hσ k hk_mem hk => ?_
    have hk_sm : Small Z k := (hsd.pull hσ).mono fun u => (List.mem_range.mp (hk_mem u)).le
    have hdig : P Z (fun u => (M (σ u) / (Y (σ u)) ^ k u) % Y (σ u)) :=
      ((hM.pull hσ).ndiv ((hY.pull hσ).npow hk hk_sm)).nmod (hY.pull hσ)
    have hso : P Z (fun u => splitOdd ((M (σ u) / (Y (σ u)) ^ k u) % Y (σ u))) :=
      (hdig.eq (P.const Z 0)).ite (P.const Z [])
        (((hdig.nmod (P.const Z 2)).eq (P.const Z 1)).ite (hdig.cons (P.const Z []))
          ((hdig.nsub (P.const Z 1)).cons ((P.const Z 1).cons (P.const Z []))))
    exact hso.map fun {_ _ τ} hτ c _ hc => hc.pair ((P.const _ 0).nadd (hk.pull hτ))
  exact hfm.congr fun i => (oddSteps_eq_flatMap (Y i) (d i) 0 (M i)).symm

theorem P_oddChainEndpoints {I : Type} {X : I → Tree} {Y d M r : I → ℕ}
    (hY : P X Y) (hY1 : ∀ i, 1 < Y i) (hd : P X d) (hsd : Small X d) (hM : P X M) (hr : P X r) :
    P X (fun i => oddChainEndpoints (Y i) (d i) (M i) (r i)) := by
  unfold oddChainEndpoints
  have hsteps := P_oddSteps hY hd hsd hM
  refine ECSolve.Scalar.list_nsum ((hsteps.take hr).map fun {J Z σ} hσ p hp_mem hp => ?_)
  have hp2_sm : Small Z (fun u => (p u).2) :=
    (hsd.pull hσ).mono fun u => by
      have hmem := List.mem_of_mem_take (hp_mem u)
      have := (oddSteps_props (hY1 (σ u)) (d (σ u)) 0 (M (σ u)) hmem).2.2.2.2
      omega
  exact hp.fst.nmul ((hY.pull hσ).npow hp.snd hp2_sm)

theorem P_sphereRestList {I : Type} {X : I → Tree} {Y d M j : I → ℕ}
    (hY : P X Y) (hd : P X d) (hsd : Small X d) (hM : P X M) (hj : P X j) :
    P X (fun i => sphereRestList (Y i) (d i) (M i) (j i)) := by
  unfold sphereRestList
  have hsteps := P_oddSteps hY hd hsd hM
  have hslen : Small X (fun i => (oddSteps (Y i) (d i) 0 (M i)).length + 1) :=
    ((Small.const X 2).mul hsd).succ.mono fun i => by
      have := oddSteps_length (Y i) (d i) 0 (M i); omega
  refine ((hsteps.length.nadd (P.const X 1)).range hslen).filter fun {_ _ _} hσ q _ hq => ?_
  have h1 := (hq.eq (hj.pull hσ)).bnot
  have h2 := (hq.eq ((hj.pull hσ).nadd (P.const _ 1))).bnot
  exact (h1.band h2).congr fun u => by simp

theorem P_affNeg {I : Type} {X : I → Tree} {dim : I → ℕ} {a : I → AffForm}
    (hd : P X dim) (hsd : Small X dim) (ha : P X a) :
    P X (fun i => affNeg (dim i) (a i)) := by
  unfold affNeg
  exact P.mkAffForm (P.af_const ha).ineg
    (P.ofFn hd hsd fun {_ _ _} hσ k hk => (P_getD_int (P.af_coeffs (ha.pull hσ)) hk (P.const _ 0)).ineg)

private theorem P_intChoose2 {I : Type} {X : I → Tree} {x : I → ℤ} (hx : P X x) :
    P X (fun i => x i * (x i - 1) / 2) := by
  refine ((((hx.imul (hx.isub (P.const X 1))).natAbs).ndiv (P.const X 2)).intCast).congr fun i => ?_
  have hnn : 0 ≤ x i * (x i - 1) := by
    rcases le_or_gt (x i) 0 with h | h
    · nlinarith
    · have : 1 ≤ x i := by omega
      nlinarith
  have habs : ((x i * (x i - 1)).natAbs : ℤ) = x i * (x i - 1) := Int.natAbs_of_nonneg hnn
  omega

theorem P_affChoose2ToQuad {I : Type} {X : I → Tree} {dim : I → ℕ} {a : I → AffForm}
    (hd : P X dim) (hsd : Small X dim) (ha : P X a) :
    P X (fun i => affChoose2ToQuad (dim i) (a i)) := by
  unfold affChoose2ToQuad
  refine P_mkQuadFormData (P_intChoose2 (P.af_const ha))
    (P.ofFn hd hsd fun {_ _ _} hσ k hk =>
      let ai := P_getD_int (P.af_coeffs (ha.pull hσ)) hk (P.const _ 0)
      ((P.af_const (ha.pull hσ)).imul ai).iadd (P_intChoose2 ai))
    (P.ofFn hd hsd fun {_ _ _} hσ k hk =>
      let ai := P_getD_int (P.af_coeffs (ha.pull hσ)) hk (P.const _ 0)
      ai.imul ai)
    (P.ofFn hd hsd fun {_ _ _} hσ u hu =>
      P.ofFn (hd.pull hσ) (hsd.pull hσ) fun {_ _ _} hτ v hv =>
        let hst := hσ.trans hτ
        let au := P_getD_int (P.af_coeffs (ha.pull hst)) (hu.pull hτ) (P.const _ 0)
        let av := P_getD_int (P.af_coeffs (ha.pull hst)) hv (P.const _ 0)
        ((hu.pull hτ).nlt hv).ite (au.imul av) (P.const _ 0))

theorem P_quadScale {I : Type} {X : I → Tree} {dim : I → ℕ} {k : I → ℤ} {q : I → QuadFormData}
    (hd : P X dim) (hsd : Small X dim) (hk : P X k) (hq : P X q) :
    P X (fun i => quadScale (dim i) (k i) (q i)) := by
  unfold quadScale
  refine P_mkQuadFormData (hk.imul (P.qf_const hq))
    (P.ofFn hd hsd fun {_ _ _} hσ j hj =>
      (hk.pull hσ).imul (P_getD_int (P.qf_lin (hq.pull hσ)) hj (P.const _ 0)))
    (P.ofFn hd hsd fun {_ _ _} hσ j hj =>
      (hk.pull hσ).imul (P_getD_int (P.qf_diagC2 (hq.pull hσ)) hj (P.const _ 0)))
    (P.ofFn hd hsd fun {_ _ _} hσ u hu =>
      P.ofFn (hd.pull hσ) (hsd.pull hσ) fun {_ _ _} hτ v hv =>
        (hk.pull (hσ.trans hτ)).imul
          (P_getD_int (P_getD_list_int (P.qf_cross (hq.pull (hσ.trans hτ))) (hu.pull hτ)) hv (P.const _ 0)))

theorem P_quadSub {I : Type} {X : I → Tree} {dim : I → ℕ} {p q : I → QuadFormData}
    (hd : P X dim) (hsd : Small X dim) (hp : P X p) (hq : P X q) :
    P X (fun i => quadSub (dim i) (p i) (q i)) :=
  P_quadAdd hd hsd hp (P_quadScale hd hsd (P.const X (-1 : ℤ)) hq)

theorem P_univBasisQF {I : Type} {X : I → Tree} {dim : I → ℕ}
    (hd : P X dim) (hsd : Small X dim) :
    P X (fun i => univBasisQF (dim i)) := by
  have hc := P_quadConst hd hsd (P.const X (1 : ℤ))
  have hl : P X (fun i => (List.range (dim i)).map fun k => basisLinQF (dim i) k) :=
    (hd.range hsd).map fun {_ _ _} hσ _ _ hk =>
      let hd' := hd.pull hσ; let hsd' := hsd.pull hσ
      let hz := P_replicate hd' hsd' (P.const _ (0 : ℤ))
      P_mkQuadFormData (P.const _ (0 : ℤ))
        (P.ofFn hd' hsd' fun {_ _ _} hτ u hu =>
          let hu_val : P _ (fun w => (u w).val) := P.of_raw hu.raw
          (hu_val.eq (hk.pull hτ)).ite (P.const _ (1 : ℤ)) (P.const _ (0 : ℤ)))
        hz (P_replicate hd' hsd' hz)
  have hdg : P X (fun i => (List.range (dim i)).map fun k => basisDiagC2QF (dim i) k) :=
    (hd.range hsd).map fun {_ _ _} hσ _ _ hk =>
      let hd' := hd.pull hσ; let hsd' := hsd.pull hσ
      let hz := P_replicate hd' hsd' (P.const _ (0 : ℤ))
      P_mkQuadFormData (P.const _ (0 : ℤ)) hz
        (P.ofFn hd' hsd' fun {_ _ _} hτ u hu =>
          let hu_val : P _ (fun w => (u w).val) := P.of_raw hu.raw
          (hu_val.eq (hk.pull hτ)).ite (P.const _ (1 : ℤ)) (P.const _ (0 : ℤ)))
        (P_replicate hd' hsd' hz)
  have hcr : P X (fun i => (List.range (dim i)).flatMap fun a =>
      ((List.range (dim i)).filter fun b => decide (a < b)).map fun b => basisCrossQF (dim i) a b) := by
    refine (hd.range hsd).flatMap fun {_ _ _} hσ a _ ha => ?_
    have hfil := ((hd.pull hσ).range (hsd.pull hσ)).filter (p := fun u b => decide (a u < b)) fun {_ _ _} hτ _ _ hb => (ha.pull hτ).nlt hb
    refine hfil.map fun {_ _ τ} hτ b _ hb => ?_
    have hst := hσ.trans hτ
    let hd' := hd.pull hst; let hsd' := hsd.pull hst
    let hz := P_replicate hd' hsd' (P.const _ (0 : ℤ))
    exact P_mkQuadFormData (P.const _ (0 : ℤ)) hz hz
      (P.ofFn hd' hsd' fun {_ _ ρ} hρ u hu =>
        P.ofFn (hd'.pull hρ) (hsd'.pull hρ) fun {_ _ η} hη v hv =>
          let hu_val : P _ (fun w => (u (η w)).val) := P.of_raw (hu.pull hη).raw
          let hv_val : P _ (fun w => (v w).val) := P.of_raw hv.raw
          ((hu_val.eq (ha.pull (hτ.trans (hρ.trans hη)))).ite
            ((hv_val.eq (hb.pull (hρ.trans hη))).ite (P.const _ (1 : ℤ)) (P.const _ (0 : ℤ)))
            (P.const _ (0 : ℤ))).congr fun w => by
              by_cases h1 : (u (η w)).val = a (τ (ρ (η w))) <;> simp [h1])
  exact ((hc.cons hl).append hdg).append hcr |>.congr fun i => by
    unfold univBasisQF
    rw [list_finRange_map_eq _ (fun k => basisLinQF (dim i) k),
        list_finRange_map_eq _ (fun k => basisDiagC2QF (dim i) k),
        upperPairs_map_eq _ (fun a b => basisCrossQF (dim i) a b)]

theorem P_quadBasisCoeffs {I : Type} {X : I → Tree} {dim : I → ℕ} {q : I → QuadFormData}
    (hd : P X dim) (hsd : Small X dim) (hq : P X q) :
    P X (fun i => quadBasisCoeffs (dim i) (q i)) := by
  have hl := (hd.range hsd).map (f := fun i k => (q i).lin.getD k 0) fun {_ _ _} hσ _ _ hk =>
    P_getD_int (P.qf_lin (hq.pull hσ)) hk (P.const _ 0)
  have hdg := (hd.range hsd).map (f := fun i k => (q i).diagC2.getD k 0) fun {_ _ _} hσ _ _ hk =>
    P_getD_int (P.qf_diagC2 (hq.pull hσ)) hk (P.const _ 0)
  have hcr : P X (fun i => (List.range (dim i)).flatMap fun a =>
      ((List.range (dim i)).filter fun b => decide (a < b)).map fun b => ((q i).cross.getD a []).getD b 0) := by
    refine (hd.range hsd).flatMap fun {_ _ _} hσ a _ ha => ?_
    have hfil := ((hd.pull hσ).range (hsd.pull hσ)).filter (p := fun u b => decide (a u < b)) fun {_ _ _} hτ _ _ hb => (ha.pull hτ).nlt hb
    exact hfil.map fun {_ _ _} hτ _ _ hb =>
      P_getD_int (P_getD_list_int (P.qf_cross (hq.pull (hσ.trans hτ))) (ha.pull hτ)) hb (P.const _ 0)
  exact (((P.qf_const hq).cons hl).append hdg).append hcr |>.congr fun i => by
    unfold quadBasisCoeffs
    rw [list_finRange_map_eq _ (fun k => (q i).lin.getD k 0),
        list_finRange_map_eq _ (fun k => (q i).diagC2.getD k 0),
        upperPairs_map_eq _ (fun a b => ((q i).cross.getD a []).getD b 0)]

theorem P_groupUnitSlotList {I : Type} {X : I → Tree} {s : I → ℕ}
    (hs : P X s) (hss : Small X s) :
    P X (fun i => groupUnitSlotList (s i)) := by
  have hp1 := (hs.range hss).map (f := fun _ k => 2 + k) fun {_ _ _} _ _ _ hk => (P.const _ 2).nadd hk
  have hp2 := (hs.range hss).map (f := fun i k => 2 + s i + k) fun {_ _ _} hσ _ _ hk =>
    ((P.const _ 2).nadd (hs.pull hσ)).nadd hk
  have hp3 : P X (fun i => (List.range (s i)).flatMap fun a =>
      ((List.range (s i)).filter fun b => decide (a < b)).map fun b => 2 + 2 * s i + a * s i + b) := by
    refine (hs.range hss).flatMap fun {_ _ _} hσ a _ ha => ?_
    have hfil := ((hs.pull hσ).range (hss.pull hσ)).filter (p := fun u b => decide (a u < b)) fun {_ _ _} hτ _ _ hb => (ha.pull hτ).nlt hb
    exact hfil.map fun {_ _ _} hτ _ _ hb =>
      (((P.const _ 2).nadd ((P.const _ 2).nmul (hs.pull (hσ.trans hτ)))).nadd
        ((ha.pull hτ).nmul (hs.pull (hσ.trans hτ)))).nadd hb
  exact ((P.const X 0).cons ((P.const X 1).cons ((hp1.append hp2).append hp3))).congr fun i => by
    unfold groupUnitSlotList
    rw [list_finRange_map_eq _ (fun k => 2 + k),
        list_finRange_map_eq _ (fun k => 2 + s i + k),
        upperPairs_map_eq _ (fun a b => 2 + 2 * s i + a * s i + b)]

theorem P_groupTExpQF {I : Type} {X : I → Tree} {gd : I → GroupData}
    (hgd : P X gd) (hsh0 : Small X (fun i => (gd i).h₀))
    (hsdim : Small X (fun i => (gd i).toSpec.dim)) (hsg : Small X (fun i => (gd i).g)) :
    P X (fun i => groupTExpQF (gd i).toSpec) := by
  have hdim := P_gd_dim hgd hsh0
  have hord := ((P_gd_h₀ hgd).range hsh0).map (f := fun i μ => affChoose2ToQuad (gd i).toSpec.dim ((gd i).toSpec.coordAff μ))
    fun {_ _ _} hσ _ _ hμ =>
      P_affChoose2ToQuad (hdim.pull hσ) (hsdim.pull hσ)
        (P_gd_coordAff (hgd.pull hσ) (hsh0.pull hσ) (hsdim.pull hσ) (hsg.pull hσ) hμ)
  have hσ := P_gd_σCodes hgd
  have hcone := (hσ.length.range hσ.length_small).map (f := fun i ν =>
      let (lA, nuA, kA) := (gd i).toSpec.coneTripleAff ν
      quadAdd (gd i).toSpec.dim
        (quadAdd (gd i).toSpec.dim (affChoose2ToQuad (gd i).toSpec.dim lA)
          (affChoose2ToQuad (gd i).toSpec.dim (affNeg (gd i).toSpec.dim nuA)))
        (affMulToQuad (gd i).toSpec.dim nuA kA))
    fun {_ _ _} hσ _ _ hν => by
      have hdim' := hdim.pull hσ; have hsdim' := hsdim.pull hσ
      have htri := P_gd_coneTripleAff (hgd.pull hσ) (hsh0.pull hσ) hsdim' (hsg.pull hσ) hν
      exact P_quadAdd hdim' hsdim'
        (P_quadAdd hdim' hsdim' (P_affChoose2ToQuad hdim' hsdim' htri.fst)
          (P_affChoose2ToQuad hdim' hsdim' (P_affNeg hdim' hsdim' htri.snd.fst)))
        (P_affMulToQuad hdim' hsdim' htri.snd.fst htri.snd.snd)
  exact (P_quadAdd hdim hsdim (P_quadSum hdim hsdim hord) (P_quadSum hdim hsdim hcone)).congr fun i => by
    unfold groupTExpQF GroupData.toSpec; simp [List.length_map]

/-- Index-free list version of `scaleAQF`, `scaleBQF`, `scaleDQF` for clean `BinaryPT.P` proofs. -/
private def scaleAQFList (dim : ℕ) (vs : List AffForm) (i : ℕ) : QuadFormData :=
  let vsum := vs.foldl (affAdd dim) (affZero dim)
  let vi := vs.getD i (affZero dim)
  quadSub dim (quadScale dim 2 (affSqToQuad dim vi)) (affMulToQuad dim vi vsum)

private lemma scaleAQFList_eq {dim s : ℕ} (v : Fin s → AffForm) (i : Fin s) :
    scaleAQFList dim (List.ofFn v) i.val = scaleAQF dim v i := by
  unfold scaleAQFList scaleAQF affSum
  have hvi : (List.ofFn v).getD i.val (affZero dim) = v i := by
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
  have hvsum : (List.ofFn v).foldl (affAdd dim) (affZero dim) =
      ((List.finRange s).map v).foldl (affAdd dim) (affZero dim) := by
    rw [List.ofFn_eq_map]
  dsimp only
  rw [hvi, hvsum]

private def scaleBQFList (dim : ℕ) (vs : List AffForm) (i j : ℕ) : QuadFormData :=
  if i < j then affMulToQuad dim (vs.getD i (affZero dim)) (vs.getD j (affZero dim)) else quadZero dim

private lemma scaleBQFList_eq {dim s : ℕ} (v : Fin s → AffForm) (i j : Fin s) :
    scaleBQFList dim (List.ofFn v) i.val j.val = scaleBQF dim v i j := by
  unfold scaleBQFList scaleBQF
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn,
      List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
  rfl

private def scaleDQFList (dim s : ℕ) (vs : List AffForm) : QuadFormData :=
  quadAdd dim
    (quadSum dim ((List.range s).map fun i => scaleAQFList dim vs i))
    (quadSum dim ((List.range s).flatMap fun a =>
      ((List.range s).filter fun b => decide (a < b)).map fun b => scaleBQFList dim vs a b))

private lemma scaleDQFList_eq {dim s : ℕ} (v : Fin s → AffForm) :
    scaleDQFList dim s (List.ofFn v) = scaleDQF dim v := by
  unfold scaleDQFList scaleDQF
  congr 1
  · congr 1
    rw [← list_finRange_map_eq]
    exact List.map_congr_left fun i _ => scaleAQFList_eq v i
  · congr 1
    rw [← upperPairs_map_eq]
    exact List.map_congr_left fun p _ => scaleBQFList_eq v p.1 p.2

private theorem P_getD_aff {I : Type} {X : I → Tree} {dim : I → ℕ} {vs : I → List AffForm} {k : I → ℕ}
    (hd : P X dim) (hsd : Small X dim) (hvs : P X vs) (hk : P X k) :
    P X (fun i => (vs i).getD (k i) (affZero (dim i))) :=
  ((hvs.get? hk).getD (P_affZero hd hsd)).congr fun _ => List.getD_eq_getElem?_getD.symm

private theorem P_scaleAQFList {I : Type} {X : I → Tree} {dim : I → ℕ} {vs : I → List AffForm} {k : I → ℕ}
    (hd : P X dim) (hsd : Small X dim) (hvs : P X vs) (hk : P X k) :
    P X (fun i => scaleAQFList (dim i) (vs i) (k i)) := by
  unfold scaleAQFList
  have hvsum := P_affFoldAdd hd hsd (P_affZero hd hsd) hvs
  have hvi := P_getD_aff hd hsd hvs hk
  exact P_quadSub hd hsd (P_quadScale hd hsd (P.const X 2) (P_affSqToQuad hd hsd hvi))
    (P_affMulToQuad hd hsd hvi hvsum)

private theorem P_scaleBQFList {I : Type} {X : I → Tree} {dim : I → ℕ} {vs : I → List AffForm} {a b : I → ℕ}
    (hd : P X dim) (hsd : Small X dim) (hvs : P X vs) (ha : P X a) (hb : P X b) :
    P X (fun i => scaleBQFList (dim i) (vs i) (a i) (b i)) := by
  unfold scaleBQFList
  exact (ha.nlt hb).ite
    (P_affMulToQuad hd hsd (P_getD_aff hd hsd hvs ha) (P_getD_aff hd hsd hvs hb))
    (P_quadZero hd hsd)

private theorem P_scaleDQFList {I : Type} {X : I → Tree} {dim s : I → ℕ} {vs : I → List AffForm}
    (hd : P X dim) (hsd : Small X dim) (hs : P X s) (hss : Small X s) (hvs : P X vs) :
    P X (fun i => scaleDQFList (dim i) (s i) (vs i)) := by
  unfold scaleDQFList
  have hA := (hs.range hss).map (f := fun i k => scaleAQFList (dim i) (vs i) k)
    fun {_ _ _} hσ _ _ hk => P_scaleAQFList (hd.pull hσ) (hsd.pull hσ) (hvs.pull hσ) hk
  have hB : P X (fun i => (List.range (s i)).flatMap fun a =>
      ((List.range (s i)).filter fun b => decide (a < b)).map fun b => scaleBQFList (dim i) (vs i) a b) := by
    refine (hs.range hss).flatMap fun {_ _ _} hσ a _ ha => ?_
    have hfil := ((hs.pull hσ).range (hss.pull hσ)).filter (p := fun u b => decide (a u < b)) fun {_ _ _} hτ _ _ hb => (ha.pull hτ).nlt hb
    exact hfil.map fun {_ _ _} hτ _ _ hb =>
      P_scaleBQFList (hd.pull (hσ.trans hτ)) (hsd.pull (hσ.trans hτ)) (hvs.pull (hσ.trans hτ)) (ha.pull hτ) hb
  exact P_quadAdd hd hsd (P_quadSum hd hsd hA) (P_quadSum hd hsd hB)

/-- List-based version of `groupUnitExpQFs` avoiding dependent `Fin` functions in `BinaryPT.P`. -/
def groupUnitExpQFsList (gd : GroupData) (s : ℕ)
    (ordVecsL : List (List AffForm)) (quotVecsL : List (ℕ × List AffForm)) : List QuadFormData :=
  let G := gd.toSpec
  let dim := G.dim
  let q_g := quadAdd dim
    (quadSum dim (ordVecsL.map fun v => quadSub dim (scaleDQFList dim s v) (quadConst dim 1)))
    (quadSum dim (quotVecsL.map fun q => quadScale dim ((q.1 : ℤ) ^ 2 - 1) (scaleDQFList dim s q.2)))
  let q_lam := quadConst dim (-(gd.σCodes.length : ℤ))
  let q_U := (List.range s).map fun i =>
    quadAdd dim
      (quadSum dim ((List.range gd.h₀).map fun μ =>
        let vi := (ordVecsL.getD μ []).getD i (affZero dim)
        quadAdd dim (affChoose2ToQuad dim vi) (affMulToQuad dim (G.coordAff μ) vi)))
      (quadSum dim ((List.range gd.σCodes.length).map fun ν =>
        let qv := quotVecsL.getD ν (1, [])
        let b : ℤ := (qv.1 : ℤ)
        let vi := qv.2.getD i (affZero dim)
        let (lA, _, kA) := G.coneTripleAff ν
        let argA := affAdd dim (affScale dim b lA) kA
        quadAdd dim
          (quadSub dim (affChoose2ToQuad dim (affScale dim b vi)) (affChoose2ToQuad dim vi))
          (affMulToQuad dim argA vi)))
  let q_Xrat := (List.range s).map fun i =>
    quadAdd dim
      (quadSum dim (ordVecsL.map fun v => scaleAQFList dim v i))
      (quadSum dim (quotVecsL.map fun q => quadScale dim ((q.1 : ℤ) ^ 2 - 1) (scaleAQFList dim q.2 i)))
  let q_Yrat := (List.range s).flatMap fun a =>
    ((List.range s).filter fun b => decide (a < b)).map fun b =>
      quadAdd dim
        (quadSum dim (ordVecsL.map fun v => scaleBQFList dim v a b))
        (quadSum dim (quotVecsL.map fun q => quadScale dim ((q.1 : ℤ) ^ 2 - 1) (scaleBQFList dim q.2 a b)))
  q_g :: q_lam :: (q_U ++ q_Xrat ++ q_Yrat)

lemma groupUnitExpQFsList_eq {s : ℕ} (gd : GroupData)
    (ordVecs : Fin gd.toSpec.h₀ → Fin s → AffForm)
    (quotVecs : Fin gd.toSpec.σ.length → ℕ × (Fin s → AffForm)) :
    groupUnitExpQFsList gd s
      (List.ofFn fun μ => List.ofFn (ordVecs μ))
      (List.ofFn fun ν => ((quotVecs ν).1, List.ofFn (quotVecs ν).2)) =
    groupUnitExpQFs gd.toSpec ordVecs quotVecs := by
  unfold groupUnitExpQFsList groupUnitExpQFs
  dsimp only
  have hσ_len : gd.toSpec.σ.length = gd.σCodes.length := List.length_map _
  have hh0 : gd.toSpec.h₀ = gd.h₀ := rfl
  congr 1
  · congr 1
    · congr 1; rw [List.ofFn_eq_map, List.map_map]
      exact List.map_congr_left fun μ _ => by simp only [Function.comp_def, scaleDQFList_eq]
    · congr 1; rw [List.ofFn_eq_map, List.map_map]
      exact List.map_congr_left fun ν _ => by simp only [Function.comp_def, scaleDQFList_eq]
  · congr 1
    · rw [hσ_len]
    · congr 1
      · congr 1
        · rw [← list_finRange_map_eq]
          refine List.map_congr_left fun i _ => ?_
          congr 1
          · congr 1; rw [← hh0, ← list_finRange_map_eq]
            refine List.map_congr_left fun μ _ => ?_
            have hget : ((List.ofFn fun μ => List.ofFn (ordVecs μ)).getD μ.val []).getD i.val (affZero gd.toSpec.dim) = ordVecs μ i := by
              have h1 : (List.ofFn fun μ => List.ofFn (ordVecs μ)).getD μ.val [] = List.ofFn (ordVecs μ) := by
                rw [List.getD_eq_getElem _ _ (by simp [μ.isLt]), List.getElem_ofFn]
              rw [h1, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
            rw [hget]
          · congr 1; rw [← hσ_len, ← list_finRange_map_eq]
            refine List.map_congr_left fun ν _ => ?_
            have hget1 : (List.ofFn fun ν => ((quotVecs ν).1, List.ofFn (quotVecs ν).2)).getD ν.val (1, []) =
                ((quotVecs ν).1, List.ofFn (quotVecs ν).2) := by
              rw [List.getD_eq_getElem _ _ (by simp [ν.isLt]), List.getElem_ofFn]
            have hget2 : (List.ofFn (quotVecs ν).2).getD i.val (affZero gd.toSpec.dim) = (quotVecs ν).2 i := by
              rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
            simp only [hget1, hget2]
        · rw [← list_finRange_map_eq]
          refine List.map_congr_left fun i _ => ?_
          congr 1
          · congr 1; rw [List.ofFn_eq_map, List.map_map]
            exact List.map_congr_left fun μ _ => by simp only [Function.comp_def, scaleAQFList_eq]
          · congr 1; rw [List.ofFn_eq_map, List.map_map]
            exact List.map_congr_left fun ν _ => by simp only [Function.comp_def, scaleAQFList_eq]
      · have hY_eq := upperPairs_map_eq s fun a b =>
          quadAdd gd.toSpec.dim
            (quadSum gd.toSpec.dim ((List.ofFn fun μ => List.ofFn (ordVecs μ)).map fun v => scaleBQFList gd.toSpec.dim v a b))
            (quadSum gd.toSpec.dim ((List.ofFn fun ν => ((quotVecs ν).1, List.ofFn (quotVecs ν).2)).map fun q =>
              quadScale gd.toSpec.dim ((q.1 : ℤ) ^ 2 - 1) (scaleBQFList gd.toSpec.dim q.2 a b)))
        rw [← hY_eq]
        refine List.map_congr_left fun p _ => ?_
        congr 1
        · congr 1; rw [List.ofFn_eq_map, List.map_map]
          exact List.map_congr_left fun μ _ => by simp only [Function.comp_def, scaleBQFList_eq]
        · congr 1; rw [List.ofFn_eq_map, List.map_map]
          exact List.map_congr_left fun ν _ => by simp only [Function.comp_def, scaleBQFList_eq]

set_option maxHeartbeats 600000 in
theorem P_groupUnitExpQFsList {I : Type} {X : I → Tree} {gd : I → GroupData} {s : I → ℕ}
    {ordVecsL : I → List (List AffForm)} {quotVecsL : I → List (ℕ × List AffForm)}
    (hgd : P X gd) (hs : P X s) (hss : Small X s)
    (hsh0 : Small X (fun i => (gd i).h₀))
    (hsdim : Small X (fun i => (gd i).toSpec.dim)) (hsg : Small X (fun i => (gd i).g))
    (hord : P X ordVecsL) (hquot : P X quotVecsL) :
    P X (fun i => groupUnitExpQFsList (gd i) (s i) (ordVecsL i) (quotVecsL i)) := by
  unfold groupUnitExpQFsList
  dsimp only
  have hdim := P_gd_dim hgd hsh0
  have hσ := P_gd_σCodes hgd
  have hq_g : P X (fun i => quadAdd (gd i).toSpec.dim
      (quadSum (gd i).toSpec.dim ((ordVecsL i).map fun v => quadSub (gd i).toSpec.dim (scaleDQFList (gd i).toSpec.dim (s i) v) (quadConst (gd i).toSpec.dim 1)))
      (quadSum (gd i).toSpec.dim ((quotVecsL i).map fun q => quadScale (gd i).toSpec.dim ((q.1 : ℤ) ^ 2 - 1) (scaleDQFList (gd i).toSpec.dim (s i) q.2)))) := by
    have h1 := hord.map (f := fun i v => quadSub (gd i).toSpec.dim (scaleDQFList (gd i).toSpec.dim (s i) v) (quadConst (gd i).toSpec.dim 1))
      fun {_ _ _} hτ _ _ hv =>
        P_quadSub (hdim.pull hτ) (hsdim.pull hτ) (P_scaleDQFList (hdim.pull hτ) (hsdim.pull hτ) (hs.pull hτ) (hss.pull hτ) hv)
          (P_quadConst (hdim.pull hτ) (hsdim.pull hτ) (P.const _ 1))
    have h2 := hquot.map (f := fun i q => quadScale (gd i).toSpec.dim ((q.1 : ℤ) ^ 2 - 1) (scaleDQFList (gd i).toSpec.dim (s i) q.2))
      fun {_ _ _} hτ _ _ hq =>
        let hb := hq.fst.intCast
        P_quadScale (hdim.pull hτ) (hsdim.pull hτ) ((hb.imul hb).congr (fun _ => (sq _).symm) |>.isub (P.const _ 1))
          (P_scaleDQFList (hdim.pull hτ) (hsdim.pull hτ) (hs.pull hτ) (hss.pull hτ) hq.snd)
    exact P_quadAdd hdim hsdim (P_quadSum hdim hsdim h1) (P_quadSum hdim hsdim h2)
  have hq_lam := P_quadConst hdim hsdim hσ.length.intCast.ineg
  have hq_U : P X (fun i => (List.range (s i)).map fun idx =>
      quadAdd (gd i).toSpec.dim
        (quadSum (gd i).toSpec.dim ((List.range (gd i).h₀).map fun μ =>
          let vi := ((ordVecsL i).getD μ []).getD idx (affZero (gd i).toSpec.dim)
          quadAdd (gd i).toSpec.dim (affChoose2ToQuad (gd i).toSpec.dim vi)
            (affMulToQuad (gd i).toSpec.dim ((gd i).toSpec.coordAff μ) vi)))
        (quadSum (gd i).toSpec.dim ((List.range (gd i).σCodes.length).map fun ν =>
          let qv := (quotVecsL i).getD ν (1, [])
          let b : ℤ := (qv.1 : ℤ)
          let vi := qv.2.getD idx (affZero (gd i).toSpec.dim)
          let (lA, _, kA) := (gd i).toSpec.coneTripleAff ν
          let argA := affAdd (gd i).toSpec.dim (affScale (gd i).toSpec.dim b lA) kA
          quadAdd (gd i).toSpec.dim
            (quadSub (gd i).toSpec.dim (affChoose2ToQuad (gd i).toSpec.dim (affScale (gd i).toSpec.dim b vi))
              (affChoose2ToQuad (gd i).toSpec.dim vi))
            (affMulToQuad (gd i).toSpec.dim argA vi)))) := by
    refine (hs.range hss).map fun {J Z τ} hτ idx _ hidx => ?_
    have hdim' := hdim.pull hτ; have hsdim' := hsdim.pull hτ
    have h1 := ((P_gd_h₀ (hgd.pull hτ)).range (hsh0.pull hτ)).map
      (f := fun u μ =>
        let vi := ((ordVecsL (τ u)).getD μ []).getD (idx u) (affZero (gd (τ u)).toSpec.dim)
        quadAdd (gd (τ u)).toSpec.dim (affChoose2ToQuad (gd (τ u)).toSpec.dim vi)
          (affMulToQuad (gd (τ u)).toSpec.dim ((gd (τ u)).toSpec.coordAff μ) vi))
      fun {_ _ ρ} hρ μ _ hμ => by
      have htr := hτ.trans hρ
      have hvs : P _ (fun w => (ordVecsL (τ (ρ w))).getD (μ w) []) :=
        (((hord.pull htr).get? hμ).getD (P.const _ [])).congr fun _ => List.getD_eq_getElem?_getD.symm
      have hvi := P_getD_aff (hdim.pull htr) (hsdim.pull htr) hvs (hidx.pull hρ)
      have hcA := P_gd_coordAff (hgd.pull htr) (hsh0.pull htr) (hsdim.pull htr) (hsg.pull htr) hμ
      exact P_quadAdd (hdim.pull htr) (hsdim.pull htr)
        (P_affChoose2ToQuad (hdim.pull htr) (hsdim.pull htr) hvi)
        (P_affMulToQuad (hdim.pull htr) (hsdim.pull htr) hcA hvi)
    have h2 := ((hσ.pull hτ).length.range (hσ.pull hτ).length_small).map
      (f := fun u ν =>
        let qv := (quotVecsL (τ u)).getD ν (1, [])
        let b : ℤ := (qv.1 : ℤ)
        let vi := qv.2.getD (idx u) (affZero (gd (τ u)).toSpec.dim)
        let (lA, _, kA) := (gd (τ u)).toSpec.coneTripleAff ν
        let argA := affAdd (gd (τ u)).toSpec.dim (affScale (gd (τ u)).toSpec.dim b lA) kA
        quadAdd (gd (τ u)).toSpec.dim
          (quadSub (gd (τ u)).toSpec.dim (affChoose2ToQuad (gd (τ u)).toSpec.dim (affScale (gd (τ u)).toSpec.dim b vi))
            (affChoose2ToQuad (gd (τ u)).toSpec.dim vi))
          (affMulToQuad (gd (τ u)).toSpec.dim argA vi))
      fun {_ _ ρ} hρ ν _ hν => by
      have htr := hτ.trans hρ
      have hqv : P _ (fun w => (quotVecsL (τ (ρ w))).getD (ν w) (1, [])) :=
        (((hquot.pull htr).get? hν).getD (P.const _ (1, []))).congr fun _ => List.getD_eq_getElem?_getD.symm
      have hb := hqv.fst.intCast
      have hvi := P_getD_aff (hdim.pull htr) (hsdim.pull htr) hqv.snd (hidx.pull hρ)
      have htri := P_gd_coneTripleAff (hgd.pull htr) (hsh0.pull htr) (hsdim.pull htr) (hsg.pull htr) hν
      have harg := P_affAdd (hdim.pull htr) (hsdim.pull htr)
        (P_affScale (hdim.pull htr) (hsdim.pull htr) hb htri.fst) htri.snd.snd
      exact P_quadAdd (hdim.pull htr) (hsdim.pull htr)
        (P_quadSub (hdim.pull htr) (hsdim.pull htr)
          (P_affChoose2ToQuad (hdim.pull htr) (hsdim.pull htr) (P_affScale (hdim.pull htr) (hsdim.pull htr) hb hvi))
          (P_affChoose2ToQuad (hdim.pull htr) (hsdim.pull htr) hvi))
        (P_affMulToQuad (hdim.pull htr) (hsdim.pull htr) harg hvi)
    exact P_quadAdd hdim' hsdim' (P_quadSum hdim' hsdim' h1) (P_quadSum hdim' hsdim' h2)
  have hq_X : P X (fun i => (List.range (s i)).map fun idx =>
      quadAdd (gd i).toSpec.dim
        (quadSum (gd i).toSpec.dim ((ordVecsL i).map fun v => scaleAQFList (gd i).toSpec.dim v idx))
        (quadSum (gd i).toSpec.dim ((quotVecsL i).map fun q => quadScale (gd i).toSpec.dim ((q.1 : ℤ) ^ 2 - 1) (scaleAQFList (gd i).toSpec.dim q.2 idx)))) := by
    refine (hs.range hss).map fun {J Z τ} hτ idx _ hidx => ?_
    have hdim' := hdim.pull hτ; have hsdim' := hsdim.pull hτ
    have h1 := (hord.pull hτ).map (f := fun u v => scaleAQFList (gd (τ u)).toSpec.dim v (idx u))
      fun {_ _ _} hρ _ _ hv =>
      P_scaleAQFList (hdim'.pull hρ) (hsdim'.pull hρ) hv (hidx.pull hρ)
    have h2 := (hquot.pull hτ).map
      (f := fun u q => quadScale (gd (τ u)).toSpec.dim ((q.1 : ℤ) ^ 2 - 1) (scaleAQFList (gd (τ u)).toSpec.dim q.2 (idx u)))
      fun {_ _ _} hρ _ _ hq =>
      let hb := hq.fst.intCast
      P_quadScale (hdim'.pull hρ) (hsdim'.pull hρ) ((hb.imul hb).congr (fun _ => (sq _).symm) |>.isub (P.const _ 1))
        (P_scaleAQFList (hdim'.pull hρ) (hsdim'.pull hρ) hq.snd (hidx.pull hρ))
    exact P_quadAdd hdim' hsdim' (P_quadSum hdim' hsdim' h1) (P_quadSum hdim' hsdim' h2)
  have hq_Y : P X (fun i => (List.range (s i)).flatMap fun a =>
      ((List.range (s i)).filter fun b => decide (a < b)).map fun b =>
        quadAdd (gd i).toSpec.dim
          (quadSum (gd i).toSpec.dim ((ordVecsL i).map fun v => scaleBQFList (gd i).toSpec.dim v a b))
          (quadSum (gd i).toSpec.dim ((quotVecsL i).map fun q => quadScale (gd i).toSpec.dim ((q.1 : ℤ) ^ 2 - 1) (scaleBQFList (gd i).toSpec.dim q.2 a b)))) := by
    refine (hs.range hss).flatMap fun {J Z τ} hτ a _ ha => ?_
    have hfil := ((hs.pull hτ).range (hss.pull hτ)).filter (p := fun u b => decide (a u < b)) fun {_ _ _} hρ _ _ hb => (ha.pull hρ).nlt hb
    refine hfil.map fun {K W ρ} hρ b _ hb => ?_
    have htr := hτ.trans hρ
    have hdim' := hdim.pull htr; have hsdim' := hsdim.pull htr
    have h1 := (hord.pull htr).map (f := fun u v => scaleBQFList (gd (τ (ρ u))).toSpec.dim v (a (ρ u)) (b u))
      fun {_ _ _} hη _ _ hv =>
      P_scaleBQFList (hdim'.pull hη) (hsdim'.pull hη) hv (ha.pull (hρ.trans hη)) (hb.pull hη)
    have h2 := (hquot.pull htr).map
      (f := fun u q => quadScale (gd (τ (ρ u))).toSpec.dim ((q.1 : ℤ) ^ 2 - 1) (scaleBQFList (gd (τ (ρ u))).toSpec.dim q.2 (a (ρ u)) (b u)))
      fun {_ _ _} hη _ _ hq =>
      let hbv := hq.fst.intCast
      P_quadScale (hdim'.pull hη) (hsdim'.pull hη) ((hbv.imul hbv).congr (fun _ => (sq _).symm) |>.isub (P.const _ 1))
        (P_scaleBQFList (hdim'.pull hη) (hsdim'.pull hη) hq.snd (ha.pull (hρ.trans hη)) (hb.pull hη))
    exact P_quadAdd hdim' hsdim' (P_quadSum hdim' hsdim' h1) (P_quadSum hdim' hsdim' h2)
  exact hq_g.cons (hq_lam.cons ((hq_U.append hq_X).append hq_Y))

/-- List-based `compensateAff` on `shList : List ℕ` and `vList : List AffForm` of length `s`. -/
private def compensateAffList (dim : ℕ) (shList : List ℕ) (vList : List AffForm) : List AffForm :=
  let s := vList.length
  let scaled := (List.range s).map fun k => affScale dim (shList.getD k 0 : ℤ) (vList.getD k (affZero dim))
  let sumTerm := scaled.foldl (affAdd dim) (affZero dim)
  (List.range s).map fun idx =>
    if idx = 0 then affSub dim (vList.getD 0 (affZero dim)) sumTerm
    else vList.getD idx (affZero dim)

private lemma compensateAffList_eq {dim s : ℕ} (sh : Fin s → ℕ) (v : Fin s → AffForm) :
    compensateAffList dim (List.ofFn sh) (List.ofFn v) = List.ofFn (compensateAff dim sh v) := by
  unfold compensateAffList compensateAff affSum
  rw [List.length_ofFn, ← list_finRange_map_eq]
  conv_rhs => rw [List.ofFn_eq_map]
  refine List.map_congr_left fun i _ => ?_
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    have hv0 : (List.ofFn v).getD 0 (affZero dim) = v i := by
      rw [List.getD_eq_getElem _ _ (by simp [show 0 < s by omega]), List.getElem_ofFn]
      exact congrArg v (Fin.ext h0.symm)
    rw [hv0]
    congr 1
    rw [← list_finRange_map_eq]
    refine congrArg (fun l => l.foldl (affAdd dim) (affZero dim)) (List.map_congr_left fun k _ => ?_)
    rw [List.getD_eq_getElem _ _ (by simp [k.isLt]), List.getElem_ofFn,
        List.getD_eq_getElem _ _ (by simp [k.isLt]), List.getElem_ofFn]
  · simp only [h0, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]

private theorem P_compensateAffList {I : Type} {X : I → Tree} {dim : I → ℕ}
    {shList : I → List ℕ} {vList : I → List AffForm}
    (hd : P X dim) (hsd : Small X dim) (hsh : P X shList) (hv : P X vList) :
    P X (fun i => compensateAffList (dim i) (shList i) (vList i)) := by
  unfold compensateAffList
  have hscaled := (hv.length.range hv.length_small).map
    (f := fun i k => affScale (dim i) ((shList i).getD k 0 : ℤ) ((vList i).getD k (affZero (dim i))))
    fun {_ _ _} hσ _ _ hk =>
      P_affScale (hd.pull hσ) (hsd.pull hσ) (P_getD_nat (hsh.pull hσ) hk (P.const _ 0)).intCast
        (P_getD_aff (hd.pull hσ) (hsd.pull hσ) (hv.pull hσ) hk)
  have hsum := P_affFoldAdd hd hsd (P_affZero hd hsd) hscaled
  refine (hv.length.range hv.length_small).map fun {_ _ _} hσ _ _ hidx => ?_
  have hd' := hd.pull hσ; have hsd' := hsd.pull hσ
  exact (hidx.eq (P.const _ 0)).ite
    (P_affSub hd' hsd' (P_getD_aff hd' hsd' (hv.pull hσ) (P.const _ 0)) (hsum.pull hσ))
    (P_getD_aff hd' hsd' (hv.pull hσ) hidx)

/-- Computable list version of `rawOrdVecAff` (for `c₀ = 1`). -/
private def rawOrdVecAffList (dim a d g B Y k₀ : ℕ) (center : ℤ) (isLog : Bool) (A_q : ℕ) : List AffForm :=
  let M₁ := e1Cols a d g
  let s := sphereCols a d g
  let α : List ℕ := (List.range d).map fun r => (A_q / Y ^ r) % Y
  let γ : List ℤ := (List.range (2 * a + 4)).map fun j =>
    let dig := (center.natAbs / B ^ j) % B
    if 0 ≤ center then (dig : ℤ) else -(dig : ℤ)
  (List.range s).map fun m =>
    if m < M₁ then
      let c0 : ℤ := if m = 0 then 1 else 0
      let sumTerm : ℤ := ((List.range d).map fun r =>
        ((List.range (2 * a + 4)).map fun j =>
          if g * r + j = m then (α.getD r 0 : ℤ) * γ.getD j 0 else 0).sum).sum
      let coeffs : List ℤ := (List.range dim).map fun i =>
        if i < k₀ then
          ((List.range d).map fun r => if g * r + i = m then (α.getD r 0 : ℤ) else 0).sum
        else 0
      ⟨c0 + sumTerm, coeffs⟩
    else
      let r := m - M₁
      let c : ℤ := if isLog then (if r < d then -((α.getD r 0 : ℤ)) else 0) else 0
      affConst dim c

private lemma rawOrdVecAffList_eq (dim a d g B Y k₀ : ℕ) (center : ℤ) (isLog : Bool) (A_q : ℕ) :
    rawOrdVecAffList dim a d g B Y k₀ center isLog A_q =
      List.ofFn (rawOrdVecAff dim a d g B Y k₀ center isLog A_q 1) := by
  have hsum_range : ∀ (m : ℕ) (f : ℕ → ℤ), ((List.range m).map f).sum = ∑ i : Fin m, f i.val := fun m f => by
    rw [Fin.sum_univ_def, ← list_finRange_map_eq]
  unfold rawOrdVecAffList rawOrdVecAff
  rw [List.ofFn_eq_map, ← list_finRange_map_eq]
  refine List.map_congr_left fun idx _ => ?_
  by_cases hlt : idx.val < e1Cols a d g
  · simp only [hlt, ↓reduceIte]
    congr 1
    · congr 1
      rw [hsum_range]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hsum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases heq : g * r.val + j.val = idx.val
      · simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range r.isLt, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
          baseNatDigits, signedBaseDigits]
      · simp only [heq, ↓reduceIte]
    · rw [List.ofFn_eq_map, ← list_finRange_map_eq]
      refine List.map_congr_left fun i _ => ?_
      by_cases hi : i.val < k₀
      · simp only [hi, ↓reduceIte]
        rw [hsum_range]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases heq : g * r.val + i.val = idx.val
        · simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range r.isLt, Option.map_some, Option.getD_some, baseNatDigits]
        · simp only [heq, ↓reduceIte]
      · simp [hi]
  · simp only [hlt, ↓reduceIte]
    congr 1
    cases isLog
    · simp
    · simp only [↓reduceIte]
      by_cases hr : idx.val - e1Cols a d g < d
      · simp [hr, List.getD_eq_getElem?_getD, baseNatDigits]
      · simp [hr]

/-- Computable list version of `rawQuotVecAff` for index `r : ℕ`. -/
private def rawQuotVecAffList (dim a d g B k₀ : ℕ) (center : ℤ) (isLog : Bool) (r : ℕ) : List AffForm :=
  let M₁ := e1Cols a d g
  let s := sphereCols a d g
  let γ : List ℤ := (List.range (2 * a + 4)).map fun j =>
    let dig := (center.natAbs / B ^ j) % B
    if 0 ≤ center then (dig : ℤ) else -(dig : ℤ)
  if r < d then
    (List.range s).map fun m =>
      if m < M₁ then
        let cPart : ℤ := ((List.range (2 * a + 4)).map fun j =>
          if g * r + j = m then γ.getD j 0 else 0).sum
        let coeffs : List ℤ := (List.range dim).map fun i =>
          if i < k₀ ∧ g * r + i = m then 1 else 0
        ⟨cPart, coeffs⟩
      else
        affConst dim (if isLog ∧ m - M₁ = r then -1 else 0)
  else
    List.replicate s (affZero dim)

private lemma rawQuotVecAffList_eq (dim a d g B k₀ : ℕ) (center : ℤ) (isLog : Bool) (r : ℕ) :
    rawQuotVecAffList dim a d g B k₀ center isLog r =
      List.ofFn (if hr : r < d then rawQuotVecAff dim a d g B k₀ center isLog ⟨r, hr⟩
                 else fun _ => affZero dim) := by
  have hsum_range : ∀ (m : ℕ) (f : ℕ → ℤ), ((List.range m).map f).sum = ∑ i : Fin m, f i.val := fun m f => by
    rw [Fin.sum_univ_def, ← list_finRange_map_eq]
  unfold rawQuotVecAffList
  by_cases hr : r < d
  · simp only [hr, ↓reduceIte, ↓reduceDIte]
    rw [List.ofFn_eq_map, ← list_finRange_map_eq]
    refine List.map_congr_left fun idx _ => ?_
    unfold rawQuotVecAff
    by_cases hlt : idx.val < e1Cols a d g
    · simp only [hlt, ↓reduceIte]
      congr 1
      · rw [hsum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases heq : g * r + j.val = idx.val
        · simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
            baseNatDigits, signedBaseDigits]
        · simp only [heq, ↓reduceIte]
      · rw [List.ofFn_eq_map, ← list_finRange_map_eq]
    · simp only [hlt, ↓reduceIte]
  · simp only [hr, ↓reduceIte, ↓reduceDIte]
    rw [List.ofFn_const]

private theorem P_rawOrdVecAffList {I : Type} {X : I → Tree}
    {dim a d g B Y k₀ A_q : I → ℕ} {center : I → ℤ} {isLog : I → Bool}
    (hdim : P X dim) (hsdim : Small X dim) (ha : P X a) (hsa : Small X a)
    (hd : P X d) (hsd : Small X d) (hg : P X g) (hB : P X B) (hY : P X Y)
    (hk0 : P X k₀) (hc : P X center) (hlog : P X isLog) (hAq : P X A_q)
    (hss : Small X (fun i => sphereCols (a i) (d i) (g i))) :
    P X (fun i => rawOrdVecAffList (dim i) (a i) (d i) (g i) (B i) (Y i) (k₀ i) (center i) (isLog i) (A_q i)) := by
  unfold rawOrdVecAffList
  have hM1 : P X (fun i => e1Cols (a i) (d i) (g i)) :=
    ((hg.nmul hd).nadd ((P.const X 2).nmul ha)).nadd (P.const X 5)
  have hs : P X (fun i => sphereCols (a i) (d i) (g i)) := hM1.nadd hd
  have h2a4 : P X (fun i => 2 * a i + 4) := ((P.const X 2).nmul ha).nadd (P.const X 4)
  have hs2a4 : Small X (fun i => 2 * a i + 4) := ((Small.const X 2).mul hsa).add (Small.const X 4)
  have hα : P X (fun i => (List.range (d i)).map fun r => (A_q i / (Y i) ^ r) % Y i) :=
    (hd.range hsd).map fun {_ _ _} hσ r hr_mem hr =>
      let hr_sm := (hsd.pull hσ).mono fun u => (List.mem_range.mp (hr_mem u)).le
      ((hAq.pull hσ).ndiv ((hY.pull hσ).npow hr hr_sm)).nmod (hY.pull hσ)
  have hγ : P X (fun i => (List.range (2 * a i + 4)).map fun j =>
      let dig := ((center i).natAbs / (B i) ^ j) % B i
      if 0 ≤ center i then (dig : ℤ) else -(dig : ℤ)) :=
    (h2a4.range hs2a4).map fun {_ _ _} hσ j hj_mem hj =>
      let hj_sm := (hs2a4.pull hσ).mono fun u => (List.mem_range.mp (hj_mem u)).le
      let hdig := (((hc.pull hσ).natAbs).ndiv ((hB.pull hσ).npow hj hj_sm)).nmod (hB.pull hσ)
      ((P.const _ (0 : ℤ)).ile (hc.pull hσ)).ite hdig.intCast hdig.intCast.ineg
  refine (hs.range hss).map fun {J Z σ} hσ m _ hm => ?_
  have hdim' := hdim.pull hσ; have hsdim' := hsdim.pull hσ
  have hlt := hm.nlt (hM1.pull hσ)
  have hbranchT : P Z (fun u =>
      let c0 : ℤ := if m u = 0 then 1 else 0
      let sumTerm : ℤ := ((List.range (d (σ u))).map fun r =>
        ((List.range (2 * a (σ u) + 4)).map fun j =>
          if g (σ u) * r + j = m u then
            (((List.range (d (σ u))).map fun r => (A_q (σ u) / Y (σ u) ^ r) % Y (σ u)).getD r 0 : ℤ) *
            ((List.range (2 * a (σ u) + 4)).map fun j =>
              if 0 ≤ center (σ u) then ((((center (σ u)).natAbs / B (σ u) ^ j) % B (σ u) : ℕ) : ℤ)
              else -((((center (σ u)).natAbs / B (σ u) ^ j) % B (σ u) : ℕ) : ℤ)).getD j 0
          else 0).sum).sum
      let coeffs : List ℤ := (List.range (dim (σ u))).map fun i =>
        if i < k₀ (σ u) then
          ((List.range (d (σ u))).map fun r =>
            if g (σ u) * r + i = m u then
              (((List.range (d (σ u))).map fun r => (A_q (σ u) / Y (σ u) ^ r) % Y (σ u)).getD r 0 : ℤ)
            else 0).sum
        else 0
      AffForm.mk (c0 + sumTerm) coeffs) := by
    have hc0 := (hm.eq (P.const Z 0)).ite (P.const Z (1 : ℤ)) (P.const Z (0 : ℤ))
    have hsum : P Z (fun u => ((List.range (d (σ u))).map fun r =>
        ((List.range (2 * a (σ u) + 4)).map fun j =>
          if g (σ u) * r + j = m u then
            (((List.range (d (σ u))).map fun r => (A_q (σ u) / Y (σ u) ^ r) % Y (σ u)).getD r 0 : ℤ) *
            ((List.range (2 * a (σ u) + 4)).map fun j =>
              if 0 ≤ center (σ u) then ((((center (σ u)).natAbs / B (σ u) ^ j) % B (σ u) : ℕ) : ℤ)
              else -((((center (σ u)).natAbs / B (σ u) ^ j) % B (σ u) : ℕ) : ℤ)).getD j 0
          else 0).sum).sum) := by
      refine ECSolve.Scalar.list_isum (((hd.pull hσ).range (hsd.pull hσ)).map fun {_ _ _} hτ _ _ hr => ?_)
      have hst := hσ.trans hτ
      refine ECSolve.Scalar.list_isum (((h2a4.pull hst).range (hs2a4.pull hst)).map fun {_ _ _} hρ _ _ hj => ?_)
      have hstr := hst.trans hρ
      have hcond := (((hg.pull hstr).nmul (hr.pull hρ)).nadd hj).eq (hm.pull (hτ.trans hρ))
      have hal := (P_getD_nat (hα.pull hstr) (hr.pull hρ) (P.const _ 0)).intCast
      have hga := P_getD_int (hγ.pull hstr) hj (P.const _ 0)
      exact hcond.ite (hal.imul hga) (P.const _ (0 : ℤ))
    have hcs : P Z (fun u => (List.range (dim (σ u))).map fun i =>
        if i < k₀ (σ u) then
          ((List.range (d (σ u))).map fun r =>
            if g (σ u) * r + i = m u then
              (((List.range (d (σ u))).map fun r => (A_q (σ u) / Y (σ u) ^ r) % Y (σ u)).getD r 0 : ℤ)
            else 0).sum
        else 0) := by
      refine (hdim'.range hsdim').map fun {K W τ} hτ i _ hi => ?_
      have hst := hσ.trans hτ
      have hinner : P W (fun v => ((List.range (d (σ (τ v)))).map fun r =>
          if g (σ (τ v)) * r + i v = m (τ v) then
            (((List.range (d (σ (τ v)))).map fun r => (A_q (σ (τ v)) / Y (σ (τ v)) ^ r) % Y (σ (τ v))).getD r 0 : ℤ)
          else 0).sum) :=
        ECSolve.Scalar.list_isum (((hd.pull hst).range (hsd.pull hst)).map fun {_ _ _} hρ _ _ hr =>
          ((((hg.pull (hst.trans hρ)).nmul hr).nadd (hi.pull hρ)).eq (hm.pull (hτ.trans hρ))).ite
            (P_getD_nat (hα.pull (hst.trans hρ)) hr (P.const _ 0)).intCast (P.const _ (0 : ℤ)))
      exact (hi.nlt (hk0.pull hst)).ite hinner (P.const W (0 : ℤ))
    exact P.mkAffForm (hc0.iadd hsum) hcs
  have hbranchF : P Z (fun u =>
      let r := m u - e1Cols (a (σ u)) (d (σ u)) (g (σ u))
      let c : ℤ := if isLog (σ u) then
        (if r < d (σ u) then -((((List.range (d (σ u))).map fun r => (A_q (σ u) / Y (σ u) ^ r) % Y (σ u)).getD r 0 : ℤ)) else 0)
      else 0
      affConst (dim (σ u)) c) := by
    have hr := hm.nsub (hM1.pull hσ)
    have hc_val := ((hlog.pull hσ).eq (P.const Z true)).ite
      ((hr.nlt (hd.pull hσ)).ite (P_getD_nat (hα.pull hσ) hr (P.const Z 0)).intCast.ineg (P.const Z (0 : ℤ)))
      (P.const Z (0 : ℤ))
    exact (P_affConst hdim' hsdim' hc_val).congr fun u => by cases isLog (σ u) <;> simp
  exact hlt.ite hbranchT hbranchF

private theorem P_rawQuotVecAffList {I : Type} {X : I → Tree}
    {dim a d g B k₀ r : I → ℕ} {center : I → ℤ} {isLog : I → Bool}
    (hdim : P X dim) (hsdim : Small X dim) (ha : P X a) (hsa : Small X a)
    (hd : P X d) (hg : P X g) (hB : P X B)
    (hk0 : P X k₀) (hc : P X center) (hlog : P X isLog) (hr : P X r)
    (hss : Small X (fun i => sphereCols (a i) (d i) (g i))) :
    P X (fun i => rawQuotVecAffList (dim i) (a i) (d i) (g i) (B i) (k₀ i) (center i) (isLog i) (r i)) := by
  unfold rawQuotVecAffList
  have hM1 : P X (fun i => e1Cols (a i) (d i) (g i)) :=
    ((hg.nmul hd).nadd ((P.const X 2).nmul ha)).nadd (P.const X 5)
  have hs : P X (fun i => sphereCols (a i) (d i) (g i)) := hM1.nadd hd
  have h2a4 : P X (fun i => 2 * a i + 4) := ((P.const X 2).nmul ha).nadd (P.const X 4)
  have hs2a4 : Small X (fun i => 2 * a i + 4) := ((Small.const X 2).mul hsa).add (Small.const X 4)
  have hγ : P X (fun i => (List.range (2 * a i + 4)).map fun j =>
      let dig := ((center i).natAbs / (B i) ^ j) % B i
      if 0 ≤ center i then (dig : ℤ) else -(dig : ℤ)) :=
    (h2a4.range hs2a4).map fun {_ _ _} hσ j hj_mem hj =>
      let hj_sm := (hs2a4.pull hσ).mono fun u => (List.mem_range.mp (hj_mem u)).le
      let hdig := (((hc.pull hσ).natAbs).ndiv ((hB.pull hσ).npow hj hj_sm)).nmod (hB.pull hσ)
      ((P.const _ (0 : ℤ)).ile (hc.pull hσ)).ite hdig.intCast hdig.intCast.ineg
  have hT : P X (fun i => (List.range (sphereCols (a i) (d i) (g i))).map fun m =>
      if m < e1Cols (a i) (d i) (g i) then
        let cPart : ℤ := ((List.range (2 * a i + 4)).map fun j =>
          if g i * r i + j = m then
            ((List.range (2 * a i + 4)).map fun j =>
              if 0 ≤ center i then ((((center i).natAbs / (B i) ^ j) % B i : ℕ) : ℤ)
              else -((((center i).natAbs / (B i) ^ j) % B i : ℕ) : ℤ)).getD j 0
          else 0).sum
        let coeffs : List ℤ := (List.range (dim i)).map fun idx =>
          if idx < k₀ i ∧ g i * r i + idx = m then 1 else 0
        AffForm.mk cPart coeffs
      else
        affConst (dim i) (if isLog i ∧ m - e1Cols (a i) (d i) (g i) = r i then -1 else 0)) := by
    refine (hs.range hss).map fun {J Z σ} hσ m _ hm => ?_
    have hdim' := hdim.pull hσ; have hsdim' := hsdim.pull hσ
    have hbT : P Z (fun u =>
        let cPart : ℤ := ((List.range (2 * a (σ u) + 4)).map fun j =>
          if g (σ u) * r (σ u) + j = m u then
            ((List.range (2 * a (σ u) + 4)).map fun j =>
              if 0 ≤ center (σ u) then ((((center (σ u)).natAbs / B (σ u) ^ j) % B (σ u) : ℕ) : ℤ)
              else -((((center (σ u)).natAbs / B (σ u) ^ j) % B (σ u) : ℕ) : ℤ)).getD j 0
          else 0).sum
        let coeffs : List ℤ := (List.range (dim (σ u))).map fun idx =>
          if idx < k₀ (σ u) ∧ g (σ u) * r (σ u) + idx = m u then 1 else 0
        AffForm.mk cPart coeffs) := by
      have hcP : P Z (fun u => ((List.range (2 * a (σ u) + 4)).map fun j =>
          if g (σ u) * r (σ u) + j = m u then
            ((List.range (2 * a (σ u) + 4)).map fun j =>
              if 0 ≤ center (σ u) then ((((center (σ u)).natAbs / B (σ u) ^ j) % B (σ u) : ℕ) : ℤ)
              else -((((center (σ u)).natAbs / B (σ u) ^ j) % B (σ u) : ℕ) : ℤ)).getD j 0
          else 0).sum) :=
        ECSolve.Scalar.list_isum (((h2a4.pull hσ).range (hs2a4.pull hσ)).map fun {_ _ _} hτ _ _ hj =>
          ((((hg.pull (hσ.trans hτ)).nmul (hr.pull (hσ.trans hτ))).nadd hj).eq (hm.pull hτ)).ite
            (P_getD_int (hγ.pull (hσ.trans hτ)) hj (P.const _ 0)) (P.const _ (0 : ℤ)))
      have hcs : P Z (fun u => (List.range (dim (σ u))).map fun idx =>
          if idx < k₀ (σ u) ∧ g (σ u) * r (σ u) + idx = m u then (1 : ℤ) else (0 : ℤ)) := by
        refine (hdim'.range hsdim').map fun {_ _ τ} hτ idx _ hidx => ?_
        refine ((hidx.nlt (hk0.pull (hσ.trans hτ))).ite
          (((((hg.pull (hσ.trans hτ)).nmul (hr.pull (hσ.trans hτ))).nadd hidx).eq (hm.pull hτ)).ite
            (P.const _ (1 : ℤ)) (P.const _ (0 : ℤ)))
          (P.const _ (0 : ℤ))).congr fun w => ?_
        by_cases h1 : idx w < k₀ (σ (τ w)) <;> simp [h1]
      exact P.mkAffForm hcP hcs
    have hbF : P Z (fun u =>
        affConst (dim (σ u)) (if isLog (σ u) ∧ m u - e1Cols (a (σ u)) (d (σ u)) (g (σ u)) = r (σ u) then -1 else 0)) := by
      refine (P_affConst hdim' hsdim'
        (((hlog.pull hσ).eq (P.const Z true)).ite
          (((hm.nsub (hM1.pull hσ)).eq (hr.pull hσ)).ite (P.const Z (-1 : ℤ)) (P.const Z (0 : ℤ)))
          (P.const Z (0 : ℤ)))).congr fun u => ?_
      cases isLog (σ u) <;> simp
    exact (hm.nlt (hM1.pull hσ)).ite hbT hbF
  exact (hr.nlt hd).ite hT (P_replicate hs hss (P_affZero hdim hsdim))

/-- Canonical `GroupData` for `(D, q, j, σIdx)`. -/
def buildGroupData (D : BigInput) (q : QueryArg) (j σIdx : ℕ) : GroupData :=
  let M := (Primary.projected D.val.val).2
  let n := ECIdentity.Rate.bits D.val.val.q
  let d := dComp n; let g := gComp n; let A := AComp n; let Y := YComp n
  let steps := oddSteps Y d 0 M
  let step := steps.getD j (1, 0)
  let c_j := step.1
  let h_j := step.2
  let rList := sphereRestList Y d M j
  let σCodes := decodeSectorCodes g (h_j + 1) σIdx
  { k₀ := q.2.1
    J_sh := q.2.2.2.toNat
    h₀ := 1 + 2 * rList.length
    h₁ := h_j + 1
    g := g
    A := A
    K_deg := outerKDeg n
    V_top := outerVTop n
    σCodes := σCodes
    b_cone := c_j :: List.replicate h_j Y }

/-- Canonical `GroupRunCtx` for `(D, q, j, σIdx)` (independent of `εIdx`). -/
noncomputable def buildGroupRunCtx (D : BigInput) (q : QueryArg) (j σIdx : ℕ) : GroupRunCtx :=
  let V := (Primary.projected D.val.val).1
  let M := (Primary.projected D.val.val).2
  let B_pres := V.presentation
  let n := ECIdentity.Rate.bits D.val.val.q
  let a := aComp n; let d := dComp n; let g := gComp n; let A := AComp n; let B := BComp n; let Y := YComp n
  let s := sphereCols a d g
  let K_deg := outerKDeg n
  let gd := buildGroupData D q j σIdx
  let G := gd.toSpec
  let dim := G.dim
  let activeCounts := (List.range (2 * g)).map fun t => (G.activeAtLevel t).length
  let dw := computeDwFactor A g activeCounts B_pres.p
  let e_w := dw.1
  let dInv := dw.2.2
  let M₀ := B_pres.p ^ (e_w + 1)
  let C_bd := G.boundC M₀
  let J₀ := (max C_bd 1) ^ 2 + 1
  let E_max := groupEMax G C_bd
  let univB := univBasisQF dim
  let N := 1 + E_max + 3 * K_deg * univB.length * J₀
  let b0 := mkBranchScalarInput D 0
  let gui : GroupUnitsInput := mkGroupUnitsInput b0
  let shList : List ℕ := List.ofFn (sphereShifts (bigChartInput D) a d g B Y)
  let steps := oddSteps Y d 0 M
  let step := steps.getD j (1, 0)
  let c_j := step.1
  let h_j := step.2
  let rList := sphereRestList Y d M j
  let vOrdL (idx : ℕ) : List AffForm :=
    compensateAffList dim shList
      (rawOrdVecAffList dim a d g B Y q.2.1 q.2.2.1 q.1 (oddChainEndpoints Y d M idx))
  let vTopL : List AffForm :=
    let v1 := vOrdL (j + 1); let v0 := vOrdL j
    (List.range s).map fun idx => affAdd dim (v1.getD idx (affZero dim)) (v0.getD idx (affZero dim))
  let ordVecsL : List (List AffForm) :=
    (List.range gd.h₀).map fun μ =>
      if μ = 0 then vTopL else vOrdL (rList.getD ((μ - 1) / 2) 0)
  let vQL (r : ℕ) : List AffForm :=
    compensateAffList dim shList (rawQuotVecAffList dim a d g B q.2.1 q.2.2.1 q.1 r)
  let quotVecsL : List (ℕ × List AffForm) :=
    (List.range gd.σCodes.length).map fun ν =>
      if ν = 0 then (c_j, vQL h_j) else (Y, vQL (ν - 1))
  let expCols := (groupUnitExpQFsList gd s ordVecsL quotVecsL).map (quadBasisCoeffs dim)
  let cEList := quadBasisCoeffs dim (groupTExpQF G)
  { p := B_pres.p
    e_w := e_w
    m := B_pres.degree
    fRem := fRemOfPres B_pres
    s := s
    K_deg := K_deg
    N := N
    dInv := dInv
    gd := gd
    gui := gui
    unitSlots := groupUnitSlotList s
    expCols := expCols
    cEList := cEList
    univBasis := univB
    pad := groupPadTree n }

lemma buildGroupData_toSpec_eq (D : BigInput) (q : QueryArg) {j : ℕ}
    (hj : j < (oddSteps (YComp (ECIdentity.Rate.bits D.val.val.q))
      (dComp (ECIdentity.Rate.bits D.val.val.q)) 0 (Primary.projected D.val.val).2).length)
    (σIdx : ℕ) :
    let n := ECIdentity.Rate.bits D.val.val.q
    let M := (Primary.projected D.val.val).2
    let h_j := ((oddSteps (YComp n) (dComp n) 0 M)[j]'hj).2
    (buildGroupData D q j σIdx).toSpec =
      sphereGroupSpec (dComp n) (gComp n) (AComp n) (YComp n) M q.2.1 q.2.2.2.toNat
        (outerKDeg n) (outerVTop n) ⟨j, hj⟩
        (List.ofFn (decodeSectorFn (gComp n) (h_j + 1) σIdx)) := by
  intro n M h_j
  unfold buildGroupData GroupData.toSpec sphereGroupSpec
  dsimp only
  rw [List.getD_eq_getElem _ _ hj]
  congr 1
  unfold decodeSectorCodes decodeSectorFn
  rw [List.map_ofFn]; rfl

private theorem P_outerKDeg {I : Type} {X : I → Tree} {D : I → BigInput}
    (hD : TraceCRT.BinaryPT.Sub X_big X D) :
    P X (fun i => outerKDeg (ECIdentity.Rate.bits (D i).val.val.q)) := by
  have ha := (P_X_pad_a.pull sub_X_big).pull hD
  have hd := (P_X_pad_d.pull sub_X_big).pull hD
  have hB := (P_X_pad_B.pull sub_X_big).pull hD
  have hY := (P_X_pad_Y.pull sub_X_big).pull hD
  have hs := (P_X_pad_s.pull sub_X_big).pull hD
  have hs_sm := (small_X_pad_s.pull sub_X_big).pull hD
  have hhw : P X (fun i => outerHW (ECIdentity.Rate.bits (D i).val.val.q)) := by
    have h1 := (P.const X 1).nadd (hs.nmul (((P.const X 6).nmul hs).nadd (P.const X 2)))
    have h2 := ((((P.const X 2).nmul ha).nadd (P.const X 4)).nmul hB).nadd (ha.nmul (ha.nmul hB))
    have h3 := ((P.const X 1).nadd ((hd.nmul hY).nmul h2)).nadd hY
    exact (((P.const X 2).nmul h1).nmul h3).nadd (P.const X 1)
  have hhc : P X (fun i => outerHC (ECIdentity.Rate.bits (D i).val.val.q)) := by
    have h1 := (P.const X 1).nadd (hs.nmul (((P.const X 6).nmul hs).nadd (P.const X 2)))
    have h2 := (hB.nadd (ha.nmul hB)).nadd (P.const X 1)
    exact (h1.nmul h2).nadd (P.const X 1)
  have he0_P : P X (fun i => outerE0 (ECIdentity.Rate.bits (D i).val.val.q)) := by
    have hY2 := (hY.nmul hY).nsub (P.const X 1)
    have hc1 := hhc.nadd (P.const X 1)
    have ht1 := ((P.const X 8).nmul (hc1.nmul hc1)).nmul ((hd.nadd (P.const X 1)).nmul hY2)
    have ht2 := ((P.const X 8).nmul (hhw.nmul hhw)).nmul (((P.const X 4).nmul hd).nadd (P.const X 1))
    exact (ht1.nadd ht2).congr fun i => by unfold outerE0; simp [sq]
  have hdd : P X (fun i => Sqrt12.ExplicitDenom.denomDegree (sphereCols (aComp (ECIdentity.Rate.bits (D i).val.val.q))
      (dComp (ECIdentity.Rate.bits (D i).val.val.q)) (gComp (ECIdentity.Rate.bits (D i).val.val.q)))) := by
    have h3m := (P.const X 3).npow (hs.nsub (P.const X 1)) (hs_sm.sub _)
    have h16 := (P.const X 16).npow (((P.const X 4).nmul hs).nadd (P.const X 7))
      (((Small.const X 4).mul hs_sm).add (Small.const X 7))
    exact (((P.const X 2).nmul h16).nmul ((P.const X 13).nmul h3m)).congr fun i => by
      unfold Sqrt12.ExplicitDenom.denomDegree ECSolve.Height.cap; rfl
  have hY2p1 := (hY.nmul hY).nadd (P.const X 1)
  exact (P_nmax hY2p1 ((hdd.nadd (P.const X 1)).nmul he0_P)).congr fun i => by
    unfold outerKDeg; simp [sq]

private theorem P_bsi_gui {I : Type} {X : I → Tree} {b : I → BranchScalarInput} (hb : P X b) :
    P X (fun i => mkGroupUnitsInput (b i)) :=
  (P.of_raw hb.raw.left.left.left |>.pair (P.of_raw hb.raw.left.left.right.right.left)).pair
    ((P.of_raw hb.raw.right.right.right.left.right.right.right.right).pair
      (P.of_raw hb.raw.right.right.right.right.left))

theorem P_outerVTop {I : Type} {X : I → Tree} {D : I → BigInput}
    (hD : TraceCRT.BinaryPT.Sub X_big X D) :
    P X (fun i => outerVTop (ECIdentity.Rate.bits (D i).val.val.q)) := by
  have hA := (P_X_pad_A.pull sub_X_big).pull hD
  have hd := (P_X_pad_d.pull sub_X_big).pull hD
  have hY := (P_X_pad_Y.pull sub_X_big).pull hD
  have hK := P_outerKDeg hD
  have hB : P X (fun i => (AComp (ECIdentity.Rate.bits (D i).val.val.q)) ^ 2 + 1) :=
    ((hA.nmul hA).congr fun _ => (sq _).symm).nadd (P.const X 1)
  have hY_eq : P X (fun i => ((AComp (ECIdentity.Rate.bits (D i).val.val.q)) ^ 2 + 1) ^
      gComp (ECIdentity.Rate.bits (D i).val.val.q)) := hY
  have hqK := (hK.ndiv (hY_eq.nmul hY_eq)).nadd (P.const X 1)
  have hnc := (P.const X 7).nmul hd
  have h4B := (P.const X 4).nmul hB
  have hHmax : P X (fun i => Sqrt12.ModularShell.shellCutoff (AComp (ECIdentity.Rate.bits (D i).val.val.q))
      (7 * dComp (ECIdentity.Rate.bits (D i).val.val.q))) :=
    (hnc.nmul ((h4B.nmul h4B).congr fun _ => (sq _).symm)).ndiv (P.const X 12)
  have ht1 := P_nmax ((((P.const X 2).nmul hqK).nadd ((P.const X 4).nmul (PTKit.P.nsqrt hqK))).nadd (P.const X 6)) hB
  have ht2 := (((P.const X 1).nadd hA).nmul (PTKit.P.nsqrt ((P.const X 2).nmul hHmax))).ndiv
    ((hA.nmul hA).congr fun _ => (sq _).symm)
  have hper := (ht1.nadd ht2).nadd (P.const X 4)
  exact (hnc.nmul ((hper.nmul hper).congr fun _ => (sq _).symm)).congr fun i => by
    unfold outerVTop sphereVTop; rfl

/-- `BinaryPT.P` computability of `computeDwFactor` with any `Small X` bound `B_ac` on active counts. -/
private theorem P_computeDwFactor_of_small {I : Type} {X : I → Tree} {A g p B_ac : I → ℕ}
    {activeCounts : I → List ℕ}
    (hA : P X A) (hsA : Small X A) (hg : P X g) (hsg : Small X g)
    (hac : P X activeCounts) (hsB : Small X B_ac)
    (hsac : ∀ i, ∀ c ∈ activeCounts i, c ≤ B_ac i)
    (hp : P X p) (hp_pos : ∀ i, 0 < p i) :
    P X (fun i => computeDwFactor (A i) (g i) (activeCounts i) (p i)) := by
  have h2g : P X (fun i => 2 * g i) := (P.const X 2).nmul hg
  have hs2g : Small X (fun i => 2 * g i) := (Small.const X 2).mul hsg
  have hdens : P X (fun i => (List.range (2 * g i)).map fun t =>
      (Sqrt12.ShellWeightPT.computeShellWeights (A i) ((activeCounts i).getD t 0)).1) := by
    refine (h2g.range hs2g).map fun {J Y σ} hσ t _ ht => ?_
    have hcnt : P Y (fun j => (activeCounts (σ j)).getD (t j) 0) :=
      ((hac.pull hσ).get? ht).getD (P.const Y 0) |>.congr fun _ => List.getD_eq_getElem?_getD.symm
    have hscnt : Small Y (fun j => (activeCounts (σ j)).getD (t j) 0) := by
      refine (hsB.pull hσ).mono fun j => ?_
      by_cases hlt : t j < (activeCounts (σ j)).length
      · rw [List.getD_eq_getElem _ _ hlt]; exact hsac (σ j) _ (List.getElem_mem hlt)
      · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hlt)]; omega
    exact (Sqrt12.ShellWeightPT.computeShellWeights_P (hA.pull hσ) (hsA.pull hσ) hcnt hscnt).fst
  have hDw : P X (fun i => ((List.range (2 * g i)).map fun t =>
      (Sqrt12.ShellWeightPT.computeShellWeights (A i) ((activeCounts i).getD t 0)).1).prod) := by
    refine hdens.foldl_of_step (P.const X 1) (f := fun _ a b => a * b)
      (by intro _ _ _ _ _ _ _ ha hb; exact ha.nmul hb) ?_ |>.congr fun i => by
        rw [List.prod_eq_foldl]
    obtain ⟨_, B, hB_run⟩ := hdens
    have hB : ∀ i, (encode ((List.range (2 * g i)).map fun t =>
        (Sqrt12.ShellWeightPT.computeShellWeights (A i) ((activeCounts i).getD t 0)).1)).width ≤ ((X i).width + 2) ^ B :=
      fun i => (hB_run i).out
    refine ⟨B + 2, fun i j _ => ?_⟩
    have hprod_sz : ∀ l : List ℕ, (l.foldl (· * ·) 1).size ≤ (l.map Nat.size).sum + 1 := by
      intro l; induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l a ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton]
        refine Nat.size_le.mpr ?_
        calc (l.foldl (· * ·) 1) * a
            < 2 ^ (l.foldl (· * ·) 1).size * 2 ^ a.size := Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)
          _ = 2 ^ ((l.foldl (· * ·) 1).size + a.size) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ ((l.map Nat.size).sum + 1 + a.size) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ ((l.map Nat.size).sum + a.size + 1) := by congr 1; omega
    have hsum_w : ∀ l : List ℕ, (l.map Nat.size).sum ≤ (encode l).width := by
      intro l; induction l with
      | nil => simp [encode]
      | cons a rest ih =>
        have hw : (encode (a :: rest)).width = (encode a).width + (encode rest).width + 1 := rfl
        rw [List.map_cons, List.sum_cons, hw, width_encode_nat]; omega
    have htake_w : ∀ (l : List ℕ) (k : ℕ), ((l.take k).map Nat.size).sum ≤ (l.map Nat.size).sum := by
      intro l k
      conv_rhs => rw [← List.take_append_drop k l, List.map_append, List.sum_append]
      omega
    rw [width_encode_nat]
    set l := (List.range (2 * g i)).map fun t => (Sqrt12.ShellWeightPT.computeShellWeights (A i) ((activeCounts i).getD t 0)).1
    have h1 := (hprod_sz (l.take j)).trans (Nat.add_le_add_right ((htake_w l j).trans (hsum_w l)) 1)
    have hBi : (encode l).width ≤ ((X i).width + 2) ^ B := hB i
    have hge1 : 1 ≤ ((X i).width + 2) ^ B := Nat.one_le_pow _ _ (by omega)
    have hpow_step : ((X i).width + 2) ^ B + 2 ≤ ((X i).width + 2) ^ (B + 2) := by
      rw [pow_add]
      have h4 : 4 ≤ ((X i).width + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ (X i).width + 2) 2
      have hmul : ((X i).width + 2) ^ B * 4 ≤ ((X i).width + 2) ^ B * ((X i).width + 2) ^ 2 :=
        Nat.mul_le_mul_left _ h4
      omega
    exact (Nat.add_le_add_right h1 1).trans (by omega)
  have hst := P_stripFactor hp hDw
  have hdInv := P_powModBin hp hp_pos hst.snd (hp.nsub (P.const X 2))
  exact hst.fst.pair (hst.snd.pair hdInv)

private theorem P_groupEMax {I : Type} {X : I → Tree} {gd : I → GroupData} {C : I → ℕ}
    (hgd : P X gd) (hsg : Small X (fun i => (gd i).g)) (hC : P X C) :
    P X (fun i => groupEMax (gd i).toSpec (C i)) := by
  have hg := P_gd_g hgd
  have hA := P_gd_A hgd
  have hB : P X (fun i => (gd i).toSpec.B) :=
    ((hA.nmul hA).congr fun _ => (sq _).symm).nadd (P.const X 1)
  have hY : P X (fun i => (gd i).toSpec.B ^ (gd i).g) := hB.npow hg hsg
  have hMc : P X (fun i => ((gd i).g + 2) * ((gd i).A + 2) * (C i + 2) * (2 * (gd i).g + 3)) :=
    (((hg.nadd (P.const X 2)).nmul (hA.nadd (P.const X 2))).nmul (hC.nadd (P.const X 2))).nmul
      (((P.const X 2).nmul hg).nadd (P.const X 3))
  have hbase := (hMc.nmul hY).nadd (P.const X 2)
  have hpref := ((P_gd_h₀ hgd).nadd ((P.const X 4).nmul (P_gd_σCodes hgd).length)).nadd (P.const X 1)
  exact (hpref.nmul ((hbase.nmul hbase).congr fun _ => (sq _).symm)).congr fun i => by
    unfold groupEMax GroupData.toSpec; simp [List.length_map]

private lemma buildGroupData_spec_bounds (q : QueryInput) {j σIdx : ℕ}
    (hj : j < (oddSteps (YComp (ECIdentity.Rate.bits q.val.1.val.val.q))
      (dComp (ECIdentity.Rate.bits q.val.1.val.val.q)) 0
      (Primary.projected q.val.1.val.val).2).length) :
    let G := (buildGroupData q.val.1 q.val.2 j σIdx).toSpec
    let n := ECIdentity.Rate.bits q.val.1.val.val.q
    G.h₀ ≤ 4 * SqrtTwelveRate.d n ∧ G.σ.length ≤ SqrtTwelveRate.d n ∧
    G.numCoords ≤ 7 * SqrtTwelveRate.d n ∧ (G.dim : ℝ) ≤ 120 * √(n : ℝ) ∧
    sphereVTop G.A G.g G.K_deg G.numCoords ≤ G.V_top := by
  intro G n
  set M := (Primary.projected q.val.1.val.val).2
  have hn900 := (outerQ0_spec q.val.1.val.property).2.1
  have hn1 : 1 < n := by omega
  have hn4 : 4 ≤ n := by omega
  have hG_eq : G = sphereGroupSpec (dComp n) (gComp n) (AComp n) (YComp n) M
      q.val.2.2.1 q.val.2.2.2.2.toNat (outerKDeg n) (outerVTop n) ⟨j, hj⟩
      (List.ofFn (decodeSectorFn (gComp n) (((oddSteps (YComp n) (dComp n) 0 M)[j]'hj).2 + 1) σIdx)) :=
    buildGroupData_toSpec_eq q.val.1 q.val.2 hj σIdx
  have hgen : ∀ (d' g' A' Y' : ℕ) (hde : d' = SqrtTwelveRate.d n) (hge : g' = SqrtTwelveRate.g n)
      (hAe : A' = SqrtTwelveRate.A n) (hYe : Y' = SqrtTwelveRate.Y n)
      (hj' : j < (oddSteps Y' d' 0 M).length),
      let G' := sphereGroupSpec d' g' A' Y' M q.val.2.2.1 q.val.2.2.2.2.toNat (outerKDeg n) (outerVTop n)
        ⟨j, hj'⟩ (List.ofFn (decodeSectorFn g' (((oddSteps Y' d' 0 M)[j]'hj').2 + 1) σIdx))
      G'.h₀ ≤ 4 * SqrtTwelveRate.d n ∧ G'.σ.length ≤ SqrtTwelveRate.d n ∧
      G'.numCoords ≤ 7 * SqrtTwelveRate.d n ∧ (G'.dim : ℝ) ≤ 120 * √(n : ℝ) ∧
      sphereVTop G'.A G'.g G'.K_deg G'.numCoords ≤ G'.V_top := by
    intro d' g' A' Y' hde hge hAe hYe hj'
    subst hde; subst hge; subst hAe; subst hYe
    exact sphereGroupSpec_bounds hn4 (aComp_eq n ▸ q.property.1) ⟨j, hj'⟩ _
  rw [hG_eq]
  exact hgen (dComp n) (gComp n) (AComp n) (YComp n)
    (dComp_eq hn1) (gComp_eq hn1) (AComp_eq hn1) (YComp_eq hn1) hj

private lemma comp_rate_bounds {n : ℕ} (hn900 : 900 ≤ n) :
    dComp n ≤ n ∧ aComp n ≤ n ∧ gComp n ≤ n ∧
    (AComp n : ℝ) ≤ overhead 3 n ∧ 1 < YComp n := by
  have hn1 : 1 < n := by omega
  have hn4 : 4 ≤ n := by omega
  have hsq : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
  have hsqn : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dComp_eq hn1]
    have h1 := d_le_four_sqrt hn4
    exact_mod_cast (show (SqrtTwelveRate.d n : ℝ) ≤ (n : ℝ) by nlinarith)
  · rw [aComp_eq]
    have h1 := a_le_two_sqrt hn1
    exact_mod_cast (show (SqrtTwelveRate.a n : ℝ) ≤ (n : ℝ) by nlinarith)
  · rw [gComp_eq hn1]
    have h1 := Sqrt12.NodeEval.g_le_sqrt_log hn4
    have hcl : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have h2 : √(Nat.clog 2 n : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hcl)
    exact_mod_cast (show (SqrtTwelveRate.g n : ℝ) ≤ (n : ℝ) by nlinarith)
  · rw [AComp_eq hn1]
    have hB := B_le_overhead_three hn4
    have hAB : SqrtTwelveRate.A n ≤ SqrtTwelveRate.B n := by
      unfold SqrtTwelveRate.B
      exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_succ _)
    exact (by exact_mod_cast hAB : (SqrtTwelveRate.A n : ℝ) ≤ (SqrtTwelveRate.B n : ℝ)).trans hB
  · rw [YComp_eq hn1]; unfold SqrtTwelveRate.Y
    have hB5 := B_ge_five hn1
    have hg1 : 1 ≤ SqrtTwelveRate.g n := by
      unfold SqrtTwelveRate.g
      have ha1 := a_ge_one hn1; have hd1 := tuning.dim_pos hn1
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) _)

private lemma buildGroupData_h0_le (q : QueryInput) {j σIdx : ℕ}
    (hj : j < (oddSteps (YComp (ECIdentity.Rate.bits q.val.1.val.val.q))
      (dComp (ECIdentity.Rate.bits q.val.1.val.val.q)) 0
      (Primary.projected q.val.1.val.val).2).length) :
    (buildGroupData q.val.1 q.val.2 j σIdx).h₀ ≤ 4 * dComp (ECIdentity.Rate.bits q.val.1.val.val.q) := by
  have hn900 := (outerQ0_spec q.val.1.val.property).2.1
  rw [dComp_eq (by omega)]
  exact (buildGroupData_spec_bounds q hj (σIdx := σIdx)).1

private lemma buildGroupData_dim_le (q : QueryInput) {j σIdx : ℕ}
    (hj : j < (oddSteps (YComp (ECIdentity.Rate.bits q.val.1.val.val.q))
      (dComp (ECIdentity.Rate.bits q.val.1.val.val.q)) 0
      (Primary.projected q.val.1.val.val).2).length) :
    (buildGroupData q.val.1 q.val.2 j σIdx).toSpec.dim ≤ 120 * ECIdentity.Rate.bits q.val.1.val.val.q := by
  set n := ECIdentity.Rate.bits q.val.1.val.val.q
  have hn900 : 900 ≤ n := (outerQ0_spec q.val.1.val.property).2.1
  have h1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hsq : √(n : ℝ) ≤ (n : ℝ) := by
    have hmul : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    nlinarith
  have hdim := (buildGroupData_spec_bounds q hj (σIdx := σIdx)).2.2.2.1
  exact_mod_cast (show ((buildGroupData q.val.1 q.val.2 j σIdx).toSpec.dim : ℝ) ≤ ((120 * n : ℕ) : ℝ) by
    push_cast; linarith)

private lemma int_natAbs_eq_toNat {z : ℤ} (hz : 0 ≤ z) : z.natAbs = z.toNat := by omega

set_option maxHeartbeats 600000 in
private theorem P_buildGroupData_part {I : Type} {X : I → Tree} {q : I → QueryInput} {j σIdx : I → ℕ}
    (hq : TraceCRT.BinaryPT.Sub X_query X q) (hj : P X j) (hσ : P X σIdx)
    (hj_lt : ∀ i, j i < (oddSteps (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
      (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) 0
      (Primary.projected (q i).val.1.val.val).2).length) :
    P X (fun i => buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)) ∧
    Small X (fun i => dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) ∧
    Small X (fun i => aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) ∧
    Small X (fun i => gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) ∧
    Small X (fun i => AComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) ∧
    Small X (fun i => (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).h₀) ∧
    Small X (fun i => (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec.dim) ∧
    (∀ i, 1 < YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) := by
  have hD : TraceCRT.BinaryPT.Sub X_big X (fun i => (q i).val.1) := sub_X_big_of_query.pull hq
  have harg := P_X_query_arg.pull hq
  have hk0 := harg.snd.fst
  have hHsh := harg.snd.snd.snd
  have hM := ((P_X_pad_projected.pull sub_X_big).pull hD).snd
  have hd := (P_X_pad_d.pull sub_X_big).pull hD
  have hg := (P_X_pad_g.pull sub_X_big).pull hD
  have hA := (P_X_pad_A.pull sub_X_big).pull hD
  have hY := (P_X_pad_Y.pull sub_X_big).pull hD
  have hsm_bits := (small_X_pad_bits.pull sub_X_big).pull hD
  have hsd : Small X (fun i => dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) :=
    hsm_bits.mono fun i => (comp_rate_bounds (outerQ0_spec (q i).val.1.val.property).2.1).1
  have hsa : Small X (fun i => aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) :=
    hsm_bits.mono fun i => (comp_rate_bounds (outerQ0_spec (q i).val.1.val.property).2.1).2.1
  have hsg : Small X (fun i => gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) :=
    hsm_bits.mono fun i => (comp_rate_bounds (outerQ0_spec (q i).val.1.val.property).2.1).2.2.1
  have hsA : Small X (fun i => AComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) :=
    (small_X_query (f := fun q0 => AComp (ECIdentity.Rate.bits q0.val.1.val.val.q)) (C := 3) (by norm_num) fun q0 =>
      (comp_rate_bounds (outerQ0_spec q0.val.1.val.property).2.1).2.2.2.1).pull hq
  have hY1 : ∀ i, 1 < YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q) := fun i =>
    (comp_rate_bounds (outerQ0_spec (q i).val.1.val.property).2.1).2.2.2.2
  have hKdeg := P_outerKDeg hD
  have hVtop := P_outerVTop hD
  have hsteps := P_oddSteps hY hd hsd hM
  have hstep : P X (fun i => (oddSteps (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
      (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) 0
      (Primary.projected (q i).val.1.val.val).2).getD (j i) (1, 0)) :=
    ((hsteps.get? hj).getD (P.const X (1, 0))).congr fun _ => List.getD_eq_getElem?_getD.symm
  have hcj := hstep.fst; have hhj := hstep.snd
  have hshj : Small X (fun i => ((oddSteps (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
      (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) 0
      (Primary.projected (q i).val.1.val.val).2).getD (j i) (1, 0)).2) :=
    hsd.mono fun i => by
      rw [List.getD_eq_getElem _ _ (hj_lt i)]
      simpa only [zero_add] using (oddSteps_props (hY1 i) _ 0 _ (List.getElem_mem (hj_lt i))).2.2.2.2.le
  have hrList := P_sphereRestList hY hd hsd hM hj
  have hσCodes := P_decodeSectorCodes hg (hhj.nadd (P.const X 1)) hshj.succ hσ
  have hbCone := hcj.cons (P_replicate hhj hshj hY)
  have hJsh : P X (fun i => (q i).val.2.2.2.2.toNat) :=
    hHsh.natAbs.congr fun i => int_natAbs_eq_toNat (q i).property.2.1
  have hgd : P X (fun i => buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)) :=
    (P_mkGroupData hk0 hJsh ((P.const X 1).nadd ((P.const X 2).nmul hrList.length))
      (hhj.nadd (P.const X 1)) hg hA hKdeg hVtop hσCodes hbCone).congr fun i => by
        unfold buildGroupData; dsimp only
  have hsh0 : Small X (fun i => (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).h₀) :=
    ((Small.const X 4).mul hsd).mono fun i => buildGroupData_h0_le (q i) (hj_lt i)
  have hsdim : Small X (fun i => (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec.dim) :=
    ((Small.const X 120).mul hsm_bits).mono fun i => buildGroupData_dim_le (q i) (hj_lt i)
  exact ⟨hgd, hsd, hsa, hsg, hsA, hsh0, hsdim, hY1⟩

set_option maxHeartbeats 600000 in
private theorem P_buildGroupRunCtx_dw_N {I : Type} {X : I → Tree} {q : I → QueryInput} {j σIdx : I → ℕ}
    (hq : TraceCRT.BinaryPT.Sub X_query X q)
    (hj_lt : ∀ i, j i < (oddSteps (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
      (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) 0
      (Primary.projected (q i).val.1.val.val).2).length)
    (hgd : P X (fun i => buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)))
    (hsa : Small X (fun i => aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)))
    (hsg : Small X (fun i => gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)))
    (hsA : Small X (fun i => AComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)))
    (hsh0 : Small X (fun i => (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).h₀))
    (hsdim : Small X (fun i => (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec.dim)) :
    P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).e_w) ∧
    P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).dInv) ∧
    P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).N) ∧
    P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).univBasis) := by
  have hD : TraceCRT.BinaryPT.Sub X_big X (fun i => (q i).val.1) := sub_X_big_of_query.pull hq
  have hV := ((P_X_pad_projected.pull sub_X_big).pull hD).fst
  have hp := InputBits.prime (InputBits.presentation hV)
  have hg := (P_X_pad_g.pull sub_X_big).pull hD
  have hA := (P_X_pad_A.pull sub_X_big).pull hD
  have hKdeg := P_outerKDeg hD
  have hdim := P_gd_dim hgd hsh0
  have hcoords := P_gd_coords hgd hsh0
  have hnc := P_gd_numCoords hgd hsh0
  have hsnc : Small X (fun i => (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec.numCoords) :=
    hcoords.length_small
  have hactCounts : P X (fun i => (List.range (2 * gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))).map fun t =>
      ((buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec.activeAtLevel t).length) := by
    refine (((P.const X 2).nmul hg).range ((Small.const X 2).mul hsg)).map fun {_ _ _} hτ _ _ ht => ?_
    unfold GroupSpec.activeAtLevel
    refine (((hnc.pull hτ).range (hsnc.pull hτ)).filter fun {_ _ _} hρ _ _ hc => ?_).length
    exact ((hcoords.pull (hτ.trans hρ)).get? hc).optionCases
      (fun _ hn => (P.const _ false).congr fun u => by simp [hn u])
      (fun {_ _ _} hη {_} hinfo_eq hinfo =>
        ((ht.pull (hρ.trans hη)).nlt (P_ci_levels hinfo)).congr fun u => by simp [hinfo_eq u])
  have hdw := P_computeDwFactor_of_small hA hsA hg hsg hactCounts hsnc
    (fun i c hc => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
      unfold GroupSpec.activeAtLevel
      exact (List.length_filter_le _ _).trans (by rw [List.length_range]))
    hp (fun i => (Primary.projected (q i).val.1.val.val).1.presentation.prime_p.pos)
  have he_w := hdw.fst
  have hdInv := hdw.snd.snd
  have hsew : Small X (fun i => (computeDwFactor (AComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
      (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
      ((List.range (2 * gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))).map fun t =>
        ((buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec.activeAtLevel t).length)
      (Primary.projected (q i).val.1.val.val).1.presentation.p).1) := by
    have hpl_le : ∀ i, padLenOv (ECIdentity.Rate.bits (q i).val.1.val.val.q) ≤ (X_query (q i)).width :=
      fun i => padLenOv_le_X_query_width (q i)
    obtain ⟨_, k_sub, hk_sub⟩ := hq
    refine ⟨50 * k_sub + 50, fun i => ?_⟩
    have hspec := outerQ0_spec (q i).val.1.val.property
    have hn900 := hspec.2.1
    haveI : Fact (Primary.projected (q i).val.1.val.val).1.presentation.p.Prime :=
      ⟨(Primary.projected (q i).val.1.val.val).1.presentation.prime_p⟩
    have hnc15 : (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec.numCoords ≤
        15 * SqrtTwelveRate.d (ECIdentity.Rate.bits (q i).val.1.val.val.q) :=
      (buildGroupData_spec_bounds (q i) (hj_lt i) (σIdx := σIdx i)).2.2.1.trans (Nat.mul_le_mul_right _ (by decide))
    have hdw_sp := computeDwFactor_spec (n := ECIdentity.Rate.bits (q i).val.1.val.val.q)
      (p := (Primary.projected (q i).val.1.val.val).1.presentation.p) (by omega)
      (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec
      (gComp_eq (by omega)) (AComp_eq (by omega)) hnc15
    set ew : ℕ := (computeDwFactor (AComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
      (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
      ((List.range (2 * gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))).map fun t =>
        ((buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec.activeAtLevel t).length)
      (Primary.projected (q i).val.1.val.val).1.presentation.p).1
    have h1 : (ew : ℝ) ≤ (padLenOv (ECIdentity.Rate.bits (q i).val.1.val.val.q) : ℝ) ^ 50 := by
      have h2 := overhead_le_padLenOv_pow (C := 50) (by norm_num) (ECIdentity.Rate.bits (q i).val.1.val.val.q)
      have hceil : Nat.ceil (50 : ℝ) = 50 := by norm_num
      rw [hceil] at h2
      exact hdw_sp.2.2.2.trans h2
    have hnat : ew ≤ (padLenOv (ECIdentity.Rate.bits (q i).val.1.val.val.q)) ^ 50 := by
      exact_mod_cast h1
    have hsub_w : (X_query (q i)).width ≤ ((X i).width + 2) ^ k_sub := (hk_sub i).out
    calc ew
        ≤ (padLenOv (ECIdentity.Rate.bits (q i).val.1.val.val.q)) ^ 50 := hnat
      _ ≤ (X_query (q i)).width ^ 50 := Nat.pow_le_pow_left (hpl_le i) 50
      _ ≤ (((X i).width + 2) ^ k_sub) ^ 50 := Nat.pow_le_pow_left hsub_w 50
      _ = ((X i).width + 2) ^ (50 * k_sub) := by rw [← pow_mul, mul_comm]
      _ ≤ ((X i).width + 2) ^ (50 * k_sub + 50) := Nat.pow_le_pow_right (by omega) (by omega)
  have hM₀ := hp.npow (he_w.nadd (P.const X 1)) hsew.succ
  have hsk0 : Small X (fun i => (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).k₀) :=
    hsa.mono fun i => (q i).property.1
  have hsJ : Small X (fun i => (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).J_sh) :=
    (small_X_query (f := fun q0 => q0.val.2.2.2.2.toNat) (C := 10) (by norm_num) fun q0 => by
      dsimp only
      set n0 := ECIdentity.Rate.bits q0.val.1.val.val.q
      have hn900 : 900 ≤ n0 := (outerQ0_spec q0.val.1.val.property).2.1
      have h0 := q0.property.2.1; have h1 := q0.property.2.2.1
      have hH_le : q0.val.2.2.2.2.toNat ≤ aComp n0 * (BComp n0) ^ 2 := by
        unfold ECIdentity.Shell.budget at h1
        have hhalf : ((BComp n0 : ℤ) - 1) / 2 ≤ (BComp n0 : ℤ) := by omega
        have hsq := pow_le_pow_left₀ (show 0 ≤ ((BComp n0 : ℤ) - 1) / 2 by
          rw [BComp_eq (by omega)]; have := B_ge_five (by omega : 1 < n0); omega) hhalf 2
        have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℤ) (aComp n0))
        have hcast : (q0.val.2.2.2.2.toNat : ℤ) ≤ ((aComp n0 * (BComp n0) ^ 2 : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg h0]; push_cast; linarith
        exact Int.ofNat_le.mp hcast
      rw [aComp_eq, BComp_eq (by omega)] at hH_le
      have ha_r := a_le_two_sqrt (by omega : 1 < n0)
      have hB_r := B_le_overhead_three (by omega : 4 ≤ n0)
      have hsq := sqrt_le_overhead_two (by omega : 4 ≤ n0)
      have h2_ov : (2 : ℝ) ≤ overhead 1 n0 := two_le_overhead le_rfl (by omega)
      have hB2 : (SqrtTwelveRate.B n0 : ℝ) ^ 2 ≤ overhead 6 n0 := by
        calc _ ≤ (overhead 3 n0) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_r 2
          _ = overhead 6 n0 := by rw [overhead_pow]; norm_num
      have h2a : (SqrtTwelveRate.a n0 : ℝ) ≤ overhead 3 n0 := by
        calc _ ≤ 2 * √(n0 : ℝ) := ha_r
          _ ≤ overhead 1 n0 * overhead 2 n0 := mul_le_mul h2_ov hsq (Real.sqrt_nonneg _) (overhead_pos _ _).le
          _ = overhead 3 n0 := by rw [overhead_mul]; norm_num
      exact ((by exact_mod_cast hH_le : (q0.val.2.2.2.2.toNat : ℝ) ≤ _).trans
        ((mul_le_mul h2a hB2 (sq_nonneg _) (overhead_pos _ _).le).trans_eq (overhead_mul 3 6 n0))).trans
          (overhead_mono (by norm_num))).pull hq
  have hsV : Small X (fun i => (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).V_top) :=
    (small_X_query (f := fun q0 => outerVTop (ECIdentity.Rate.bits q0.val.1.val.val.q)) (C := 830) (by norm_num) fun q0 => by
      dsimp only
      have hn900 := (outerQ0_spec q0.val.1.val.property).2.1
      have h1 := outerVTop_le_overhead (by omega : 4 ≤ ECIdentity.Rate.bits q0.val.1.val.val.q)
      push_cast at h1; linarith).pull hq
  have hqt := P_gd_quadTables hgd hM₀ hsk0 hsh0 hsdim hsg hsA hsJ hsV
  have hmaxC := P_gd_maxCutoffPlusOne hqt
  have hC := P_gd_boundC hgd hmaxC
  have hC1 := P_nmax hC (P.const X 1)
  have hJ0 := ((hC1.nmul hC1).congr fun _ => (sq _).symm).nadd (P.const X 1)
  have hEmax := P_groupEMax hgd hsg hC
  have huniv := P_univBasisQF hdim hsdim
  have hN := ((P.const X 1).nadd hEmax).nadd ((((P.const X 3).nmul hKdeg).nmul huniv.length).nmul hJ0)
  exact ⟨he_w.congr fun i => by unfold buildGroupRunCtx; dsimp only,
    hdInv.congr fun i => by unfold buildGroupRunCtx; dsimp only,
    hN.congr fun i => by unfold buildGroupRunCtx; dsimp only,
    huniv.congr fun i => by unfold buildGroupRunCtx; dsimp only⟩

set_option maxHeartbeats 600000 in
private theorem P_buildGroupRunCtx_expCols {I : Type} {X : I → Tree} {q : I → QueryInput} {j σIdx : I → ℕ}
    (hq : TraceCRT.BinaryPT.Sub X_query X q) (hj : P X j)
    (hgd : P X (fun i => buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)))
    (hsd : Small X (fun i => dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)))
    (hsa : Small X (fun i => aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)))
    (hsg : Small X (fun i => gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)))
    (hsh0 : Small X (fun i => (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).h₀))
    (hsdim : Small X (fun i => (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec.dim))
    (hY1 : ∀ i, 1 < YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) :
    P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).expCols) := by
  have hD : TraceCRT.BinaryPT.Sub X_big X (fun i => (q i).val.1) := sub_X_big_of_query.pull hq
  have harg := P_X_query_arg.pull hq
  have hlog := harg.fst; have hk0 := harg.snd.fst; have hcen := harg.snd.snd.fst
  have hM := ((P_X_pad_projected.pull sub_X_big).pull hD).snd
  have ha := (P_X_pad_a.pull sub_X_big).pull hD
  have hd := (P_X_pad_d.pull sub_X_big).pull hD
  have hg := (P_X_pad_g.pull sub_X_big).pull hD
  have hB := (P_X_pad_B.pull sub_X_big).pull hD
  have hY := (P_X_pad_Y.pull sub_X_big).pull hD
  have hs := (P_X_pad_s.pull sub_X_big).pull hD
  have hss := (small_X_pad_s.pull sub_X_big).pull hD
  have hdim := P_gd_dim hgd hsh0
  have hsteps := P_oddSteps hY hd hsd hM
  have hstep : P X (fun i => (oddSteps (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
      (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) 0
      (Primary.projected (q i).val.1.val.val).2).getD (j i) (1, 0)) :=
    ((hsteps.get? hj).getD (P.const X (1, 0))).congr fun _ => List.getD_eq_getElem?_getD.symm
  have hcj := hstep.fst; have hhj := hstep.snd
  have hrList := P_sphereRestList hY hd hsd hM hj
  have hproj_big := P_X_pad_projected.pull sub_X_big
  have hV_big := hproj_big.fst; have hm_big := hproj_big.snd
  have hf_big := InputBits.field (InputBits.presentation hV_big)
  have hW_big := InputBits.curve hV_big; have hP_big := InputBits.base hV_big; have hQ_big := InputBits.target hV_big
  have hu_big := ECSolve.Normalize.Bits.select_program hf_big hW_big hP_big hQ_big hm_big
  have hQ'_big := ECSolve.Normalize.Bits.selected_point hf_big hW_big hP_big hQ_big hu_big
  have hC_big : P X_big (fun D : BigInput => ECSolve.Columns.Bits.source (bigChartInput D)) :=
    ECSolve.Normalize.Bits.input_program hf_big hW_big hP_big hQ'_big fun D =>
      ((smallOrderAndLog_none D.val.property D.property).2.1.route
        (Primary.projected D.val.val).2 (Primary.projected D.val.val).1.Q).ready
  have hshList_big : P X_big (fun D => List.ofFn (sphereShifts (bigChartInput D)
      (aComp (ECIdentity.Rate.bits D.val.val.q))
      (dComp (ECIdentity.Rate.bits D.val.val.q))
      (gComp (ECIdentity.Rate.bits D.val.val.q))
      (BComp (ECIdentity.Rate.bits D.val.val.q))
      (YComp (ECIdentity.Rate.bits D.val.val.q)))) :=
    P.ofFn (P_X_pad_s.pull sub_X_big) (small_X_pad_s.pull sub_X_big) fun {_ _ _} hτ _ hi =>
      sphereShifts_P hf_big hC_big (P_X_pad_a.pull sub_X_big) (P_X_pad_d.pull sub_X_big)
        (P_X_pad_g.pull sub_X_big) (P_X_pad_B.pull sub_X_big) (P_X_pad_Y.pull sub_X_big)
        (small_X_pad_s.pull sub_X_big) hτ hi
  have hshList := hshList_big.pull hD
  have hvOrdL : ∀ {J : Type} {Z : J → Tree} {τ : J → I} (hτ : TraceCRT.BinaryPT.Sub X Z τ)
      {idx : J → ℕ} (hidx : P Z idx),
      P Z (fun u => compensateAffList (buildGroupData (q (τ u)).val.1 (q (τ u)).val.2 (j (τ u)) (σIdx (τ u))).toSpec.dim
        (List.ofFn (sphereShifts (bigChartInput (q (τ u)).val.1)
          (aComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (dComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (gComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (BComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (YComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))))
        (rawOrdVecAffList (buildGroupData (q (τ u)).val.1 (q (τ u)).val.2 (j (τ u)) (σIdx (τ u))).toSpec.dim
          (aComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (dComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (gComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (BComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (YComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (q (τ u)).val.2.2.1 (q (τ u)).val.2.2.2.1 (q (τ u)).val.2.1
          (oddChainEndpoints (YComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
            (dComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
            (Primary.projected (q (τ u)).val.1.val.val).2 (idx u)))) := fun {J Z τ} hτ {idx} hidx =>
    P_compensateAffList (hdim.pull hτ) (hsdim.pull hτ) (hshList.pull hτ)
      (P_rawOrdVecAffList (hdim.pull hτ) (hsdim.pull hτ) (ha.pull hτ) (hsa.pull hτ)
        (hd.pull hτ) (hsd.pull hτ) (hg.pull hτ) (hB.pull hτ) (hY.pull hτ)
        (hk0.pull hτ) (hcen.pull hτ) (hlog.pull hτ)
        (P_oddChainEndpoints (hY.pull hτ) (fun u => hY1 (τ u)) (hd.pull hτ) (hsd.pull hτ) (hM.pull hτ) hidx)
        (hss.pull hτ))
  have hvTopL : P X (fun i =>
      let dim := (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec.dim
      let shL := List.ofFn (sphereShifts (bigChartInput (q i).val.1)
        (aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
        (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (BComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
        (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)))
      let v1 := compensateAffList dim shL (rawOrdVecAffList dim
        (aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
        (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (BComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
        (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
        (q i).val.2.2.1 (q i).val.2.2.2.1 (q i).val.2.1
        (oddChainEndpoints (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (Primary.projected (q i).val.1.val.val).2 (j i + 1)))
      let v0 := compensateAffList dim shL (rawOrdVecAffList dim
        (aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
        (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (BComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
        (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
        (q i).val.2.2.1 (q i).val.2.2.2.1 (q i).val.2.1
        (oddChainEndpoints (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (Primary.projected (q i).val.1.val.val).2 (j i)))
      (List.range (sphereCols (aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
        (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)))).map fun idx =>
        affAdd dim (v1.getD idx (affZero dim)) (v0.getD idx (affZero dim))) := by
    have hv1 := hvOrdL (P.input X) (hj.nadd (P.const X 1))
    have hv0 := hvOrdL (P.input X) hj
    exact (hs.range hss).map fun {_ _ _} hτ _ _ hidx =>
      P_affAdd (hdim.pull hτ) (hsdim.pull hτ)
        (P_getD_aff (hdim.pull hτ) (hsdim.pull hτ) (hv1.pull hτ) hidx)
        (P_getD_aff (hdim.pull hτ) (hsdim.pull hτ) (hv0.pull hτ) hidx)
  have hordVecsL := ((P_gd_h₀ hgd).range hsh0).map (f := fun i μ =>
      if μ = 0 then
        let dim := (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec.dim
        let shL := List.ofFn (sphereShifts (bigChartInput (q i).val.1)
          (aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (BComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)))
        let v1 := compensateAffList dim shL (rawOrdVecAffList dim
          (aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (BComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (q i).val.2.2.1 (q i).val.2.2.2.1 (q i).val.2.1
          (oddChainEndpoints (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
            (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (Primary.projected (q i).val.1.val.val).2 (j i + 1)))
        let v0 := compensateAffList dim shL (rawOrdVecAffList dim
          (aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (BComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (q i).val.2.2.1 (q i).val.2.2.2.1 (q i).val.2.1
          (oddChainEndpoints (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
            (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (Primary.projected (q i).val.1.val.val).2 (j i)))
        (List.range (sphereCols (aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)))).map fun idx =>
          affAdd dim (v1.getD idx (affZero dim)) (v0.getD idx (affZero dim))
      else
        let dim := (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec.dim
        let shL := List.ofFn (sphereShifts (bigChartInput (q i).val.1)
          (aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (BComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)))
        compensateAffList dim shL (rawOrdVecAffList dim
          (aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (BComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (q i).val.2.2.1 (q i).val.2.2.2.1 (q i).val.2.1
          (oddChainEndpoints (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
            (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (Primary.projected (q i).val.1.val.val).2
            ((sphereRestList (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
              (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
              (Primary.projected (q i).val.1.val.val).2 (j i)).getD ((μ - 1) / 2) 0))))
    fun {_ _ _} hτ _ _ hμ =>
      (hμ.eq (P.const _ 0)).ite (hvTopL.pull hτ)
        (hvOrdL hτ (P_getD_nat (hrList.pull hτ) ((hμ.nsub (P.const _ 1)).ndiv (P.const _ 2)) (P.const _ 0)))
  have hvQL : ∀ {J : Type} {Z : J → Tree} {τ : J → I} (hτ : TraceCRT.BinaryPT.Sub X Z τ)
      {r : J → ℕ} (hr : P Z r),
      P Z (fun u => compensateAffList (buildGroupData (q (τ u)).val.1 (q (τ u)).val.2 (j (τ u)) (σIdx (τ u))).toSpec.dim
        (List.ofFn (sphereShifts (bigChartInput (q (τ u)).val.1)
          (aComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (dComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (gComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (BComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (YComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))))
        (rawQuotVecAffList (buildGroupData (q (τ u)).val.1 (q (τ u)).val.2 (j (τ u)) (σIdx (τ u))).toSpec.dim
          (aComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (dComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (gComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (BComp (ECIdentity.Rate.bits (q (τ u)).val.1.val.val.q))
          (q (τ u)).val.2.2.1 (q (τ u)).val.2.2.2.1 (q (τ u)).val.2.1 (r u))) := fun {J Z τ} hτ {r} hr =>
    P_compensateAffList (hdim.pull hτ) (hsdim.pull hτ) (hshList.pull hτ)
      (P_rawQuotVecAffList (hdim.pull hτ) (hsdim.pull hτ) (ha.pull hτ) (hsa.pull hτ)
        (hd.pull hτ) (hg.pull hτ) (hB.pull hτ) (hk0.pull hτ) (hcen.pull hτ) (hlog.pull hτ) hr (hss.pull hτ))
  have hquotVecsL := ((P_gd_σCodes hgd).length.range (P_gd_σCodes hgd).length_small).map
    (f := fun i ν =>
      let dim := (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec.dim
      let shL := List.ofFn (sphereShifts (bigChartInput (q i).val.1)
        (aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
        (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (BComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
        (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)))
      let step := (oddSteps (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
        (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) 0 (Primary.projected (q i).val.1.val.val).2).getD (j i) (1, 0)
      if ν = 0 then
        (step.1, compensateAffList dim shL (rawQuotVecAffList dim
          (aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (BComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (q i).val.2.2.1 (q i).val.2.2.2.1 (q i).val.2.1 step.2))
      else
        (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q), compensateAffList dim shL (rawQuotVecAffList dim
          (aComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (gComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) (BComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
          (q i).val.2.2.1 (q i).val.2.2.2.1 (q i).val.2.1 (ν - 1))))
    fun {_ _ _} hτ _ _ hν =>
      (hν.eq (P.const _ 0)).ite ((hcj.pull hτ).pair (hvQL hτ (hhj.pull hτ)))
        ((hY.pull hτ).pair (hvQL hτ (hν.nsub (P.const _ 1))))
  have hexpQFs := P_groupUnitExpQFsList hgd hs hss hsh0 hsdim hsg hordVecsL hquotVecsL
  have hexpCols := hexpQFs.map (f := fun i qf => quadBasisCoeffs (buildGroupData (q i).val.1 (q i).val.2 (j i) (σIdx i)).toSpec.dim qf)
    fun {_ _ _} hτ _ _ hqf => P_quadBasisCoeffs (hdim.pull hτ) (hsdim.pull hτ) hqf
  exact hexpCols.congr fun i => by
    unfold buildGroupRunCtx
    dsimp only

theorem P_buildGroupRunCtx {I : Type} {X : I → Tree} {q : I → QueryInput} {j σIdx : I → ℕ}
    (hq : TraceCRT.BinaryPT.Sub X_query X q) (hj : P X j) (hσ : P X σIdx)
    (hj_lt : ∀ i, j i < (oddSteps (YComp (ECIdentity.Rate.bits (q i).val.1.val.val.q))
      (dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) 0
      (Primary.projected (q i).val.1.val.val).2).length) :
    P X (fun i => buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)) := by
  obtain ⟨hgd, hsd, hsa, hsg, hsA, hsh0, hsdim, hY1⟩ := P_buildGroupData_part hq hj hσ hj_lt
  obtain ⟨he_w, hdInv, hN, huniv⟩ := P_buildGroupRunCtx_dw_N hq hj_lt hgd hsa hsg hsA hsh0 hsdim
  have hexpCols := P_buildGroupRunCtx_expCols hq hj hgd hsd hsa hsg hsh0 hsdim hY1
  have hD : TraceCRT.BinaryPT.Sub X_big X (fun i => (q i).val.1) := sub_X_big_of_query.pull hq
  have hV := ((P_X_pad_projected.pull sub_X_big).pull hD).fst
  have hF := InputBits.presentation hV
  have hp : P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).p) :=
    InputBits.prime hF
  have hdeg : P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).m) :=
    InputBits.degree hF
  have hfRem : P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).fRem) :=
    P_fRemOfPres hF
  have hs : P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).s) :=
    (P_X_pad_s.pull sub_X_big).pull hD
  have hss := (small_X_pad_s.pull sub_X_big).pull hD
  have hKdeg : P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).K_deg) :=
    P_outerKDeg hD
  have hgui : P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).gui) :=
    P_bsi_gui (OuterVMKit.P_mkBranchScalarInput hD (P.const X 0))
  have hgd' : P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).gd) := hgd
  have huslots : P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).unitSlots) :=
    P_groupUnitSlotList hs hss
  have hcEList : P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).cEList) :=
    (P_quadBasisCoeffs (P_gd_dim hgd hsh0) hsdim (P_groupTExpQF hgd hsh0 hsdim hsg)).congr
      fun i => by unfold buildGroupRunCtx; dsimp only
  have hpad : P X (fun i => (buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i)).pad) :=
    P_groupPadTree hq
  exact (P_mkGroupRunCtx hp he_w hdeg hfRem hs hKdeg hN hdInv hgd' hgui huslots hexpCols hcEList huniv hpad).congr
    fun i => by cases buildGroupRunCtx (q i).val.1 (q i).val.2 (j i) (σIdx i); rfl

end GroupBuildHelpers

/-! ## Section 3: Algebraic Matching, `GroupRunCtx.Ok`, Width, & Inner-Call Budgets -/

section GroupCorrectAndBudgets

private lemma compensateAff_zero (dim s : ℕ) (sh : Fin s → ℕ) :
    compensateAff dim sh (fun _ => affZero dim) = fun _ => affZero dim := by
  funext i
  unfold compensateAff
  split_ifs with h0
  · unfold affSub affSum
    have hadd0 : affAdd dim (affZero dim) (affZero dim) = affZero dim := by
      unfold affAdd affZero; congr 1
      apply List.ext_getElem (by simp)
      intro k hk1 _
      simp [List.getD_eq_getElem?_getD]
    have hfold0 : ∀ l : List AffForm, (∀ a ∈ l, a = affZero dim) →
        l.foldl (affAdd dim) (affZero dim) = affZero dim := by
      intro l hl; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.foldl_cons, hl x List.mem_cons_self, hadd0]
        exact ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hall0 : ∀ a ∈ (List.finRange s).map fun k => affScale dim (sh k : ℤ) (affZero dim),
        a = affZero dim := by
      intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      unfold affScale affZero; congr 1; simp
    rw [hfold0 _ hall0]
    unfold affZero; congr 1
    apply List.ext_getElem (by simp)
    intro m hm1 _
    simp [List.getD_eq_getElem?_getD]
  · rfl

set_option maxHeartbeats 400000 in
/-- Exact match between `buildGroupRunCtx`'s `expCols` / `cEList` and `sphereStepOrdVecs` / `sphereStepQuotVecs`! -/
theorem buildGroupRunCtx_expCols_eq (D : BigInput) (q : QueryArg) {j : ℕ}
    (hj : j < (oddSteps (YComp (ECIdentity.Rate.bits D.val.val.q))
      (dComp (ECIdentity.Rate.bits D.val.val.q)) 0 (Primary.projected D.val.val).2).length)
    (σIdx : ℕ) :
    let M := (Primary.projected D.val.val).2
    let n := ECIdentity.Rate.bits D.val.val.q
    let a := aComp n; let d := dComp n; let g := gComp n; let A := AComp n; let B := BComp n; let Y := YComp n
    let h_j := ((oddSteps Y d 0 M)[j]'hj).2
    let σ := List.ofFn (decodeSectorFn g (h_j + 1) σIdx)
    let G := sphereGroupSpec d g A Y M q.2.1 q.2.2.2.toNat (outerKDeg n) (outerVTop n) ⟨j, hj⟩ σ
    let sh := sphereShifts (bigChartInput D) a d g B Y
    let grc := buildGroupRunCtx D q j σIdx
    grc.gd.toSpec = G ∧
    grc.expCols = (groupUnitExpQFs G
      (sphereStepOrdVecs a d g A Y M q.2.1 q.2.2.2.toNat (outerKDeg n) (outerVTop n) sh q.2.2.1 q.1 ⟨j, hj⟩ σ)
      (sphereStepQuotVecs a d g A Y M q.2.1 q.2.2.2.toNat (outerKDeg n) (outerVTop n) sh q.2.2.1 q.1 ⟨j, hj⟩ σ)).map
        (quadBasisCoeffs G.dim) ∧
    grc.cEList = quadBasisCoeffs G.dim (groupTExpQF G) := by
  intro M n a d g A B Y h_j σ G sh grc
  have hG : grc.gd.toSpec = G := buildGroupData_toSpec_eq D q hj σIdx
  have hB_eq : A ^ 2 + 1 = B := rfl
  refine ⟨hG, ?_, by change quadBasisCoeffs grc.gd.toSpec.dim (groupTExpQF grc.gd.toSpec) = _; rw [hG]⟩
  have hstep : (oddSteps Y d 0 M).getD j (1, 0) = (oddSteps Y d 0 M)[j]'hj := List.getD_eq_getElem _ _ hj
  have hord_eq :
      let dim := grc.gd.toSpec.dim
      let shList := List.ofFn sh
      let vOrdL (idx : ℕ) := compensateAffList dim shList (rawOrdVecAffList dim a d g B Y q.2.1 q.2.2.1 q.1 (oddChainEndpoints Y d M idx))
      let vTopL := (List.range (sphereCols a d g)).map fun idx =>
        affAdd dim ((vOrdL (j + 1)).getD idx (affZero dim)) ((vOrdL j).getD idx (affZero dim))
      (List.range grc.gd.h₀).map (fun μ => if μ = 0 then vTopL else vOrdL ((sphereRestList Y d M j).getD ((μ - 1) / 2) 0)) =
      List.ofFn (fun μ : Fin grc.gd.toSpec.h₀ => List.ofFn fun i : Fin (sphereCols a d g) =>
        if μ.val = 0 then
          affAdd dim (sphereOrdVecAff dim a d g B Y q.2.1 sh q.2.2.1 q.1 (oddChainEndpoints Y d M (j + 1)) 1 i)
            (sphereOrdVecAff dim a d g B Y q.2.1 sh q.2.2.1 q.1 (oddChainEndpoints Y d M j) 1 i)
        else
          sphereOrdVecAff dim a d g B Y q.2.1 sh q.2.2.1 q.1 (oddChainEndpoints Y d M ((sphereRestList Y d M j).getD ((μ.val - 1) / 2) 0)) 1 i) := by
    intro dim shList vOrdL vTopL
    have hvOrd : ∀ idx, vOrdL idx = List.ofFn (sphereOrdVecAff dim a d g B Y q.2.1 sh q.2.2.1 q.1 (oddChainEndpoints Y d M idx) 1) := fun idx => by
      dsimp only [vOrdL, shList]; rw [rawOrdVecAffList_eq, compensateAffList_eq]; rfl
    rw [List.ofFn_eq_map, ← list_finRange_map_eq]
    refine List.map_congr_left fun μ _ => ?_
    by_cases h0 : μ.val = 0
    · simp only [h0, ↓reduceIte]
      dsimp only [vTopL]; rw [hvOrd (j + 1), hvOrd j, ← list_finRange_map_eq]
      conv_rhs => rw [List.ofFn_eq_map]
      refine List.map_congr_left fun i _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn,
          List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
    · simp only [h0, ↓reduceIte]; exact hvOrd _
  have hquot_eq :
      let dim := grc.gd.toSpec.dim
      let shList := List.ofFn sh
      let step := (oddSteps Y d 0 M).getD j (1, 0)
      let vQL (r : ℕ) := compensateAffList dim shList (rawQuotVecAffList dim a d g B q.2.1 q.2.2.1 q.1 r)
      (List.range grc.gd.σCodes.length).map (fun ν => if ν = 0 then (step.1, vQL step.2) else (Y, vQL (ν - 1))) =
      List.ofFn (fun ν : Fin grc.gd.toSpec.σ.length =>
        (if ν.val = 0 then ((oddSteps Y d 0 M)[j]'hj).1 else Y,
         List.ofFn fun i : Fin (sphereCols a d g) =>
          let r := if ν.val = 0 then h_j else ν.val - 1
          if hr : r < d then sphereQuotVecAff dim a d g B q.2.1 sh q.2.2.1 q.1 ⟨r, hr⟩ i else affZero dim)) := by
    intro dim shList step vQL
    have hσl : grc.gd.σCodes.length = grc.gd.toSpec.σ.length := (List.length_map _).symm
    have hvQ : ∀ r, vQL r = List.ofFn (fun i : Fin (sphereCols a d g) =>
        if hr : r < d then sphereQuotVecAff dim a d g B q.2.1 sh q.2.2.1 q.1 ⟨r, hr⟩ i else affZero dim) := fun r => by
      dsimp only [vQL, shList]; rw [rawQuotVecAffList_eq, compensateAffList_eq]
      by_cases hr : r < d
      · simp only [hr, ↓reduceDIte]; rfl
      · simp only [hr, ↓reduceDIte]
        exact congrArg List.ofFn (compensateAff_zero dim (sphereCols a d g) sh)
    rw [hσl, List.ofFn_eq_map, ← list_finRange_map_eq]
    refine List.map_congr_left fun ν _ => ?_
    by_cases h0 : ν.val = 0
    · simp only [h0, ↓reduceIte, step, hstep]; exact Prod.ext rfl (hvQ h_j)
    · simp only [h0, ↓reduceIte]; exact Prod.ext rfl (hvQ (ν.val - 1))
  let dim := grc.gd.toSpec.dim
  let shList := List.ofFn sh
  let vOrdL (idx : ℕ) := compensateAffList dim shList
    (rawOrdVecAffList dim a d g B Y q.2.1 q.2.2.1 q.1 (oddChainEndpoints Y d M idx))
  let vTopL := (List.range (sphereCols a d g)).map fun idx =>
    affAdd dim ((vOrdL (j + 1)).getD idx (affZero dim)) ((vOrdL j).getD idx (affZero dim))
  let step := (oddSteps Y d 0 M).getD j (1, 0)
  let vQL (r : ℕ) := compensateAffList dim shList (rawQuotVecAffList dim a d g B q.2.1 q.2.2.1 q.1 r)
  change (groupUnitExpQFsList grc.gd (sphereCols a d g)
    ((List.range grc.gd.h₀).map fun μ => if μ = 0 then vTopL else vOrdL ((sphereRestList Y d M j).getD ((μ - 1) / 2) 0))
    ((List.range grc.gd.σCodes.length).map fun ν => if ν = 0 then (step.1, vQL step.2) else (Y, vQL (ν - 1)))).map
      (quadBasisCoeffs dim) = _
  let ordV : Fin grc.gd.toSpec.h₀ → Fin (sphereCols a d g) → AffForm := fun μ i =>
    if μ.val = 0 then
      affAdd dim (sphereOrdVecAff dim a d g B Y q.2.1 sh q.2.2.1 q.1 (oddChainEndpoints Y d M (j + 1)) 1 i)
        (sphereOrdVecAff dim a d g B Y q.2.1 sh q.2.2.1 q.1 (oddChainEndpoints Y d M j) 1 i)
    else
      sphereOrdVecAff dim a d g B Y q.2.1 sh q.2.2.1 q.1 (oddChainEndpoints Y d M ((sphereRestList Y d M j).getD ((μ.val - 1) / 2) 0)) 1 i
  let quotV : Fin grc.gd.toSpec.σ.length → ℕ × (Fin (sphereCols a d g) → AffForm) := fun ν =>
    (if ν.val = 0 then ((oddSteps Y d 0 M)[j]'hj).1 else Y,
     fun i =>
      let r := if ν.val = 0 then h_j else ν.val - 1
      if hr : r < d then sphereQuotVecAff dim a d g B q.2.1 sh q.2.2.1 q.1 ⟨r, hr⟩ i else affZero dim)
  rw [hord_eq, hquot_eq, groupUnitExpQFsList_eq grc.gd ordV quotV]
  have hcast : ∀ (G₁ G₂ : GroupSpec) (h12 : G₁ = G₂)
      (o₁ : Fin G₁.h₀ → Fin (sphereCols a d g) → AffForm) (o₂ : Fin G₂.h₀ → Fin (sphereCols a d g) → AffForm)
      (q₁ : Fin G₁.σ.length → ℕ × (Fin (sphereCols a d g) → AffForm))
      (q₂ : Fin G₂.σ.length → ℕ × (Fin (sphereCols a d g) → AffForm)),
      (∀ (μ : Fin G₁.h₀) i, o₁ μ i = o₂ ⟨μ.val, h12 ▸ μ.isLt⟩ i) →
      (∀ (ν : Fin G₁.σ.length), (q₁ ν).1 = (q₂ ⟨ν.val, h12 ▸ ν.isLt⟩).1 ∧ ∀ i, (q₁ ν).2 i = (q₂ ⟨ν.val, h12 ▸ ν.isLt⟩).2 i) →
      (groupUnitExpQFs G₁ o₁ q₁).map (quadBasisCoeffs G₁.dim) =
      (groupUnitExpQFs G₂ o₂ q₂).map (quadBasisCoeffs G₂.dim) := by
    intro G₁ G₂ h12; subst h12; intro o₁ o₂ q₁ q₂ ho hq
    have ho' : o₁ = o₂ := funext fun μ => funext fun i => ho μ i
    have hq' : q₁ = q₂ := funext fun ν => Prod.ext (hq ν).1 (funext fun i => (hq ν).2 i)
    rw [ho', hq']
  have hdim_eq : dim = G.dim := congrArg GroupSpec.dim hG
  refine hcast grc.gd.toSpec G hG ordV _ quotV _ (fun μ i => ?_) (fun ν => ?_)
  · dsimp only [ordV, sphereStepOrdVecs]
    rw [hdim_eq, hB_eq]
  · dsimp only [quotV, sphereStepQuotVecs]
    rw [hdim_eq, hB_eq]
    by_cases h0 : ν.val = 0
    · simp only [h0, ↓reduceIte]
      refine ⟨trivial, fun i => ?_⟩
      change (if hr : h_j < d then sphereQuotVecAff G.dim a d g B q.2.1 sh q.2.2.1 q.1 ⟨h_j, hr⟩ i else affZero G.dim) =
        (if hr : h_j < d then sphereQuotVecAff G.dim a d g B q.2.1 sh q.2.2.1 q.1 ⟨h_j, hr⟩ else fun _ => affZero G.dim) i
      split_ifs <;> rfl
    · simp only [h0, ↓reduceIte]
      refine ⟨trivial, fun i => ?_⟩
      change (if hr : ν.val - 1 < d then sphereQuotVecAff G.dim a d g B q.2.1 sh q.2.2.1 q.1 ⟨ν.val - 1, hr⟩ i else affZero G.dim) =
        (if hr : ν.val - 1 < d then sphereQuotVecAff G.dim a d g B q.2.1 sh q.2.2.1 q.1 ⟨ν.val - 1, hr⟩ else fun _ => affZero G.dim) i
      split_ifs <;> rfl

private lemma univBasisQF_length_pos (dim : ℕ) : 1 ≤ (univBasisQF dim).length := by
  unfold univBasisQF; simp

private lemma nat_add_one_le_nodeCount (K E rLen jLen : ℕ) (hr : 1 ≤ rLen) (hj : 1 ≤ jLen) :
    K + 1 ≤ 1 + E + 3 * K * rLen * jLen := by
  have h1 : K * 1 ≤ (3 * K) * (rLen * jLen) := Nat.mul_le_mul (by omega) (Nat.mul_pos hr hj)
  have h2 : 3 * K * rLen * jLen = (3 * K) * (rLen * jLen) := by ring
  omega

set_option maxHeartbeats 400000 in
/-- `buildGroupRunCtx` satisfies ALL fields of `GroupRunCtx.Ok`, `N < p^m`, and `groupRunCtx` validity! -/
theorem buildGroupRunCtx_ok (q : QueryInput) {j σIdx : ℕ}
    (hj : j < (oddSteps (YComp (ECIdentity.Rate.bits q.val.1.val.val.q))
      (dComp (ECIdentity.Rate.bits q.val.1.val.val.q)) 0
      (Primary.projected q.val.1.val.val).2).length) :
    let D := q.val.1
    let n := ECIdentity.Rate.bits D.val.val.q
    let grc := buildGroupRunCtx D q.val.2 j σIdx
    grc.Ok ∧
    grc.N < grc.p ^ grc.m ∧
    (grc.N : ℝ) ≤ overhead 1270 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 ∧
    (grc.e_w : ℝ) ≤ overhead 50 n ∧
    (∀ c ∈ grc.gd.σCodes, c < grc.gd.g + 2) := by
  intro D n grc
  set V := (Primary.projected D.val.val).1
  set M := (Primary.projected D.val.val).2
  set B_pres := V.presentation
  have hspec := outerQ0_spec D.val.property
  have hn900 : 900 ≤ n := hspec.2.1
  have hn16 : 16 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hp_prime : B_pres.p.Prime := B_pres.prime_p
  haveI : Fact B_pres.p.Prime := ⟨hp_prime⟩
  have hbd := buildGroupData_spec_bounds q hj (σIdx := σIdx)
  have hnc15 : grc.gd.toSpec.numCoords ≤ 15 * SqrtTwelveRate.d n :=
    hbd.2.2.1.trans (Nat.mul_le_mul_right _ (by decide))
  have hdw_sp := computeDwFactor_spec (n := n) (p := B_pres.p) hn4 grc.gd.toSpec
    (gComp_eq hn1) (AComp_eq hn1) hnc15
  have hew_ov : (grc.e_w : ℝ) ≤ overhead 50 n := hdw_sp.2.2.2
  have hJ_le : grc.gd.toSpec.J_sh ≤ SqrtTwelveRate.a n * (SqrtTwelveRate.B n) ^ 2 := by
    change q.val.2.2.2.2.toNat ≤ _
    have h0 := q.property.2.1; have h1 := q.property.2.2.1
    unfold ECIdentity.Shell.budget at h1
    have hB5 : 5 ≤ BComp n := BComp_eq hn1 ▸ B_ge_five hn1
    have hhalf : ((BComp n : ℤ) - 1) / 2 ≤ (BComp n : ℤ) := by omega
    have hsq := pow_le_pow_left₀ (by omega : 0 ≤ ((BComp n : ℤ) - 1) / 2) hhalf 2
    have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℤ) (aComp n))
    have hcast : (q.val.2.2.2.2.toNat : ℤ) ≤ ((aComp n * (BComp n) ^ 2 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h0]; push_cast; linarith
    have hnat : q.val.2.2.2.2.toNat ≤ aComp n * (BComp n) ^ 2 := Int.ofNat_le.mp hcast
    rwa [aComp_eq, BComp_eq hn1] at hnat
  obtain ⟨_, _, _, _, hN_ov_raw⟩ := sphereGroup_nodeCount_le_overhead (M₀ := B_pres.p ^ (grc.e_w + 1))
    hn16 grc.gd.toSpec (aComp_eq n ▸ q.property.1) hbd.1 hbd.2.1
    (gComp_eq hn1) (AComp_eq hn1) rfl hJ_le rfl
  have hN_ov : (grc.N : ℝ) ≤ overhead 1270 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := hN_ov_raw
  have hq_eq : grc.p ^ grc.m = D.val.val.q := Primary.oddInput_q D.val.val
  have hN_lt_q : grc.N < grc.p ^ grc.m := by
    rw [hq_eq]
    have hoh : overhead 1300 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 + 12 < (D.val.val.q : ℝ) :=
      hspec.2.2.2.2.2.2.2
    have h1270 : overhead 1270 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 ≤ overhead 1300 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)
    have hlt : (grc.N : ℝ) < (D.val.val.q : ℝ) := by linarith
    exact_mod_cast hlt
  have hpad_ge : overhead 7200 n ≤ (grc.pad.length : ℝ) := by
    change overhead 7200 n ≤ ((groupPadTree n).length : ℝ)
    rw [show (groupPadTree n).length = groupPadLen n from List.length_replicate]
    exact overhead_le_groupPadLen (by norm_num) (by unfold groupPadExp; norm_num) n
  have hle_pad : ∀ x : ℕ, (x : ℝ) ≤ overhead 7200 n → x ≤ grc.pad.length := fun x hx => by
    exact_mod_cast hx.trans hpad_ge
  have hn_ov : (n : ℝ) ≤ overhead 4 n := nat_le_overhead_four (by omega)
  have hm_le_n : grc.m ≤ n := by
    have h2m : 2 ^ B_pres.degree ≤ D.val.val.q := by
      rw [← hq_eq]
      exact Nat.pow_le_pow_left hp_prime.two_le _
    have hq_lt : D.val.val.q < 2 ^ n := by
      have h1 := two_mul_q_succ_lt_two_pow_bits (q := D.val.val.q) (by have := hspec.1; omega)
      change 2 * (D.val.val.q + 1) < 2 ^ n at h1
      omega
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h2m hq_lt)).le
  have hK_le_N : grc.K_deg + 1 ≤ grc.N :=
    nat_add_one_le_nodeCount _ _ _ _ (univBasisQF_length_pos _) (by omega)
  have hdInv_lt : grc.dInv < grc.p := by
    change powModBin B_pres.p _ (B_pres.p - 2) < B_pres.p
    rw [powModBin_eq]; exact Nat.mod_lt _ hp_prime.pos
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn4
  have hs_le : grc.s ≤ grc.pad.length := hle_pad _ (by
    change (sphereCols (aComp n) (dComp n) (gComp n) : ℝ) ≤ _
    rw [aComp_eq, dComp_eq hn1, gComp_eq hn1]
    have h1 := sphereCols_le_overhead hn4
    have h20 : (20 : ℝ) ≤ overhead 5 n := by simpa using nat_const_le_overhead hn4 (k := 20) (by decide)
    exact ((by linarith : (sphereCols (SqrtTwelveRate.a n) (SqrtTwelveRate.d n) (SqrtTwelveRate.g n) : ℝ) ≤ 20 * √(n : ℝ)).trans
      ((mul_le_mul h20 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq (overhead_mul 5 2 n))).trans
        (overhead_mono (by norm_num)))
  have h2σ_le : 2 ^ grc.gd.σCodes.length ≤ grc.pad.length := hle_pad _ (by
    have hlen : grc.gd.σCodes.length ≤ SqrtTwelveRate.d n := by
      have : grc.gd.σCodes.length = grc.gd.toSpec.σ.length := (List.length_map _).symm
      rw [this]; exact hbd.2.1
    have hd4 : (SqrtTwelveRate.d n : ℝ) ≤ 4 * √(n : ℝ) := d_le_four_sqrt hn4
    have h1 : ((2 ^ grc.gd.σCodes.length : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * √(n : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((by exact_mod_cast hlen : (grc.gd.σCodes.length : ℝ) ≤ _).trans hd4)
    exact h1.trans (overhead_mono (by norm_num)))
  have hcodes_lt : ∀ c ∈ grc.gd.σCodes, c < grc.gd.g + 2 := fun c hc => by
    change c ∈ decodeSectorCodes (gComp n) _ σIdx at hc
    unfold decodeSectorCodes at hc
    simp only [List.mem_ofFn] at hc
    obtain ⟨ν, rfl⟩ := hc
    exact Nat.mod_lt _ (by omega)
  refine ⟨⟨hp_prime.two_le, B_pres.degree_pos, sphereCols_pos _ _ _, outerKDeg_pos n,
      hK_le_N, fRemOfPres_length B_pres, fRemOfPres_lt B_pres, hdInv_lt,
      hle_pad _ (hew_ov.trans (overhead_mono (by norm_num))),
      hle_pad _ (((by exact_mod_cast hm_le_n : (grc.m : ℝ) ≤ (n : ℝ)).trans hn_ov).trans (overhead_mono (by norm_num))),
      hs_le,
      hle_pad _ (by
        have h1 : (grc.gd.k₀ : ℝ) ≤ 2 * √(n : ℝ) :=
          (by exact_mod_cast (aComp_eq n ▸ q.property.1) : (grc.gd.k₀ : ℝ) ≤ _).trans (a_le_two_sqrt hn1)
        have h2 : 2 * √(n : ℝ) ≤ overhead 3 n := by
          calc 2 * √(n : ℝ) ≤ overhead 1 n * overhead 2 n :=
                mul_le_mul (two_le_overhead le_rfl (by omega)) (sqrt_le_overhead_two hn4)
                  (Real.sqrt_nonneg _) (overhead_pos 1 n).le
            _ = overhead 3 n := by rw [overhead_mul]; norm_num
        exact (h1.trans h2).trans (overhead_mono (by norm_num))),
      hle_pad _ (by
        have h1 : (grc.gd.h₀ : ℝ) ≤ 16 * √(n : ℝ) := by
          have := d_le_four_sqrt hn4
          have h2 : (grc.gd.h₀ : ℝ) ≤ 4 * (SqrtTwelveRate.d n : ℝ) := by exact_mod_cast hbd.1
          linarith
        have h16 : (16 : ℝ) ≤ overhead 5 n := by simpa using nat_const_le_overhead hn4 (k := 16) (by decide)
        exact (h1.trans ((mul_le_mul h16 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq
          (overhead_mul 5 2 n))).trans (overhead_mono (by norm_num))),
      hle_pad _ (by
        have h120 : (120 : ℝ) ≤ overhead 5 n := by simpa using nat_const_le_overhead hn4 (k := 120) (by decide)
        exact (hbd.2.2.2.1.trans ((mul_le_mul h120
          (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq
            (overhead_mul 5 2 n))).trans (overhead_mono (by norm_num))),
      hle_pad _ (((by exact_mod_cast (comp_rate_bounds hn900).2.2.1 : (gComp n : ℝ) ≤ (n : ℝ)).trans hn_ov).trans
        (overhead_mono (by norm_num))),
      hle_pad _ ((comp_rate_bounds hn900).2.2.2.1.trans (overhead_mono (by norm_num))),
      hle_pad _ (by
        have ha := a_le_two_sqrt hn1; have hB := B_le_overhead_three hn4
        have hsq := sqrt_le_overhead_two hn4; have h2o : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
        have h2a : (SqrtTwelveRate.a n : ℝ) ≤ overhead 3 n := by
          calc _ ≤ 2 * √(n : ℝ) := ha
            _ ≤ overhead 1 n * overhead 2 n := mul_le_mul h2o hsq (Real.sqrt_nonneg _) (overhead_pos _ _).le
            _ = overhead 3 n := by rw [overhead_mul]; norm_num
        have hB2 : (SqrtTwelveRate.B n : ℝ) ^ 2 ≤ overhead 6 n := by
          calc _ ≤ (overhead 3 n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB 2
            _ = overhead 6 n := by rw [overhead_pow]; norm_num
        exact ((by exact_mod_cast hJ_le : (grc.gd.J_sh : ℝ) ≤ _).trans
          ((mul_le_mul h2a hB2 (sq_nonneg _) (overhead_pos _ _).le).trans_eq (overhead_mul 3 6 n))).trans
            (overhead_mono (by norm_num))),
      hle_pad _ (by
        change (outerVTop n : ℝ) ≤ _
        have h1 := outerVTop_le_overhead hn4; push_cast at h1
        exact (by linarith : (outerVTop n : ℝ) ≤ overhead 830 n).trans (overhead_mono (by norm_num))),
      h2σ_le, rfl, rfl, quadBasisCoeffs_length _ _⟩,
    hN_lt_q, hN_ov, hew_ov, hcodes_lt⟩

private lemma nodeInput_pad_length_le_width (inp : NodeInput) :
    inp.pad.length ≤ (encode inp).width := by
  have h1 : inp.pad.length ≤ (encode inp.pad).width := (width_encode_bool_list inp.pad).1
  have h3 : (encode inp).width =
      ((((encode inp.p).width + ((encode inp.e).width + ((encode inp.M₀).width + (encode inp.m).width + 1) + 1) + 1) +
        ((encode inp.fRem).width + ((encode inp.dim).width + ((encode inp.bases).width + (encode inp.signConst).width + 1) + 1) + 1) + 1) +
       (((encode inp.signLin).width + ((encode inp.quadTables).width + ((encode inp.affIntervals).width + (encode inp.boundC).width + 1) + 1) + 1) +
        ((encode inp.totalExpBound).width + ((encode inp.massBoundB).width + ((encode inp.padLen).width + (encode inp.pad).width + 1) + 1) + 1) + 1) + 1) := rfl
  omega

private lemma buildNodeInput_padLen_le_width (G : GroupSpec) (p e_w m : ℕ) (fRem constPoly : List ℕ)
    (basePairs : List (List ℕ × List ℕ × QuadFormData)) (τ : Fin G.σ.length → Bool) :
    requiredPadLen (buildNodeInputRaw G p e_w m fRem constPoly basePairs τ) ≤
      (encode (buildNodeInput G p e_w m fRem constPoly basePairs τ)).width := by
  have h1 := nodeInput_pad_length_le_width (buildNodeInput G p e_w m fRem constPoly basePairs τ)
  have h2 : (buildNodeInput G p e_w m fRem constPoly basePairs τ).pad.length =
      requiredPadLen (buildNodeInputRaw G p e_w m fRem constPoly basePairs τ) := List.length_replicate
  omega

set_option maxHeartbeats 400000 in
/-- Inner-call `MaskCtx.Ok` + `(W_node, L_node, S0_node)` budgets for EVERY node `r < grc.N`! -/
theorem buildGroupRunCtx_mask_budgets (q : QueryInput) {j σIdx : ℕ}
    (hj : j < (oddSteps (YComp (ECIdentity.Rate.bits q.val.1.val.val.q))
      (dComp (ECIdentity.Rate.bits q.val.1.val.val.q)) 0
      (Primary.projected q.val.1.val.val).2).length)
    (pairs : List (RingElem × RingElem))
    (hpairs_len : pairs.length = (univBasisQF (buildGroupRunCtx q.val.1 q.val.2 j σIdx).gd.toSpec.dim).length)
    (hpairs_v : ∀ pr ∈ pairs,
      ValidElem ((buildGroupRunCtx q.val.1 q.val.2 j σIdx).p ^ ((buildGroupRunCtx q.val.1 q.val.2 j σIdx).e_w + 1),
        (buildGroupRunCtx q.val.1 q.val.2 j σIdx).fRem) pr.1 ∧
      ValidElem ((buildGroupRunCtx q.val.1 q.val.2 j σIdx).p ^ ((buildGroupRunCtx q.val.1 q.val.2 j σIdx).e_w + 1),
        (buildGroupRunCtx q.val.1 q.val.2 j σIdx).fRem) pr.2) :
    let n := ECIdentity.Rate.bits q.val.1.val.val.q
    let grc := buildGroupRunCtx q.val.1 q.val.2 j σIdx
    let mc := mkGroupMaskCtx grc pairs
    mc.Ok ∧
    ∀ mask < 2 ^ grc.gd.σCodes.length, tauMaskValidCodes grc.gd.σCodes mask = true →
      let inp := buildNodeInput grc.gd.toSpec grc.p grc.e_w grc.m grc.fRem
        (rOne (grc.p ^ (grc.e_w + 1)) grc.m) mc.basePairs (decodeTauMask grc.gd.toSpec.σ.length mask)
      ((encode inp).width : ℝ) ≤ overhead innerBudgetsCW n ∧
      (innerTime inp : ℝ) ≤ overhead innerBudgetsCL0 n * nodeTime n ∧
      (innerSpace inp : ℝ) ≤ overhead innerBudgetsCS0 n := by
  intro n grc mc
  set D := q.val.1
  set V := (Primary.projected D.val.val).1
  set M := (Primary.projected D.val.val).2
  set B_pres := V.presentation
  have hspec := outerQ0_spec D.val.property
  have hn900 : 900 ≤ n := hspec.2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hp_prime : B_pres.p.Prime := B_pres.prime_p
  obtain ⟨hok, _, _, hew_ov, _⟩ := buildGroupRunCtx_ok q (σIdx := σIdx) hj
  obtain ⟨_, _, _, _, _, hfRem_len, hfRem_lt, _, hew_pad, _, _, hk0_pad, hh0_pad, hdim_pad,
    hg_pad, hA_pad, hJ_pad, hV_pad, h2σ_pad, _, huniv_eq, _⟩ := hok
  have hbd := buildGroupData_spec_bounds q hj (σIdx := σIdx)
  have hJ_le : grc.gd.toSpec.J_sh ≤ SqrtTwelveRate.a n * (SqrtTwelveRate.B n) ^ 2 := by
    change q.val.2.2.2.2.toNat ≤ _
    have h0 := q.property.2.1; have h1 := q.property.2.2.1
    unfold ECIdentity.Shell.budget at h1
    have hB5 : 5 ≤ BComp n := BComp_eq hn1 ▸ B_ge_five hn1
    have hhalf : ((BComp n : ℤ) - 1) / 2 ≤ (BComp n : ℤ) := by omega
    have hsq := pow_le_pow_left₀ (by omega : 0 ≤ ((BComp n : ℤ) - 1) / 2) hhalf 2
    have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℤ) (aComp n))
    have hcast : (q.val.2.2.2.2.toNat : ℤ) ≤ ((aComp n * (BComp n) ^ 2 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h0]; push_cast; linarith
    have hnat : q.val.2.2.2.2.toNat ≤ aComp n * (BComp n) ^ 2 := Int.ofNat_le.mp hcast
    rwa [aComp_eq, BComp_eq hn1] at hnat
  have hY1 : 1 < YComp n := by
    rw [YComp_eq hn1]; unfold SqrtTwelveRate.Y
    have hB5 := B_ge_five hn1
    have hg1 : 1 ≤ SqrtTwelveRate.g n := by
      unfold SqrtTwelveRate.g; have := a_ge_one hn1; have := tuning.dim_pos hn1
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) _)
  have hb_le : ∀ ν : Fin grc.gd.toSpec.σ.length, (grc.gd.toSpec.b_cone.getD ν.val 1) ^ 2 ≤ grc.gd.toSpec.K_deg := by
    intro ν
    have hstep := oddSteps_props hY1 (dComp n) 0 M (List.getElem_mem hj)
    have hblen : grc.gd.toSpec.b_cone =
        ((oddSteps (YComp n) (dComp n) 0 M)[j]'hj).1 ::
        List.replicate ((oddSteps (YComp n) (dComp n) 0 M)[j]'hj).2 (YComp n) := by
      change ((oddSteps (YComp n) (dComp n) 0 M).getD j (1, 0)).1 ::
        List.replicate ((oddSteps (YComp n) (dComp n) 0 M).getD j (1, 0)).2 (YComp n) = _
      rw [List.getD_eq_getElem _ _ hj]
    have hle_Y : grc.gd.toSpec.b_cone.getD ν.val 1 ≤ YComp n := by
      rw [hblen]
      cases hν : ν.val with
      | zero => simp; exact hstep.2.2.1.le
      | succ k =>
        simp only [List.getD_cons_succ]
        by_cases hk : k < ((oddSteps (YComp n) (dComp n) 0 M)[j]'hj).2
        · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_replicate]
        · rw [List.getD_eq_default _ _ (by simp; omega)]; omega
    exact (Nat.pow_le_pow_left hle_Y 2).trans (outerKDeg_ge_Y_sq n)
  have hbp_len : mc.basePairs.length = (univBasisQF grc.gd.toSpec.dim).length := by
    change (List.zipWith (fun pr q => (pr.1, pr.2, q)) pairs grc.univBasis).length = _
    rw [List.length_zipWith, hpairs_len, huniv_eq, min_self]
  have hbp_mem : ∀ bp ∈ mc.basePairs,
      bp.1.length ≤ grc.m ∧ bp.2.1.length ≤ grc.m ∧
      (∀ c ∈ bp.1, c < grc.p ^ (grc.e_w + 1)) ∧ (∀ c ∈ bp.2.1, c < grc.p ^ (grc.e_w + 1)) ∧
      bp.2.2 ∈ univBasisQF grc.gd.toSpec.dim := by
    intro bp hbp
    unfold mc mkGroupMaskCtx at hbp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbp
    simp only [List.length_zipWith] at hi
    rw [List.getElem_zipWith]
    have hi1 : i < pairs.length := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hi2 : i < grc.univBasis.length := lt_of_lt_of_le hi (Nat.min_le_right _ _)
    obtain ⟨hv1, hv2⟩ := hpairs_v _ (List.getElem_mem hi1)
    refine ⟨le_of_eq (hv1.1.trans hfRem_len), le_of_eq (hv2.1.trans hfRem_len), hv1.2, hv2.2, ?_⟩
    change grc.univBasis[i] ∈ univBasisQF grc.gd.toSpec.dim
    rw [← huniv_eq]; exact List.getElem_mem hi2
  have hM0_pos : 0 < grc.p ^ (grc.e_w + 1) := pow_pos hp_prime.pos _
  have hc_v : ValidElem (grc.p ^ (grc.e_w + 1), grc.fRem) (rOne (grc.p ^ (grc.e_w + 1)) grc.m) := by
    rw [← hfRem_len]; exact rOne_valid hM0_pos
  -- Extract the budget spec from `OuterBudgets.outer_innerCall_budgets`:
  obtain ⟨hCW_nn, _, _, hB_all⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec OuterBudgets.outer_innerCall_budgets).2))
  change 0 ≤ innerBudgetsCW at hCW_nn
  have hq_eq : grc.p ^ grc.m = D.val.val.q := Primary.oddInput_q D.val.val
  have hcall : ∀ mask : ℕ,
      let inp := buildNodeInput grc.gd.toSpec grc.p grc.e_w grc.m grc.fRem
        (rOne (grc.p ^ (grc.e_w + 1)) grc.m) mc.basePairs (decodeTauMask grc.gd.toSpec.σ.length mask)
      inp.Valid ∧
      ((encode inp).width : ℝ) ≤ overhead innerBudgetsCW n ∧
      (innerSpace inp : ℝ) ≤ overhead innerBudgetsCS0 n ∧
      (innerTime inp : ℝ) ≤ overhead innerBudgetsCL0 n * nodeTime n := fun mask =>
    hB_all (q := D.val.val.q) (p := grc.p) (e_w := grc.e_w) (m := grc.m)
      (by have := hspec.1; omega) hspec.2.2.1 hp_prime B_pres.degree_pos hq_eq hew_ov
      grc.gd.toSpec (aComp_eq n ▸ q.property.1) hbd.1 hbd.2.1
      (gComp_eq hn1) (AComp_eq hn1) rfl hJ_le rfl hb_le
      hfRem_len (fun x hx => (hfRem_lt x hx).trans_le (Nat.le_self_pow (by omega) _))
      (le_of_eq (hc_v.1.trans hfRem_len)) hc_v.2
      hbp_len (fun bp hbp => ⟨(hbp_mem bp hbp).1, (hbp_mem bp hbp).2.1⟩)
      (fun bp hbp => ⟨(hbp_mem bp hbp).2.2.1, (hbp_mem bp hbp).2.2.2.1⟩)
      (fun bp hbp => (hbp_mem bp hbp).2.2.2.2)
      (decodeTauMask grc.gd.toSpec.σ.length mask)
  have hpad_ge : overhead innerBudgetsCW n ≤ (grc.pad.length : ℝ) := by
    change overhead innerBudgetsCW n ≤ ((groupPadTree n).length : ℝ)
    rw [show (groupPadTree n).length = groupPadLen n from List.length_replicate]
    exact overhead_le_groupPadLen hCW_nn (le_max_right _ _) n
  have hpad_req : ∀ mask < 2 ^ grc.gd.σCodes.length,
      requiredPadLen (buildNodeInputRaw grc.gd.toSpec grc.p grc.e_w grc.m grc.fRem
        (rOne (grc.p ^ (grc.e_w + 1)) grc.m) mc.basePairs (decodeTauMask grc.gd.toSpec.σ.length mask)) ≤
        grc.pad.length := by
    intro mask _
    have hlen_le_w := buildNodeInput_padLen_le_width grc.gd.toSpec grc.p grc.e_w grc.m grc.fRem
      (rOne (grc.p ^ (grc.e_w + 1)) grc.m) mc.basePairs (decodeTauMask grc.gd.toSpec.σ.length mask)
    have hw_ov : ((encode (buildNodeInput grc.gd.toSpec grc.p grc.e_w grc.m grc.fRem
        (rOne (grc.p ^ (grc.e_w + 1)) grc.m) mc.basePairs (decodeTauMask grc.gd.toSpec.σ.length mask))).width : ℝ) ≤
        overhead innerBudgetsCW n := (hcall mask).2.1
    have h1 : (requiredPadLen (buildNodeInputRaw grc.gd.toSpec grc.p grc.e_w grc.m grc.fRem
        (rOne (grc.p ^ (grc.e_w + 1)) grc.m) mc.basePairs (decodeTauMask grc.gd.toSpec.σ.length mask)) : ℝ) ≤
        ((encode (buildNodeInput grc.gd.toSpec grc.p grc.e_w grc.m grc.fRem
          (rOne (grc.p ^ (grc.e_w + 1)) grc.m) mc.basePairs (decodeTauMask grc.gd.toSpec.σ.length mask))).width : ℝ) :=
      Nat.cast_le.mpr hlen_le_w
    exact Nat.cast_le.mp ((h1.trans hw_ov).trans hpad_ge)
  refine ⟨⟨hp_prime.pos, hfRem_len, hew_pad, hk0_pad, hh0_pad, hdim_pad, hg_pad, hA_pad, hJ_pad, hV_pad,
      h2σ_pad, hpad_req, fun mask _ _ => (hcall mask).1⟩,
    fun mask _ _ => ⟨(hcall mask).2.1, (hcall mask).2.2.2, (hcall mask).2.2.1⟩⟩

set_option maxHeartbeats 400000 in
/-- Uniform `overhead C n` bit-tree width bound for `buildGroupRunCtx` across all valid `(q, j, σIdx)`! -/
theorem buildGroupRunCtx_width_le_overhead :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : QueryInput) (j σIdx : ℕ),
        let D := q.val.1
        let M := (Primary.projected D.val.val).2
        let n := ECIdentity.Rate.bits D.val.val.q
        let steps := oddSteps (YComp n) (dComp n) 0 M
        j < steps.length →
        σIdx < (gComp n + 2) ^ ((steps.getD j (1, 0)).2 + 1) →
        ((encode (buildGroupRunCtx D q.val.2 j σIdx)).width : ℝ) ≤ overhead C n := by
  let I : Type := { p : QueryInput × ℕ × ℕ //
    let D := p.1.val.1
    let M := (Primary.projected D.val.val).2
    let n := ECIdentity.Rate.bits D.val.val.q
    let steps := oddSteps (YComp n) (dComp n) 0 M
    p.2.1 < steps.length ∧ p.2.2 < (gComp n + 2) ^ ((steps.getD p.2.1 (1, 0)).2 + 1) }
  let X_i : I → Tree := fun i => encode (X_query i.val.1, (i.val.2.1, i.val.2.2))
  have hq : TraceCRT.BinaryPT.Sub X_query X_i (fun i => i.val.1) := P.of_raw (P.input X_i).raw.left
  have hj : P X_i (fun i => i.val.2.1) := P.of_raw (P.input X_i).raw.right.left
  have hσ : P X_i (fun i => i.val.2.2) := P.of_raw (P.input X_i).raw.right.right
  have hP := P_buildGroupRunCtx hq hj hσ (fun i => i.property.1)
  obtain ⟨_, k, hk_run⟩ := hP
  refine ⟨20 * (k : ℝ) + 40, by positivity, fun q j σIdx hj_lt hσ_lt => ?_⟩
  let i : I := ⟨(q, j, σIdx), ⟨hj_lt, hσ_lt⟩⟩
  have hw_out : (encode (buildGroupRunCtx q.val.1 q.val.2 j σIdx)).width ≤ ((X_i i).width + 2) ^ k := (hk_run i).out
  set wXi : ℕ := (X_i i).width with hwXi_def
  set D := q.val.1; set M := (Primary.projected D.val.val).2; set n := ECIdentity.Rate.bits D.val.val.q
  have hspec := outerQ0_spec D.val.property
  have hn900 : 900 ≤ n := hspec.2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hXq := X_query_width_le_overhead q
  have hj_w : ((encode j).width : ℝ) ≤ overhead 12 n := by
    rw [width_encode_nat]
    have hlen : (oddSteps (YComp n) (dComp n) 0 M).length ≤ 2 * dComp n := oddSteps_length _ _ _ _
    have hjsz : j.size ≤ 2 * dComp n := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    have hd_r : (dComp n : ℝ) ≤ 4 * √(n : ℝ) := dComp_eq hn1 ▸ d_le_four_sqrt hn4
    have hsq := sqrt_le_overhead_two hn4
    have h10 : (10 : ℝ) ≤ overhead 5 n := by simpa using nat_const_le_overhead hn4 (k := 10) (by decide)
    have h1 : ((j.size + 1 : ℕ) : ℝ) ≤ 10 * √(n : ℝ) := by
      have : (j.size : ℝ) ≤ 2 * (dComp n : ℝ) := by exact_mod_cast hjsz
      have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
      push_cast; linarith
    exact (h1.trans ((mul_le_mul h10 hsq (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq
      (overhead_mul 5 2 n))).trans (overhead_mono (by norm_num))
  have hσ_w : ((encode σIdx).width : ℝ) ≤ overhead 12 n := by
    rw [width_encode_nat]
    have hY1 : 1 < YComp n := by
      rw [YComp_eq hn1]; unfold SqrtTwelveRate.Y
      have := B_ge_five hn1
      have hg1 : 1 ≤ SqrtTwelveRate.g n := by
        unfold SqrtTwelveRate.g; have := a_ge_one hn1; have := tuning.dim_pos hn1
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) _)
    have hh_le : ((oddSteps (YComp n) (dComp n) 0 M).getD j (1, 0)).2 + 1 ≤ SqrtTwelveRate.d n := by
      rw [List.getD_eq_getElem _ _ hj_lt]
      have h2 := (oddSteps_props hY1 (dComp n) 0 M (List.getElem_mem hj_lt)).2.2.2.2
      have hd_eq : dComp n = SqrtTwelveRate.d n := dComp_eq hn1
      omega
    have hcnt := sectorChoicesCount_le_overhead hn900 hh_le
    have hσ_ov : (σIdx : ℝ) < overhead 20 n := by
      have h1 : (σIdx : ℝ) < (((gComp n + 2) ^ (((oddSteps (YComp n) (dComp n) 0 M).getD j (1, 0)).2 + 1) : ℕ) : ℝ) := by
        exact_mod_cast hσ_lt
      rw [gComp_eq hn1] at h1
      exact lt_of_lt_of_le h1 hcnt
    have hsz : σIdx.size ≤ Nat.ceil (20 * √(n : ℝ)) := by
      apply Nat.size_le.mpr
      have h1 : (σIdx : ℝ) < (2 : ℝ) ^ (Nat.ceil (20 * √(n : ℝ)) : ℕ) := by
        rw [← Real.rpow_natCast]
        exact lt_of_lt_of_le hσ_ov (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
      exact_mod_cast h1
    have hceil : (Nat.ceil (20 * √(n : ℝ)) : ℝ) < 20 * √(n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
    have h25 : (25 : ℝ) ≤ overhead 5 n := by simpa using nat_const_le_overhead hn4 (k := 25) (by decide)
    have h1 : ((σIdx.size + 1 : ℕ) : ℝ) ≤ 25 * √(n : ℝ) := by
      have : (σIdx.size : ℝ) ≤ (Nat.ceil (20 * √(n : ℝ)) : ℝ) := by exact_mod_cast hsz
      push_cast; linarith
    exact (h1.trans ((mul_le_mul h25 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq
      (overhead_mul 5 2 n))).trans (overhead_mono (by norm_num))
  have hXi_w : (wXi : ℝ) + 2 ≤ overhead 20 n := by
    have hpair : wXi = (X_query q).width + ((encode j).width + (encode σIdx).width + 1) + 1 := rfl
    have h4 : (4 : ℝ) ≤ overhead 12 n :=
      (by simpa using nat_const_le_overhead hn4 (k := 4) (by decide) : (4 : ℝ) ≤ overhead 5 n).trans
        (overhead_mono (by norm_num))
    have h4_8 : (4 : ℝ) ≤ overhead 8 n :=
      (by simpa using nat_const_le_overhead hn4 (k := 4) (by decide) : (4 : ℝ) ≤ overhead 5 n).trans
        (overhead_mono (by norm_num))
    rw [hpair]; push_cast
    calc ((X_query q).width : ℝ) + (((encode j).width : ℝ) + ((encode σIdx).width : ℝ) + 1) + 1 + 2
        ≤ 4 * overhead 12 n := by linarith
      _ ≤ overhead 8 n * overhead 12 n := mul_le_mul_of_nonneg_right h4_8 (overhead_pos _ _).le
      _ = overhead 20 n := by rw [overhead_mul]; norm_num
  have hpow : ((wXi + 2 : ℕ) : ℝ) ^ k ≤ overhead (20 * (k : ℝ)) n := by
    push_cast
    calc ((wXi : ℝ) + 2) ^ k ≤ (overhead 20 n) ^ k := pow_le_pow_left₀ (by positivity) hXi_w k
      _ = overhead (20 * (k : ℝ)) n := overhead_pow 20 n k
  exact ((by exact_mod_cast hw_out : ((encode (buildGroupRunCtx D q.val.2 j σIdx)).width : ℝ) ≤ ((wXi + 2 : ℕ) : ℝ) ^ k).trans hpow).trans
    (overhead_mono (by linarith))

end GroupCorrectAndBudgets

end Sqrt12.OuterQueryBuildPT

#print axioms Sqrt12.OuterQueryBuildPT.X_query_width_le_overhead
#print axioms Sqrt12.OuterQueryBuildPT.P_buildGroupRunCtx
#print axioms Sqrt12.OuterQueryBuildPT.buildGroupRunCtx_expCols_eq
#print axioms Sqrt12.OuterQueryBuildPT.buildGroupRunCtx_ok
#print axioms Sqrt12.OuterQueryBuildPT.buildGroupRunCtx_mask_budgets
#print axioms Sqrt12.OuterQueryBuildPT.buildGroupRunCtx_width_le_overhead
