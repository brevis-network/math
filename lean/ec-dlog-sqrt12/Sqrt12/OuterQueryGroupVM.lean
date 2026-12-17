import Sqrt12.OuterQueryGroupVM_P1
import Sqrt12.OuterQueryGroupVM_P2
import Sqrt12.OuterQueryGroupVM_P3
import Mathlib.Tactic

/-!
# Outer Single-Group Two-Zone Program Specification (`OuterQueryGroupVM`)

Thin assembly composing the three verified phase theorems:
- `grpPhase13_runs` (`OuterQueryGroupVM_P1`): Phases 1–3 (allocate `rs_work`, `groupUnitsFn`, allocate `rs_node`)
- `grpPhase4_runs` (`OuterQueryGroupVM_P2`): Phase 4 (`r = 0 .. N - 1` node loop with `maskLoopProg`)
- `grpPhase58_runs` (`OuterQueryGroupVM_P3`): Phases 5–8 (`postNodeLoopM`: Lagrange, lateDiv, accumulate, mod `p`)

into the exported `runGroupProg_runs` theorem.
-/

namespace Sqrt12.OuterQueryGroupVM

open Finset BigOperators Polynomial PowerSeries
open ECSolve ECSolve.Primary ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open ECIdentity ECIdentity.Rate ECIdentity.Uniqueness
open SqrtTwelveRate
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.SeriesOps
open Sqrt12.PadicLift Sqrt12.TateSphereBridge Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.GroupLayout Sqrt12.NodeInputBridge
open Sqrt12.SphereGroupExp Sqrt12.SphereRecovery
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM Sqrt12.DenomMemoVM
open Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterGroupPT Sqrt12.OuterNodeBuildPT Sqrt12.OuterFieldBridge
open Sqrt12.OuterVMKit Sqrt12.OuterBranchVM1 Sqrt12.OuterBranchVM2
open Sqrt12.OuterNodeEvalVM Sqrt12.OuterQueryHelpers Sqrt12.InnerMachine

section GroupProg

/-- **Sharp `TwoZoneProg.Runs` Resource Theorem for `runGroupProg`**!
Runs on `io ((encode (grc, c_tot)).bits ++ (arrayBits (mem_br.map encode) ++ (arrayBits (rs_tot.map encode) ++ s))) u`
and leaves `(c_tot', mem_br', rs_tot')` with `runGroupFn grc c_tot rs_tot mem_br = (c_tot', rs_tot', mem_br')`. -/
theorem runGroupProg_runs :
    ∃ C k : ℕ,
      ∀ (grc : GroupRunCtx) (_ : grc.Ok)
        (B_tot Mlen_br : ℕ) (c_tot : Ctrl) (rs_tot : List Row) (mem_br : List RingElem)
        (s u : Word) (W_node L_node S0_node : ℕ),
        let ctx_p : RingCtx := (grc.p, grc.fRem)
        let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
        let L := grc.K_deg + 1
        let N := grc.N
        let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
        ValidMemState ctx_p L B_tot Mlen_br (c_tot, rs_tot, mem_br) →
        grc.K_deg ≤ B_tot →
        -- Every valid `(r, mask)` inner call obeys `MaskCtx.Ok` and `(W_node, L_node, S0_node)` budgets:
        (∀ r < N,
          let st_b1 := (groupUnitsFn (grc.gui, (liftCtxCtrl ctx_w.1 c_tot, List.replicate L (mkZeroRow ctx_w), mem_br))).2
          let st_r := ((nodeEvalWriteStepFn grc)^[r] (0, (mkInitCtrl ctx_w N grc.p 0, List.replicate N (mkZeroRow ctx_w)), st_b1)).2.2
          let pairs_r := (evalNodeBasesFn ((mkGroupNodeEvalInput grc r, []), st_r)).1.2
          let mc_r := mkGroupMaskCtx grc pairs_r
          mc_r.Ok ∧
          ∀ mask < 2 ^ grc.gd.σCodes.length, tauMaskValidCodes grc.gd.σCodes mask = true →
            let inp := buildNodeInput grc.gd.toSpec grc.p grc.e_w grc.m grc.fRem (rOne ctx_w.1 grc.m)
              mc_r.basePairs (decodeTauMask grc.gd.toSpec.σ.length mask)
            (encode inp).width ≤ W_node ∧ innerTime inp ≤ L_node ∧ innerSpace inp ≤ S0_node) →
        let W_base := (encode grc).width + D_unit ctx_w (max B_tot B_nd) + W_node + 4
        let res := runGroupFn grc c_tot rs_tot mem_br
        runGroupProg.Runs
          (s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
            arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + C * (W_base + 2) ^ k)
          L_node
          (max S0_node (C * (W_base + 2) ^ k))
          (io ((encode (grc, c_tot)).bits ++ (arrayBits (mem_br.map encode) ++ (arrayBits (rs_tot.map encode) ++ s))) u)
          (io [] [])
          (io ((encode res.1).bits ++ (arrayBits (res.2.2.map encode) ++ (arrayBits (res.2.1.map encode) ++ s))) u)
          (io [] [])
          (C * ((Mlen_br + L + N + 1) * (L + 1) ^ 2 * (N + 1) + (N + 1) ^ 3 + (L + 1) * (Mlen_br + N + L + 1)) *
            (2 ^ grc.gd.σCodes.length + 1) * (W_base + 2) ^ k)
          (N * 2 ^ grc.gd.σCodes.length) := by
  obtain ⟨C1, k1, hP1⟩ := grpPhase13_runs
  obtain ⟨C2, k2, hP2⟩ := grpPhase4_runs
  obtain ⟨C3, k3, hP3⟩ := grpPhase58_runs
  let kOut := max k1 (max k2 k3)
  let COut := C1 + C2 + C3
  refine ⟨COut, kOut, fun grc hok B_tot Mlen_br c_tot rs_tot mem_br s u W_node L_node S0_node hv hK_Btot hNodes => ?_⟩
  let ctx_p : RingCtx := (grc.p, grc.fRem)
  let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
  let L := grc.K_deg + 1
  let N := grc.N
  let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
  let W_base := (encode grc).width + D_unit ctx_w (max B_tot B_nd) + W_node + 4
  let P_out := (W_base + 2) ^ kOut
  have hbase : 1 ≤ W_base + 2 := by omega
  have hp1 : (W_base + 2) ^ k1 ≤ P_out := Nat.pow_le_pow_right hbase (le_max_left _ _)
  have hp2 : (W_base + 2) ^ k2 ≤ P_out := Nat.pow_le_pow_right hbase ((le_max_left _ _).trans (le_max_right _ _))
  have hp3 : (W_base + 2) ^ k3 ≤ P_out := Nat.pow_le_pow_right hbase ((le_max_right _ _).trans (le_max_right _ _))
  have hC1 : C1 * (W_base + 2) ^ k1 ≤ COut * P_out := Nat.mul_le_mul (by dsimp only [COut]; omega) hp1
  have hC2 : C2 * (W_base + 2) ^ k2 ≤ COut * P_out := Nat.mul_le_mul (by dsimp only [COut]; omega) hp2
  have hC3 : C3 * (W_base + 2) ^ k3 ≤ COut * P_out := Nat.mul_le_mul (by dsimp only [COut]; omega) hp3
  have h1 := hP1 grc hok B_tot Mlen_br c_tot rs_tot mem_br s u W_node L_node S0_node hv hK_Btot
  have h2 := hP2 grc hok B_tot Mlen_br c_tot rs_tot mem_br s u W_node L_node S0_node hv hK_Btot hNodes
  have h3 := hP3 grc hok B_tot Mlen_br c_tot rs_tot mem_br s u W_node L_node S0_node hv hK_Btot
  unfold runGroupProg
  refine (TwoZoneProg.seq_runs (TwoZoneProg.seq_runs h1 h2) h3).mono ?_ ?_ ?_ ?_ ?_
  · exact max_le (max_le (Nat.add_le_add_left hC1 _) (Nat.add_le_add_left hC2 _)) (Nat.add_le_add_left hC3 _)
  · exact max_le (max_le le_rfl le_rfl) le_rfl
  · exact max_le (max_le (max_le (le_max_left _ _) (hC1.trans (le_max_right _ _)))
      (max_le (le_max_left _ _) (hC2.trans (le_max_right _ _))))
      (max_le (le_max_left _ _) (hC3.trans (le_max_right _ _)))
  · set F := (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (N + 1) + (N + 1) ^ 3 + (L + 1) * (Mlen_br + N + L + 1)
    set E := 2 ^ grc.gd.σCodes.length + 1
    have hE1 : 1 ≤ E := Nat.le_add_left 1 _
    have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
    have hT1 : C1 * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (W_base + 2) ^ k1 ≤ C1 * F * E * P_out := by
      have hf1 : (Mlen_br + L + N + 1) * (L + 1) ^ 2 ≤ F := by
        have h := Nat.le_mul_of_pos_right ((Mlen_br + L + N + 1) * (L + 1) ^ 2) hN1
        dsimp only [F]; omega
      have h1a : C1 * ((Mlen_br + L + N + 1) * (L + 1) ^ 2) ≤ C1 * F * E :=
        (Nat.mul_le_mul_left C1 hf1).trans (Nat.le_mul_of_pos_right _ hE1)
      have h1b := Nat.mul_le_mul h1a hp1
      simpa only [mul_assoc] using h1b
    have hT2 : C2 * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (N + 1) * E * (W_base + 2) ^ k2 ≤ C2 * F * E * P_out := by
      have hf2 : (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (N + 1) ≤ F := by dsimp only [F]; omega
      have h2a := Nat.mul_le_mul_right E (Nat.mul_le_mul_left C2 hf2)
      have h2b := Nat.mul_le_mul h2a hp2
      simpa only [mul_assoc] using h2b
    have hT3 : C3 * ((N + 1) ^ 3 + (L + 1) * (Mlen_br + N + L + 1) + (Mlen_br + L + N + 1)) * (W_base + 2) ^ k3 ≤
        C3 * F * E * P_out := by
      have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
      have hM : Mlen_br + L + N + 1 ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (N + 1) :=
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL1)).trans (Nat.le_mul_of_pos_right _ hN1)
      have hf3 : (N + 1) ^ 3 + (L + 1) * (Mlen_br + N + L + 1) + (Mlen_br + L + N + 1) ≤ F := by
        dsimp only [F]; omega
      have h3a : C3 * ((N + 1) ^ 3 + (L + 1) * (Mlen_br + N + L + 1) + (Mlen_br + L + N + 1)) ≤ C3 * F * E :=
        (Nat.mul_le_mul_left C3 hf3).trans (Nat.le_mul_of_pos_right _ hE1)
      have h3b := Nat.mul_le_mul h3a hp3
      simpa only [mul_assoc] using h3b
    have hdist : COut * F * E * P_out = C1 * F * E * P_out + C2 * F * E * P_out + C3 * F * E * P_out := by
      dsimp only [COut]; ring
    exact hdist.symm ▸ Nat.add_le_add (Nat.add_le_add hT1 hT2) hT3
  · omega

end GroupProg

end Sqrt12.OuterQueryGroupVM

#print axioms Sqrt12.OuterQueryGroupVM.runGroupProg_runs
