import Sqrt12.OuterQueryGroupVM1
import Mathlib.Tactic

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

section GroupPhase13

set_option maxHeartbeats 800000 in
private theorem grpPhase13_runs_aux :
    ∃ C k : ℕ,
      ∀ (grc : GroupRunCtx) (_ : grc.Ok)
        (B_tot Mlen_br : ℕ) (c_tot : Ctrl) (rs_tot : List Row) (mem_br : List RingElem)
        (s u : Word) (W_node L_node S0_node : ℕ)
        (res_b1 : GroupUnitsInput × MemState),
        let ctx_p : RingCtx := (grc.p, grc.fRem)
        let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
        let L := grc.K_deg + 1
        let N := grc.N
        let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
        let W_base := (encode grc).width + D_unit ctx_w (max B_tot B_nd) + W_node + 4
        let c_work0 := liftCtxCtrl ctx_w.1 c_tot
        let rs_work0 := List.replicate L (mkZeroRow ctx_w)
        let st_b1 := res_b1.2
        let c_node0 := mkInitCtrl ctx_w N grc.p 0
        let rs_node0 := List.replicate N (mkZeroRow ctx_w)
        let s_rsTot := arrayBits (rs_tot.map encode) ++ s
        let nd0 : ℕ × (Ctrl × List Row) × MemState := (0, (c_node0, rs_node0), st_b1)
        let hdr0 : NodeLoopHdr := ((grc, c_tot), (nd0.1, (nd0.2.1.1, nd0.2.2.1)))
        let rest0 : Word := arrayBits (nd0.2.1.2.map encode) ++
          (arrayBits (nd0.2.2.2.1.map encode) ++ (arrayBits (nd0.2.2.2.2.map encode) ++ s_rsTot))
        groupUnitsFn (grc.gui, (c_work0, rs_work0, mem_br)) = res_b1 →
        ValidMemState ctx_p L B_tot Mlen_br (c_tot, rs_tot, mem_br) →
        grc.K_deg ≤ B_tot →
        (TwoZoneProg.liftR (inner := innerMachine)
          (grpAllocWorkM.seq (unpairTag.seq (stash.seq (allocArrayMachine.seq (restore.seq
            (grpStartB1M.seq (unpairTag.seq (stash.seq (groupUnitsM.seq (restore.seq (pairTag.seq
              (grpAllocNodeM.seq (unpairTag.seq (stash.seq (allocArrayMachine.seq restore)))))))))))))))).Runs
          (s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
            arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + C * (W_base + 2) ^ k)
          L_node
          (max S0_node (C * (W_base + 2) ^ k))
          (io ((encode (grc, c_tot)).bits ++ (arrayBits (mem_br.map encode) ++ s_rsTot)) u) (io [] [])
          (io ((encode hdr0).bits ++ rest0) u) (io [] [])
          (C * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (W_base + 2) ^ k) 0 := by
  obtain ⟨k_aw, hM_aw⟩ := Classical.choose_spec (P_spaceRuns_tight P_grpAllocWork)
  obtain ⟨k_sb, hM_sb⟩ := Classical.choose_spec (P_spaceRuns_tight P_grpStartB1)
  obtain ⟨k_an, hM_an⟩ := Classical.choose_spec (P_spaceRuns_tight P_grpAllocNode)
  obtain ⟨C_al, k_al, hAlloc⟩ := allocArray_space
  obtain ⟨C_gu, k_gu, hM_gu⟩ := Classical.choose_spec groupUnitsFn_nodeMemStep.rel
  let kPT := k_aw + k_sb + k_an
  let kVM := k_al + k_gu
  let kMax := kPT + kVM + 2
  let Csum := C_al + C_gu + 500
  let kOut := 4 * kMax + 20
  let COut := 1000 * Csum * 4 ^ (kMax + 4)
  refine ⟨COut, kOut, fun grc hok B_tot Mlen_br c_tot rs_tot mem_br s u W_node L_node S0_node res_b1 eb1 hv _ => ?_⟩
  rcases res_b1 with ⟨gui_b1, st_b1⟩
  let ctx_p : RingCtx := (grc.p, grc.fRem)
  let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
  let L := grc.K_deg + 1
  let N := grc.N
  let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
  let B_all := max B_tot B_nd
  let W_base := (encode grc).width + D_unit ctx_w B_all + W_node + 4
  let P_big := (W_base + 2) ^ kOut
  let S_tot := s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
    arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + COut * P_big
  let s_rsTot := arrayBits (rs_tot.map encode) ++ s
  have hp_le_M0 : grc.p ≤ ctx_w.1 := Nat.le_self_pow (Nat.succ_ne_zero _) grc.p
  have hctx_w : ValidRingCtx ctx_w := validRingCtx_lift hv.1.1.2.1
  have hWb_ge4 : 4 ≤ W_base := by dsimp only [W_base]; omega
  have hW2_ge6 : 6 ≤ W_base + 2 := by omega
  have hDu_p_le_w : D_unit ctx_p B_tot ≤ D_unit ctx_w B_all := by
    have hszp : grc.p.size ≤ ctx_w.1.size := Nat.size_le_size hp_le_M0
    have h1 : elemWidthBound ctx_p ≤ elemWidthBound ctx_w := by
      unfold elemWidthBound
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by change grc.p.size + 2 ≤ ctx_w.1.size + 2; omega)) 1
    have h2 : rowWidthBound ctx_p ≤ rowWidthBound ctx_w := by
      unfold rowWidthBound numSlots; omega
    have h3 : ctrlWidthBound ctx_p B_tot ≤ ctrlWidthBound ctx_w B_all := by
      unfold ctrlWidthBound ctxWidthBound numIRegs numSRegs
      have hs1 : B_tot.size ≤ B_all.size := Nat.size_le_size (le_max_left B_tot B_nd)
      have hmul : ctx_p.2.length * (ctx_p.1.size + 1) ≤ ctx_w.2.length * (ctx_w.1.size + 1) :=
        Nat.mul_le_mul_left ctx_p.2.length (by change grc.p.size + 1 ≤ ctx_w.1.size + 1; omega)
      have hsz' : ctx_p.1.size ≤ ctx_w.1.size := hszp
      omega
    unfold D_unit; omega
  have hDu_nd_le : D_unit ctx_w B_nd ≤ D_unit ctx_w B_all := by
    have h1 : ctrlWidthBound ctx_w B_nd ≤ ctrlWidthBound ctx_w B_all := by
      unfold ctrlWidthBound numIRegs
      have : B_nd.size ≤ B_all.size := Nat.size_le_size (le_max_right B_tot B_nd); omega
    unfold D_unit; omega
  have hDu_tot_le : D_unit ctx_w B_tot ≤ D_unit ctx_w B_all := by
    have h1 : ctrlWidthBound ctx_w B_tot ≤ ctrlWidthBound ctx_w B_all := by
      unfold ctrlWidthBound numIRegs
      have : B_tot.size ≤ B_all.size := Nat.size_le_size (le_max_left B_tot B_nd); omega
    unfold D_unit; omega
  have hWb_le_pow : ∀ {v e : ℕ}, v ≤ 20 * W_base → e ≤ kMax + 2 →
      (v + 2) ^ e ≤ 4 ^ (kMax + 4) * P_big := by
    intro v e hv_le he_le
    have h1 : v + 2 ≤ 20 * (W_base + 2) := by omega
    have h2 : 20 ≤ (W_base + 2) ^ 2 := by nlinarith only [hW2_ge6]
    have h3 : (v + 2) ^ e ≤ ((W_base + 2) ^ 3) ^ e := by
      refine (Nat.pow_le_pow_left h1 e).trans (Nat.pow_le_pow_left ?_ e)
      rw [pow_succ]; exact Nat.mul_le_mul_right _ h2
    rw [← pow_mul] at h3
    exact h3.trans ((Nat.pow_le_pow_right (by omega) (by dsimp only [kOut]; omega)).trans
      (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))))
  have hP_pos : 1 ≤ P_big := Nat.one_le_pow _ _ (by omega)
  have hW_le_P : W_base ≤ P_big := (Nat.le_add_right W_base 2).trans (Nat.le_self_pow (by dsimp only [kOut]; omega) _)
  have hW2_le_4P : 200 * W_base + 200 ≤ 4 ^ (kMax + 4) * P_big := by
    have h4 : 256 ≤ 4 ^ (kMax + 4) := (by decide : 256 ≤ 4 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hmul : 256 * P_big ≤ 4 ^ (kMax + 4) * P_big := Nat.mul_le_mul_right P_big h4
    omega
  have hCsum_le_COut : 50 * (Csum * (4 ^ (kMax + 4) * P_big)) ≤ COut * P_big := by
    dsimp only [COut]
    simp only [← mul_assoc]
    exact Nat.mul_le_mul_right P_big (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Csum (by decide)))
  have h4P_le_Csum : 4 ^ (kMax + 4) * P_big ≤ Csum * (4 ^ (kMax + 4) * P_big) :=
    Nat.le_mul_of_pos_left _ (by dsimp only [Csum]; omega)
  let A_arr := arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
    arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + s.length + u.length
  let K_big := Csum * (4 ^ (kMax + 4) * P_big)
  have hS_max : ∀ {a b c : ℕ}, a ≤ A_arr + 25 * K_big → b ≤ A_arr + 25 * K_big → c ≤ 25 * K_big →
      max a b + c ≤ S_tot := by
    intro a b c ha hb hc; dsimp only [S_tot, A_arr, K_big] at ha hb hc ⊢
    rcases le_total a b with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> linarith only [ha, hb, hc, hCsum_le_COut]
  have hS_max2 : ∀ {a b c d : ℕ}, a ≤ A_arr + 25 * K_big → b ≤ A_arr + 25 * K_big → c + d ≤ 25 * K_big →
      max a b + c + d ≤ S_tot := by
    intro a b c d ha hb hc; dsimp only [S_tot, A_arr, K_big] at ha hb hc ⊢
    rcases le_total a b with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> linarith only [ha, hb, hc, hCsum_le_COut]
  have hS_max0 : ∀ {a b : ℕ}, a ≤ A_arr + 25 * K_big → b ≤ A_arr + 25 * K_big →
      max a b ≤ S_tot := by
    intro a b ha hb; dsimp only [S_tot, A_arr, K_big] at ha hb ⊢
    have hK0 : 0 ≤ Csum * (4 ^ (kMax + 4) * P_big) := Nat.zero_le _
    rcases le_total a b with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> linarith only [ha, hb, hCsum_le_COut, hK0]
  have hS_addmax : ∀ {a b c d : ℕ}, a + b + d ≤ A_arr + 50 * K_big → a + c + d ≤ A_arr + 50 * K_big →
      a + max b c + d ≤ S_tot := by
    intro a b c d h1 h2; dsimp only [S_tot, A_arr, K_big] at h1 h2 ⊢
    rcases le_total b c with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> linarith only [h1, h2, hCsum_le_COut]
  have hS_lin : ∀ {x : ℕ}, x ≤ A_arr + 50 * K_big → x ≤ S_tot := by
    intro x hx; dsimp only [S_tot, A_arr, K_big] at hx ⊢; linarith only [hx, hCsum_le_COut]
  have hrsTot_len : (arrayBits (rs_tot.map encode)).length ≤ arrayWidthBound ctx_p L :=
    arrayBits_rows_length_le hv.1.2.1 hv.1.2.2
  have hmem_v_w : ∀ e ∈ mem_br, ValidElem ctx_w e := fun e he => validElem_lift (hv.2.2.1 e he)
  have hmem_in_len : (arrayBits (mem_br.map encode)).length ≤ memWidthBound ctx_w Mlen_br :=
    arrayBits_mem_length_le hv.2.1 hmem_v_w
  -- Initial lifted work state & Stage B1 (`groupUnitsFn`)
  let c_work0 := liftCtxCtrl ctx_w.1 c_tot
  let rs_work0 := List.replicate L (mkZeroRow ctx_w)
  have hv_w0 : ValidMemState ctx_w L B_tot Mlen_br (c_work0, rs_work0, mem_br) := by
    have hvl := validMemState_liftCtx (e := grc.e_w) hv
    exact ⟨⟨hvl.1.1, by simp [rs_work0], fun r hr => by
        rw [List.mem_replicate] at hr; rw [hr.2]; exact validRow_mkZeroRow hctx_w⟩,
      hvl.2.1, hvl.2.2.1, hvl.2.2.2⟩
  have hgrc_enc : (encode grc).width =
      (((encode grc.p).width + (encode grc.e_w).width + 1) + ((encode grc.m).width + (encode grc.fRem).width + 1) + 1) +
      ((((encode grc.s).width + (encode grc.K_deg).width + 1) + ((encode grc.N).width + (encode grc.dInv).width + 1) + 1) +
       (((encode grc.gd).width + (encode grc.gui).width + 1) +
        (((encode grc.unitSlots).width + (encode grc.expCols).width + 1) +
         ((encode grc.cEList).width + ((encode grc.univBasis).width + (encode grc.pad).width + 1) + 1) + 1) + 1) + 1) + 1 := rfl
  have hgui_w : (encode grc.gui).width ≤ (encode grc).width := by omega
  have hvp_b1 := groupUnitsFn_nodeMemStep.vp ctx_w L B_tot Mlen_br (encode grc).width grc.gui
    (c_work0, rs_work0, mem_br) hv_w0 hgui_w
  rw [eb1] at hvp_b1
  have hv_b1 : ValidMemState ctx_w L B_tot Mlen_br st_b1 := hvp_b1.1
  have hgui_b1_w : (encode gui_b1).width ≤ (encode grc).width := hvp_b1.2
  -- Initial `rs_node`
  let c_node0 := mkInitCtrl ctx_w N grc.p 0
  let rs_node0 := List.replicate N (mkZeroRow ctx_w)
  have hv_nd0 : ValidState ctx_w N B_nd c_node0 rs_node0 :=
    ⟨validCtrl_mkInitCtrl hctx_w (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) (Nat.zero_le _),
     by simp [rs_node0], fun r hr => by rw [List.mem_replicate] at hr; rw [hr.2]; exact validRow_mkZeroRow hctx_w⟩
  have hct_w : (encode c_tot).width ≤ D_unit ctx_w B_all :=
    (width_encode_ctrl_le hv.1.1).trans ((ctrlWidth_le_dunit ctx_p B_tot).trans hDu_p_le_w)
  have hcw0_w : (encode c_work0).width ≤ D_unit ctx_w B_all :=
    (width_encode_ctrl_le hv_w0.1.1).trans ((ctrlWidth_le_dunit ctx_w B_tot).trans hDu_tot_le)
  have hb1c_w : (encode st_b1.1).width ≤ D_unit ctx_w B_all :=
    (width_encode_ctrl_le hv_b1.1.1).trans ((ctrlWidth_le_dunit ctx_w B_tot).trans hDu_tot_le)
  have hnd0_w : (encode c_node0).width ≤ D_unit ctx_w B_all :=
    (width_encode_ctrl_le hv_nd0.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
  have hN_sz : N.size ≤ D_unit ctx_w B_all := by
    have h1 : N ≤ B_all := (le_max_left _ _).trans (le_max_right _ _)
    have h2 := Nat.size_le_size h1
    unfold D_unit ctrlWidthBound numIRegs; omega
  have hL_sz : L.size ≤ D_unit ctx_w B_all := by
    have h1 : L ≤ B_all := hok.2.2.2.2.1.trans ((le_max_left _ _).trans (le_max_right _ _))
    have h2 := Nat.size_le_size h1
    unfold D_unit ctrlWidthBound numIRegs; omega
  let nd0 : ℕ × (Ctrl × List Row) × MemState := (0, (c_node0, rs_node0), st_b1)
  let hdr0 : NodeLoopHdr := ((grc, c_tot), (nd0.1, (nd0.2.1.1, nd0.2.2.1)))
  let rest0 : Word := arrayBits (nd0.2.1.2.map encode) ++
    (arrayBits (nd0.2.2.2.1.map encode) ++ (arrayBits (nd0.2.2.2.2.map encode) ++ s_rsTot))
  let tail0 := arrayBits (mem_br.map encode) ++ s_rsTot
  let tail1 := arrayBits (rs_work0.map encode) ++ tail0
  let tail2 := arrayBits (st_b1.2.1.map encode) ++ (arrayBits (st_b1.2.2.map encode) ++ s_rsTot)
  have hrw0_len : (arrayBits (rs_work0.map encode)).length ≤ arrayWidthBound ctx_w L :=
    arrayBits_rows_length_le hv_w0.1.2.1 hv_w0.1.2.2
  have hb1_rs_len : (arrayBits (st_b1.2.1.map encode)).length ≤ arrayWidthBound ctx_w L :=
    arrayBits_rows_length_le hv_b1.1.2.1 hv_b1.1.2.2
  have hb1_mem_len : (arrayBits (st_b1.2.2.map encode)).length ≤ memWidthBound ctx_w Mlen_br :=
    arrayBits_mem_length_le hv_b1.2.1 hv_b1.2.2.1
  have hnd0_len : (arrayBits (rs_node0.map encode)).length ≤ arrayWidthBound ctx_w N :=
    arrayBits_rows_length_le hv_nd0.2.1 hv_nd0.2.2
  have hrow0_w : (encode (mkZeroRow ctx_w)).width ≤ rowWidthBound ctx_w :=
    width_encode_row_le (validRow_mkZeroRow hctx_w)
  have hraw1 := hM_aw (⟨grc, hok⟩, c_tot) tail0 u
  have hraw2 := unpairTag_space (encode (grc, c_tot)) (encode (L, encode (mkZeroRow ctx_w))) tail0 u
  have hraw3 := stash_space (encode (grc, c_tot)) ((encode (L, encode (mkZeroRow ctx_w))).bits ++ tail0) u
  have hraw4 := hAlloc L (encode (mkZeroRow ctx_w)) tail0 ((encode (grc, c_tot)).bits ++ u)
  have hmap_rw0 : List.replicate L (encode (mkZeroRow ctx_w)) = rs_work0.map encode := by simp [rs_work0]
  rw [hmap_rw0] at hraw4
  have hraw5 := restore_space (encode (grc, c_tot)) tail1 u
  have hraw6 := hM_sb (⟨grc, hok⟩, c_tot) tail1 u
  have hraw7 := unpairTag_space (encode (grc, c_tot)) (encode (grc.gui, c_work0)) tail1 u
  have hraw8 := stash_space (encode (grc, c_tot)) ((encode (grc.gui, c_work0)).bits ++ tail1) u
  have hraw9 := hM_gu ctx_w L B_tot Mlen_br (encode grc).width grc.gui (c_work0, rs_work0, mem_br)
    s_rsTot ((encode (grc, c_tot)).bits ++ u) hv_w0 hgui_w
  rw [eb1] at hraw9
  have hraw10 := restore_space (encode (grc, c_tot)) ((encode (gui_b1, st_b1.1)).bits ++ tail2) u
  have hraw11 := pairTag_space (encode (grc, c_tot)) (encode (gui_b1, st_b1.1)) tail2 u
  have hraw12 := hM_an ((⟨grc, hok⟩, c_tot), (gui_b1, st_b1.1)) tail2 u
  have hraw13 := unpairTag_space (encode hdr0) (encode (N, encode (mkZeroRow ctx_w))) tail2 u
  have hraw14 := stash_space (encode hdr0) ((encode (N, encode (mkZeroRow ctx_w))).bits ++ tail2) u
  have hraw15 := hAlloc N (encode (mkZeroRow ctx_w)) tail2 ((encode hdr0).bits ++ u)
  have hmap_nd0 : List.replicate N (encode (mkZeroRow ctx_w)) = rs_node0.map encode := by simp [rs_node0]
  rw [hmap_nd0] at hraw15
  have hraw16 := restore_space (encode hdr0) rest0 u
  have hw_gc : (encode (grc, c_tot)).width ≤ 3 * W_base := by
    change (encode grc).width + (encode c_tot).width + 1 ≤ 3 * W_base; omega
  have hw_st0 : (encode hdr0).width ≤ 8 * W_base := by
    change ((encode grc).width + (encode c_tot).width + 1) +
      ((encode (0 : ℕ)).width + ((encode c_node0).width + (encode st_b1.1).width + 1) + 1) + 1 ≤ 8 * W_base
    rw [width_encode_nat]; simp only [Nat.size_zero]; omega
  have hw_pb1 : (encode ((grc, c_tot), (gui_b1, st_b1.1))).width ≤ 6 * W_base := by
    change ((encode grc).width + (encode c_tot).width + 1) +
      ((encode gui_b1).width + (encode st_b1.1).width + 1) + 1 ≤ 6 * W_base; omega
  have hpow_aw : ((encode (grc, c_tot)).width + 2) ^ k_aw ≤ 4 ^ (kMax + 4) * P_big :=
    hWb_le_pow (by omega) (by dsimp only [kMax, kPT]; omega)
  have hpow_sb : ((encode (grc, c_tot)).width + 2) ^ k_sb ≤ 4 ^ (kMax + 4) * P_big :=
    hWb_le_pow (by omega) (by dsimp only [kMax, kPT]; omega)
  have hpow_an : ((encode ((grc, c_tot), (gui_b1, st_b1.1))).width + 2) ^ k_an ≤ 4 ^ (kMax + 4) * P_big :=
    hWb_le_pow (by omega) (by dsimp only [kMax, kPT]; omega)
  have hpow_al1 : (L.size + (encode (mkZeroRow ctx_w)).width + 2) ^ k_al ≤ 4 ^ (kMax + 4) * P_big :=
    hWb_le_pow (by have := rowWidth_le_dunit ctx_w B_all; dsimp only [W_base]; omega) (by dsimp only [kMax, kVM]; omega)
  have hpow_al2 : (N.size + (encode (mkZeroRow ctx_w)).width + 2) ^ k_al ≤ 4 ^ (kMax + 4) * P_big :=
    hWb_le_pow (by have := rowWidth_le_dunit ctx_w B_all; dsimp only [W_base]; omega) (by dsimp only [kMax, kVM]; omega)
  have hpow_gu : (D_unit ctx_w B_tot + (encode grc).width + 2) ^ k_gu ≤ 4 ^ (kMax + 4) * P_big :=
    hWb_le_pow (by dsimp only [W_base]; omega) (by dsimp only [kMax, kVM]; omega)
  have hfac_pos : 1 ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L))
  have h1 : (encode (L, encode (mkZeroRow ctx_w))).width ≤ 3 * W_base := by
    change (encode L).width + (encode (mkZeroRow ctx_w)).width + 1 ≤ 3 * W_base
    rw [width_encode_nat]; have := rowWidth_le_dunit ctx_w B_all; dsimp only [W_base]; omega
  have h2 : (encode (N, encode (mkZeroRow ctx_w))).width ≤ 3 * W_base := by
    change (encode N).width + (encode (mkZeroRow ctx_w)).width + 1 ≤ 3 * W_base
    rw [width_encode_nat]; have := rowWidth_le_dunit ctx_w B_all; dsimp only [W_base]; omega
  have h3 : (encode (grc.gui, c_work0)).width ≤ 3 * W_base := by
    change (encode grc.gui).width + (encode c_work0).width + 1 ≤ 3 * W_base; omega
  have h4 : (encode (gui_b1, st_b1.1)).width ≤ 3 * W_base := by
    change (encode gui_b1).width + (encode st_b1.1).width + 1 ≤ 3 * W_base; omega
  have h5 : L * (2 * (encode (mkZeroRow ctx_w)).width + 1) + 1 ≤ arrayWidthBound ctx_w L := by
    unfold arrayWidthBound; exact Nat.succ_le_succ (Nat.mul_le_mul_left L (by omega))
  have h6 : N * (2 * (encode (mkZeroRow ctx_w)).width + 1) + 1 ≤ arrayWidthBound ctx_w N := by
    unfold arrayWidthBound; exact Nat.succ_le_succ (Nat.mul_le_mul_left N (by omega))
  have h7 : C_al * (L.size + (encode (mkZeroRow ctx_w)).width + 2) ^ k_al ≤ Csum * (4 ^ (kMax + 4) * P_big) :=
    Nat.mul_le_mul (by dsimp only [Csum]; omega) hpow_al1
  have h8 : C_al * (N.size + (encode (mkZeroRow ctx_w)).width + 2) ^ k_al ≤ Csum * (4 ^ (kMax + 4) * P_big) :=
    Nat.mul_le_mul (by dsimp only [Csum]; omega) hpow_al2
  have h9 : C_gu * (D_unit ctx_w B_tot + (encode grc).width + 2) ^ k_gu ≤ Csum * (4 ^ (kMax + 4) * P_big) :=
    Nat.mul_le_mul (by dsimp only [Csum]; omega) hpow_gu
  have htail0 : tail0.length ≤ memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s.length := by
    simp only [tail0, s_rsTot, List.length_append]; linarith only [hmem_in_len, hrsTot_len]
  have htail1 : tail1.length ≤ arrayWidthBound ctx_w L + memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s.length := by
    simp only [tail1, List.length_append]; linarith only [hrw0_len, htail0]
  have htail2 : tail2.length ≤ arrayWidthBound ctx_w L + memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s.length := by
    simp only [tail2, s_rsTot, List.length_append]; linarith only [hb1_rs_len, hb1_mem_len, hrsTot_len]
  have hrest0 : rest0.length ≤ arrayWidthBound ctx_w N + arrayWidthBound ctx_w L + memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s.length := by
    simp only [rest0, nd0, s_rsTot, List.length_append]
    linarith only [hnd0_len, hb1_rs_len, hb1_mem_len, hrsTot_len]
  have hs1 := to_S S_tot hraw1 (by refine hS_max ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_gc, htail0, hpow_aw, hW2_le_4P, h4P_le_Csum])
  have hs2 := to_S S_tot hraw2 (by refine hS_max0 ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_gc, h1, htail0, hW2_le_4P, h4P_le_Csum])
  have hs3 := to_S S_tot hraw3 (by simp only [List.length_append, Tree.bits_length]; refine hS_max2 ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_gc, h1, htail0, hW2_le_4P, h4P_le_Csum])
  have hs4 := to_S S_tot hraw4 (by simp only [List.length_append, Tree.bits_length]; refine hS_addmax ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_gc, h5, h7, htail0, hW2_le_4P, h4P_le_Csum])
  have hs5 := to_S S_tot hraw5 (by refine hS_max2 ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_gc, htail1, hW2_le_4P, h4P_le_Csum])
  have hs6 := to_S S_tot hraw6 (by refine hS_max ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_gc, htail1, hpow_sb, hW2_le_4P, h4P_le_Csum])
  have hs7 := to_S S_tot hraw7 (by refine hS_max0 ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_gc, h3, htail1, hW2_le_4P, h4P_le_Csum])
  have hs8 := to_S S_tot hraw8 (by simp only [List.length_append, Tree.bits_length]; refine hS_max2 ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_gc, h3, htail1, hW2_le_4P, h4P_le_Csum])
  have hs9 := to_S S_tot hraw9 (by simp only [s_rsTot, List.length_append, Tree.bits_length]; refine hS_lin ?_; dsimp only [A_arr, K_big]; linarith only [hrsTot_len, hw_gc, h9, hW2_le_4P, h4P_le_Csum])
  have hs10 := to_S S_tot hraw10 (by simp only [List.length_append, Tree.bits_length]; refine hS_max2 ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_gc, h4, htail2, hW2_le_4P, h4P_le_Csum])
  have hs11 := to_S S_tot hraw11 (by refine hS_max0 ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_gc, h4, htail2, hW2_le_4P, h4P_le_Csum])
  have hs12 := to_S S_tot hraw12 (by refine hS_max ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_pb1, htail2, hpow_an, hW2_le_4P, h4P_le_Csum])
  have hs13 := to_S S_tot hraw13 (by refine hS_max0 ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_st0, h2, htail2, hW2_le_4P, h4P_le_Csum])
  have hs14 := to_S S_tot hraw14 (by simp only [List.length_append, Tree.bits_length]; refine hS_max2 ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_st0, h2, htail2, hW2_le_4P, h4P_le_Csum])
  have hs15 := to_S S_tot hraw15 (by simp only [List.length_append, Tree.bits_length]; refine hS_addmax ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_st0, h6, h8, htail2, hW2_le_4P, h4P_le_Csum])
  have hs16 := to_S S_tot hraw16 (by refine hS_max2 ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_st0, hrest0, hW2_le_4P, h4P_le_Csum])
  have hseq := seq_S hs1 (seq_S hs2 (seq_S hs3 (seq_S hs4
    (seq_S hs5 (seq_S hs6 (seq_S hs7 (seq_S hs8
      (seq_S hs9 (seq_S hs10 (seq_S hs11 (seq_S hs12
        (seq_S hs13 (seq_S hs14 (seq_S hs15 hs16))))))))))))))
  have hTr := TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_node) hseq
  refine hTr.mono le_rfl le_rfl (by rw [width_io_two]; exact Nat.zero_le _) ?_ le_rfl
  have hQ1 : C_al * (L + 1) * (L.size + (encode (mkZeroRow ctx_w)).width + 2) ^ k_al ≤
      C_al * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (kMax + 4) * P_big := by
    have h1' : L + 1 ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)))
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left C_al h1') hpow_al1
    simpa only [mul_assoc] using hmul
  have hQ2 : C_al * (N + 1) * (N.size + (encode (mkZeroRow ctx_w)).width + 2) ^ k_al ≤
      C_al * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (kMax + 4) * P_big := by
    have h1' : N + 1 ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)))
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left C_al h1') hpow_al2
    simpa only [mul_assoc] using hmul
  have hQ3 : C_gu * (Mlen_br + L + 1) * (L + 1) ^ 2 * (D_unit ctx_w B_tot + (encode grc).width + 2) ^ k_gu ≤
      C_gu * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (kMax + 4) * P_big := by
    have h1' : (Mlen_br + L + 1) * (L + 1) ^ 2 ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left C_gu h1') hpow_gu
    simpa only [mul_assoc] using hmul
  have hQ4 : 4 ^ (kMax + 4) * P_big ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (kMax + 4) * P_big := by
    have h := Nat.le_mul_of_pos_left (4 ^ (kMax + 4) * P_big) hfac_pos
    rwa [← mul_assoc] at h
  have hdist : (2 * C_al + C_gu + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (kMax + 4) * P_big =
      C_al * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (kMax + 4) * P_big +
      C_al * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (kMax + 4) * P_big +
      C_gu * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (kMax + 4) * P_big +
      20 * ((Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (kMax + 4) * P_big) := by
    simp only [two_mul, add_mul, mul_assoc]
  have hZ0 : 0 ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (kMax + 4) * P_big := Nat.zero_le _
  have htime_le :
      (2 * C_al + C_gu + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (kMax + 4) * P_big ≤
      COut * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * P_big := by
    have hcoeff : (2 * C_al + C_gu + 20) * 4 ^ (kMax + 4) ≤ COut := by
      dsimp only [COut, Csum]
      exact Nat.mul_le_mul_right _ (by omega)
    have hmul := Nat.mul_le_mul_right ((Mlen_br + L + N + 1) * (L + 1) ^ 2 * P_big) hcoeff
    have hlhs : (2 * C_al + C_gu + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (kMax + 4) * P_big =
        ((2 * C_al + C_gu + 20) * 4 ^ (kMax + 4)) * ((Mlen_br + L + N + 1) * (L + 1) ^ 2 * P_big) := by
      simp only [mul_assoc]
      rw [mul_left_comm ((L + 1) ^ 2) (4 ^ (kMax + 4)) P_big,
          mul_left_comm (Mlen_br + L + N + 1) (4 ^ (kMax + 4))]
    have hrhs : COut * ((Mlen_br + L + N + 1) * (L + 1) ^ 2 * P_big) =
        COut * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * P_big := by
      simp only [mul_assoc]
    rw [hlhs, ← hrhs]
    exact hmul
  refine le_trans ?_ htime_le
  linarith only [hQ1, hQ2, hQ3, hQ4, hpow_aw, hpow_sb, hpow_an, hw_gc, hw_st0, hW2_le_4P, hdist, hZ0]

/-- **Phases 1–3 of `runGroupProg`**: allocate `rs_work`, run `groupUnitsFn`, and allocate `rs_node`. -/
theorem grpPhase13_runs :
    ∃ C k : ℕ,
      ∀ (grc : GroupRunCtx) (_ : grc.Ok)
        (B_tot Mlen_br : ℕ) (c_tot : Ctrl) (rs_tot : List Row) (mem_br : List RingElem)
        (s u : Word) (W_node L_node S0_node : ℕ),
        let ctx_p : RingCtx := (grc.p, grc.fRem)
        let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
        let L := grc.K_deg + 1
        let N := grc.N
        let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
        let W_base := (encode grc).width + D_unit ctx_w (max B_tot B_nd) + W_node + 4
        let c_work0 := liftCtxCtrl ctx_w.1 c_tot
        let rs_work0 := List.replicate L (mkZeroRow ctx_w)
        let st_b1 := (groupUnitsFn (grc.gui, (c_work0, rs_work0, mem_br))).2
        let c_node0 := mkInitCtrl ctx_w N grc.p 0
        let rs_node0 := List.replicate N (mkZeroRow ctx_w)
        let s_rsTot := arrayBits (rs_tot.map encode) ++ s
        let nd0 : ℕ × (Ctrl × List Row) × MemState := (0, (c_node0, rs_node0), st_b1)
        let hdr0 : NodeLoopHdr := ((grc, c_tot), (nd0.1, (nd0.2.1.1, nd0.2.2.1)))
        let rest0 : Word := arrayBits (nd0.2.1.2.map encode) ++
          (arrayBits (nd0.2.2.2.1.map encode) ++ (arrayBits (nd0.2.2.2.2.map encode) ++ s_rsTot))
        ValidMemState ctx_p L B_tot Mlen_br (c_tot, rs_tot, mem_br) →
        grc.K_deg ≤ B_tot →
        (TwoZoneProg.liftR (inner := innerMachine)
          (grpAllocWorkM.seq (unpairTag.seq (stash.seq (allocArrayMachine.seq (restore.seq
            (grpStartB1M.seq (unpairTag.seq (stash.seq (groupUnitsM.seq (restore.seq (pairTag.seq
              (grpAllocNodeM.seq (unpairTag.seq (stash.seq (allocArrayMachine.seq restore)))))))))))))))).Runs
          (s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
            arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + C * (W_base + 2) ^ k)
          L_node
          (max S0_node (C * (W_base + 2) ^ k))
          (io ((encode (grc, c_tot)).bits ++ (arrayBits (mem_br.map encode) ++ s_rsTot)) u) (io [] [])
          (io ((encode hdr0).bits ++ rest0) u) (io [] [])
          (C * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (W_base + 2) ^ k) 0 := by
  obtain ⟨C, k, h⟩ := grpPhase13_runs_aux
  exact ⟨C, k, fun grc hok B_tot Mlen_br c_tot rs_tot mem_br s u W_node L_node S0_node hv hK =>
    h grc hok B_tot Mlen_br c_tot rs_tot mem_br s u W_node L_node S0_node _ rfl hv hK⟩

end GroupPhase13

end Sqrt12.OuterQueryGroupVM
