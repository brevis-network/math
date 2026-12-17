import Sqrt12.OuterBranchVM3
import Mathlib.Tactic

namespace Sqrt12.OuterBranchVM

open Finset BigOperators Polynomial PowerSeries
open ECSolve ECSolve.Primary ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open ECIdentity ECIdentity.Rate ECIdentity.Uniqueness ECIdentity.TateAddition ECIdentity.NodalDet
open SqrtTwelveRate
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.SeriesOps
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM Sqrt12.ChartSeedLinear Sqrt12.ChartLiftVM
open Sqrt12.DenomMemoVM Sqrt12.ExplicitDenom Sqrt12.CurveSetupPT
open Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterPrepPT Sqrt12.OuterFieldBridge
open Sqrt12.OuterVMKit Sqrt12.OuterBranchVM1 Sqrt12.OuterBranchVM2 Sqrt12.OuterBranchVMAgrees


section DenomPow

/-- Reindexing invariance of `ExplicitDenom.denomCommon` along `eqS : m + 1 = s`. -/
lemma denomCommon_cast {R : Type*} [CommRing R] {m s : ℕ} (eqS : m + 1 = s)
    (rd : RingData (Fin s) R) (nz : (Fin s → ℤ) → Bool) :
    ExplicitDenom.denomCommon
      { a := rd.a, r := rd.r, s := rd.s,
        X := fun i : Fin (m + 1) => rd.X (finCongr eqS i),
        y := fun i : Fin (m + 1) => rd.y (finCongr eqS i) }
      (0 : Fin (m + 1)) (List.finRange (m + 1))
      (fun v => nz (v ∘ (finCongr eqS).symm)) =
    ExplicitDenom.denomCommon rd ⟨0, by omega⟩ (List.finRange s) nz := by
  subst eqS; rfl

set_option maxHeartbeats 2400000 in
/-- **Exact algebraic agreement of `denomPowMemFn`** with `(D₀.2 ε) ^ b.e₀`:
populates `bwD0Pow = 2` of `mem_work` with `truncSeries K ((D₀.2 ε) ^ b.e₀)` where
`D₀ := denomCommon (familyRingData T) T.o (List.finRange b.s) (sphereNz ...)`,
and preserves every other slot `< branchWorkSlots b.s` of `mem_work`! -/
theorem denomPowMachine_agrees (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st : MemState}
    (hK : 0 < K)
    (he0_le : (mkBranchScalarInput D εIdx).e₀ ≤
      seriesMemLen ((mkBranchScalarInput D εIdx).s - 1) (K + 1) (3 ^ ((mkBranchScalarInput D εIdx).s - 1)))
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st)
    (hMlen : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ Mlen)
    (hCap : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ ctrlMemCap st.1) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let n := ECIdentity.Rate.bits D.val.val.q
    let D₀ := ExplicitDenom.denomCommon (familyRingData T) T.o (List.finRange b.s)
      (BranchPrepPT.sphereNz (bigChartInput D) (aComp n) (dComp n) (gComp n) (BComp n) (YComp n))
    let res := denomPowMemFn (b, st)
    res.1 = b ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    memSeriesTrunc ctx K bwD0Pow res.2.2.2 = truncSeries K ((D₀.2 ε) ^ b.e₀) ∧
    (∀ sl < branchWorkSlots b.s, sl ≠ bwD0Pow →
      memSeriesTrunc ctx K sl res.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
  intro b ctx T ε n D₀ res
  let fLift := ctxPoly ctx.1 ctx.2
  let fPres := ctxPoly (Primary.projected D.val.val).1.presentation.p
    (fRemOfPres (Primary.projected D.val.val).1.presentation)
  let L := K + 1
  let m := b.s - 1
  let Mlen_den := seriesMemLen m L (3 ^ m)
  let P := T.path ε
  obtain ⟨hctx, hm, hs_eq, hs_pos, _, _, hvaD, hvrD, hvsD, hva0, hvr0, hvs0, _, _, _, _,
    hv_xDL, _, hv_x0L, _, _, _, _, hv_oTL, hv_oFL, hv_uTL, hv_uFL, _, _⟩ :=
    mkBranchScalarInput_valid D εIdx
  obtain ⟨haD, hrD, hsD, ha0, hr0, hs0, _, _, _, _, heps, hxDst, _, hx0, _, _, _, _, hoT_ev, hoF_ev, hu0T_ev, hu0F_ev⟩ :=
    mkBranchScalarInput_eval D εIdx hz₂
  have hM : 0 < ctx.1 := hctx.1
  have hp_gt1 : 1 < ctx.1 := ((Primary.projected D.val.val).1.presentation.prime_p).one_lt
  have h4 : getIReg st.1 4 = L := hv.1.1.2.2.2.2.2.1
  have hnzlen : b.nzGrid.length = 3 ^ m := by simp [b, mkBranchScalarInput, sphereNzGrid, m]
  have eqS : m + 1 = b.s := Nat.sub_add_cancel hs_pos
  have hL_le : L ≤ Mlen_den := by
    have h1 : 1 ≤ seriesNumSlots m (3 ^ m) := by unfold seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis; omega
    have h2 : L ≤ seriesNumSlots m (3 ^ m) * L := Nat.le_mul_of_pos_left L h1
    unfold Mlen_den seriesMemLen seriesNzBase; omega
  have hm_le : m ≤ Mlen_den := by
    have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    unfold Mlen_den seriesMemLen; nlinarith
  have h3m_le : 3 ^ m ≤ Mlen_den := by
    have h1 : 3 ^ m ≤ 3 ^ m * (2 * m + 13) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : 3 ^ m * (2 * m + 13) ≤ 2 * 3 ^ m * (2 * m + 13) := Nat.mul_le_mul_right _ (by omega)
    unfold Mlen_den seriesMemLen seriesNzBase; omega
  have hoff_le : seriesOffAxis m * L ≤ Mlen_den := by
    have h1 : seriesOffAxis m ≤ seriesNumSlots m (3 ^ m) := by
      unfold seriesNumSlots seriesOffDP seriesOffRow; omega
    calc seriesOffAxis m * L ≤ seriesNumSlots m (3 ^ m) * L := Nat.mul_le_mul_right L h1
      _ ≤ Mlen_den := by unfold Mlen_den seriesMemLen seriesNzBase; omega
  set stDen0 : MemState :=
    (mkInitCtrl ctx L m (3 ^ m), List.replicate L (mkZeroRow ctx), List.replicate Mlen_den (rZero ctx.2.length))
  have hv0 : ValidMemState ctx L Mlen_den Mlen_den stDen0 := validMemState_mkInit hctx hL_le hm_le h3m_le le_rfl
  have hcap0 : ctrlMemCap stDen0.1 = Mlen_den := by
    unfold ctrlMemCap; simp [stDen0, mkInitCtrl, getIReg, Mlen_den]
  -- 1. `denomFillLinesFn`: populates `slotA, slotR, slotS` with `P.a, P.r, P.s`
  rcases eL : denomFillLinesFn (b, stDen0) with ⟨x1, st1⟩
  have hL_spec : x1 = b ∧ ValidMemState ctx L Mlen_den Mlen_den st1 ∧ ctrlMemCap st1.1 = Mlen_den ∧
      memSeriesTrunc ctx K slotA st1.2.2 = truncSeries K P.a ∧
      memSeriesTrunc ctx K slotR st1.2.2 = truncSeries K P.r ∧
      memSeriesTrunc ctx K slotS st1.2.2 = truncSeries K P.s := by
    have hsa_b : (slotA + 1) * L ≤ Mlen_den := (Nat.mul_le_mul_right L (by unfold slotA seriesOffAxis; omega)).trans hoff_le
    have hsr_b : (slotR + 1) * L ≤ Mlen_den := (Nat.mul_le_mul_right L (by unfold slotR seriesOffAxis; omega)).trans hoff_le
    have hss_b : (slotS + 1) * L ≤ Mlen_den := (Nat.mul_le_mul_right L (by unfold slotS seriesOffAxis; omega)).trans hoff_le
    rcases a1 : setSR 2 (fun q : BranchScalarInput => q.a0) (b, stDen0) with ⟨xa1, u1⟩
    have ha1 := step_setSR (x := b) (k := 2) (f := fun q : BranchScalarInput => q.a0) hv0 (by unfold numSRegs; omega) hva0
    rw [a1] at ha1; obtain ⟨rfl, hvu1, _, _, hcu1, hsru1, _⟩ := ha1
    rcases a2 : setSR 3 (fun q : BranchScalarInput => q.aDst) (b, u1) with ⟨xa2, u2⟩
    have ha2 := step_setSR (x := b) (k := 3) (f := fun q : BranchScalarInput => q.aDst) hvu1 (by unfold numSRegs; omega) hvaD
    rw [a2] at ha2; obtain ⟨rfl, hvu2, _, _, hcu2, hsru2, hsru2o⟩ := ha2
    rcases a3 : doAoS (makeLinearFn 3 2 3) (b, u2) with ⟨xa3, u3⟩
    have ha3 := step_doAoS_59 (x := b) (aos59_makeLinear 3 2 3) hvu2
    rw [a3] at ha3; obtain ⟨rfl, hvu3, _, hcu3, haos3⟩ := ha3
    have hml3 := makeLinearFn_agrees (dst := 3) (c0Reg := 2) (c1Reg := 3) hvu2.1 (by unfold numSlots; omega) hK
    rw [← haos3] at hml3
    have hc3_3 : evalColSeries fLift ctx 3 K u3.2.1 = truncSeries K P.a := by
      rw [hml3.2.1, hsru2o 2 (by unfold numSRegs; omega) (by decide), hsru1, hsru2, ha0, haD]
      have hline := line_eq_C_add_C_mul_X (Chart.a₀ (T.z T.o)) T.F.a
      exact congrArg (truncSeries K) hline.symm
    rcases a4 : storeColToMemFn 3 (fun _ : BranchScalarInput => slotA) (b, u3) with ⟨xa4, u4⟩
    have ha4 := step_storeCol (x := b) (col := 3) (slotFn := fun _ : BranchScalarInput => slotA) hvu3 hsa_b
      (by rw [hcu3, hcu2, hcu1, hcap0]; exact hsa_b)
    rw [a4] at ha4; obtain ⟨rfl, hvu4, _, hcu4, hmu4, _⟩ := ha4
    rcases a5 : setSR 2 (fun q : BranchScalarInput => q.r0) (b, u4) with ⟨xa5, u5⟩
    have ha5 := step_setSR (x := b) (k := 2) (f := fun q : BranchScalarInput => q.r0) hvu4 (by unfold numSRegs; omega) hvr0
    rw [a5] at ha5; obtain ⟨rfl, hvu5, _, hmu5, hcu5, hsru5, _⟩ := ha5
    rcases a6 : setSR 3 (fun q : BranchScalarInput => q.rDst) (b, u5) with ⟨xa6, u6⟩
    have ha6 := step_setSR (x := b) (k := 3) (f := fun q : BranchScalarInput => q.rDst) hvu5 (by unfold numSRegs; omega) hvrD
    rw [a6] at ha6; obtain ⟨rfl, hvu6, _, hmu6, hcu6, hsru6, hsru6o⟩ := ha6
    rcases a7 : doAoS (makeLinearFn 4 2 3) (b, u6) with ⟨xa7, u7⟩
    have ha7 := step_doAoS_59 (x := b) (aos59_makeLinear 4 2 3) hvu6
    rw [a7] at ha7; obtain ⟨rfl, hvu7, hmu7, hcu7, haos7⟩ := ha7
    have hml7 := makeLinearFn_agrees (dst := 4) (c0Reg := 2) (c1Reg := 3) hvu6.1 (by unfold numSlots; omega) hK
    rw [← haos7] at hml7
    have hc4_7 : evalColSeries fLift ctx 4 K u7.2.1 = truncSeries K P.r := by
      rw [hml7.2.1, hsru6o 2 (by unfold numSRegs; omega) (by decide), hsru5, hsru6, hr0, hrD]
      have hline := line_eq_C_add_C_mul_X (Chart.r₀ (T.z T.o)) T.F.r
      exact congrArg (truncSeries K) hline.symm
    rcases a8 : storeColToMemFn 4 (fun _ : BranchScalarInput => slotR) (b, u7) with ⟨xa8, u8⟩
    have ha8 := step_storeCol (x := b) (col := 4) (slotFn := fun _ : BranchScalarInput => slotR) hvu7 hsr_b
      (by rw [hcu7, hcu6, hcu5, hcu4, hcu3, hcu2, hcu1, hcap0]; exact hsr_b)
    rw [a8] at ha8; obtain ⟨rfl, hvu8, _, hcu8, hmu8, hpu8⟩ := ha8
    rcases a9 : setSR 2 (fun q : BranchScalarInput => q.s0) (b, u8) with ⟨xa9, u9⟩
    have ha9 := step_setSR (x := b) (k := 2) (f := fun q : BranchScalarInput => q.s0) hvu8 (by unfold numSRegs; omega) hvs0
    rw [a9] at ha9; obtain ⟨rfl, hvu9, _, hmu9, hcu9, hsru9, _⟩ := ha9
    rcases a10 : setSR 3 (fun q : BranchScalarInput => q.sDst) (b, u9) with ⟨xa10, u10⟩
    have ha10 := step_setSR (x := b) (k := 3) (f := fun q : BranchScalarInput => q.sDst) hvu9 (by unfold numSRegs; omega) hvsD
    rw [a10] at ha10; obtain ⟨rfl, hvu10, _, hmu10, hcu10, hsru10, hsru10o⟩ := ha10
    rcases a11 : doAoS (makeLinearFn 5 2 3) (b, u10) with ⟨xa11, u11⟩
    have ha11 := step_doAoS_59 (x := b) (aos59_makeLinear 5 2 3) hvu10
    rw [a11] at ha11; obtain ⟨rfl, hvu11, hmu11, hcu11, haos11⟩ := ha11
    have hml11 := makeLinearFn_agrees (dst := 5) (c0Reg := 2) (c1Reg := 3) hvu10.1 (by unfold numSlots; omega) hK
    rw [← haos11] at hml11
    have hc5_11 : evalColSeries fLift ctx 5 K u11.2.1 = truncSeries K P.s := by
      rw [hml11.2.1, hsru10o 2 (by unfold numSRegs; omega) (by decide), hsru9, hsru10, hs0, hsD]
      have hline := line_eq_C_add_C_mul_X (Chart.s₀ (T.z T.o)) T.F.s
      exact congrArg (truncSeries K) hline.symm
    rcases a12 : storeColToMemFn 5 (fun _ : BranchScalarInput => slotS) (b, u11) with ⟨xa12, u12⟩
    have ha12 := step_storeCol (x := b) (col := 5) (slotFn := fun _ : BranchScalarInput => slotS) hvu11 hss_b
      (by rw [hcu11, hcu10, hcu9, hcu8, hcu7, hcu6, hcu5, hcu4, hcu3, hcu2, hcu1, hcap0]; exact hss_b)
    rw [a12] at ha12; obtain ⟨rfl, hvu12, _, hcu12, hmu12, hpu12⟩ := ha12
    have heq : denomFillLinesFn (b, stDen0) = (b, u12) := by
      unfold denomFillLinesFn; simp only [runMemSteps_cons, runMemSteps_nil]
      rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
    rw [heq] at eL; rcases Prod.mk.inj eL with ⟨rfl, rfl⟩
    refine ⟨rfl, hvu12, by rw [hcu12, hcu11, hcu10, hcu9, hcu8, hcu7, hcu6, hcu5, hcu4, hcu3, hcu2, hcu1, hcap0],
      by rw [hpu12 slotA (show slotA ≠ slotS by decide) hsa_b, hmu11, hmu10, hmu9,
           hpu8 slotA (show slotA ≠ slotR by decide) hsa_b, hmu7, hmu6, hmu5, hmu4, hc3_3],
      by rw [hpu12 slotR (show slotR ≠ slotS by decide) hsr_b, hmu11, hmu10, hmu9, hmu8, hc4_7],
      by rw [hmu12, hc5_11]⟩
  obtain ⟨rfl, hv1, hcap1, hPa1, hPr1, hPs1⟩ := hL_spec
  -- 2. `denomFillColLoopFn`: populates `slotX i = P.ξ i` and `slotY m i = T.Y i (ε i)`
  rcases eC : denomFillColLoopFn (b, st1) with ⟨x2, st2⟩
  have hC_spec : x2 = b ∧ ValidMemState ctx L Mlen_den Mlen_den st2 ∧ ctrlMemCap st2.1 = Mlen_den ∧
      memSeriesTrunc ctx K slotA st2.2.2 = truncSeries K P.a ∧
      memSeriesTrunc ctx K slotR st2.2.2 = truncSeries K P.r ∧
      memSeriesTrunc ctx K slotS st2.2.2 = truncSeries K P.s ∧
      (∀ i : Fin b.s, memSeriesTrunc ctx K (slotX i.val) st2.2.2 = truncSeries K (P.ξ i)) ∧
      (∀ i : Fin b.s, memSeriesTrunc ctx K (slotY m i.val) st2.2.2 = truncSeries K (T.Y i (ε i))) := by
    have hinv : ∀ k ≤ b.s,
        let stk := denomFillColStepFn^[k] ((b, 0), st1)
        stk.1 = (b, k) ∧ ValidMemState ctx L Mlen_den Mlen_den stk.2 ∧ ctrlMemCap stk.2.1 = Mlen_den ∧
        memSeriesTrunc ctx K slotA stk.2.2.2 = truncSeries K P.a ∧
        memSeriesTrunc ctx K slotR stk.2.2.2 = truncSeries K P.r ∧
        memSeriesTrunc ctx K slotS stk.2.2.2 = truncSeries K P.s ∧
        (∀ i : Fin b.s, i.val < k → memSeriesTrunc ctx K (slotX i.val) stk.2.2.2 = truncSeries K (P.ξ i)) ∧
        (∀ i : Fin b.s, i.val < k → memSeriesTrunc ctx K (slotY m i.val) stk.2.2.2 = truncSeries K (T.Y i (ε i))) := by
      intro k hk; induction k with
      | zero => exact ⟨rfl, hv1, hcap1, hPa1, hPr1, hPs1, fun _ h => by omega, fun _ h => by omega⟩
      | succ k ih =>
        obtain ⟨hfst_k, hvk, hcapk, hPak, hPrk, hPsk, hXk, hYk⟩ := ih (Nat.le_of_succ_le hk)
        rw [Function.iterate_succ_apply']
        rcases heqk : denomFillColStepFn^[k] ((b, 0), st1) with ⟨qk, stk⟩
        rw [heqk] at hfst_k hvk hcapk hPak hPrk hPsk hXk hYk
        dsimp only at hfst_k hvk hcapk hPak hPrk hPsk hXk hYk; subst hfst_k
        let ik : Fin b.s := ⟨k, hk⟩
        have hv_list : ∀ (xs : List RingElem), xs.length = b.s → (∀ e ∈ xs, ValidElem ctx e) →
            ValidElem ctx (xs.getD k []) := fun xs hl hall => by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact hall _ (List.getElem_mem (by omega))
        have hv_x0 := hv_list b.x0 (by change (List.ofFn _).length = b.s; rw [List.length_ofFn]; exact hs_eq.symm) hv_x0L
        have hv_xD := hv_list b.xDst (by change (List.ofFn _).length = b.s; rw [List.length_ofFn]; exact hs_eq.symm) hv_xDL
        have hsx_b : (slotX k + 1) * L ≤ Mlen_den :=
          (Nat.mul_le_mul_right L (by unfold slotX seriesOffAxis; omega)).trans hoff_le
        have hsy_b : (slotY m k + 1) * L ≤ Mlen_den :=
          (Nat.mul_le_mul_right L (by unfold slotY seriesOffAxis; omega)).trans hoff_le
        have hsa_b : (slotA + 1) * L ≤ Mlen_den := (Nat.mul_le_mul_right L (by unfold slotA seriesOffAxis; omega)).trans hoff_le
        have hsr_b : (slotR + 1) * L ≤ Mlen_den := (Nat.mul_le_mul_right L (by unfold slotR seriesOffAxis; omega)).trans hoff_le
        have hss_b : (slotS + 1) * L ≤ Mlen_den := (Nat.mul_le_mul_right L (by unfold slotS seriesOffAxis; omega)).trans hoff_le
        rcases b1 : setSR 2 (fun q : ColLoopSmall => q.1.x0.getD q.2 []) ((b, k), stk) with ⟨xb1, u1⟩
        have hb1 := step_setSR (x := (b, k)) (k := 2) (f := fun q : ColLoopSmall => q.1.x0.getD q.2 []) hvk (by unfold numSRegs; omega) hv_x0
        rw [b1] at hb1; obtain ⟨rfl, hvu1, _, hmu1, hcu1, hsru1, _⟩ := hb1
        rcases b2 : setSR 3 (fun q : ColLoopSmall => q.1.xDst.getD q.2 []) ((b, k), u1) with ⟨xb2, u2⟩
        have hb2 := step_setSR (x := (b, k)) (k := 3) (f := fun q : ColLoopSmall => q.1.xDst.getD q.2 []) hvu1 (by unfold numSRegs; omega) hv_xD
        rw [b2] at hb2; obtain ⟨rfl, hvu2, _, hmu2, hcu2, hsru2, hsru2o⟩ := hb2
        rcases b3 : doAoS (makeLinearFn 6 2 3) ((b, k), u2) with ⟨xb3, u3⟩
        have hb3 := step_doAoS_59 (x := (b, k)) (aos59_makeLinear 6 2 3) hvu2
        rw [b3] at hb3; obtain ⟨rfl, hvu3, hmu3, hcu3, haos3⟩ := hb3
        have hml3 := makeLinearFn_agrees (dst := 6) (c0Reg := 2) (c1Reg := 3) hvu2.1 (by unfold numSlots; omega) hK
        rw [← haos3] at hml3
        have hc6_3 : evalColSeries fLift ctx 6 K u3.2.1 = truncSeries K (P.ξ ik) := by
          rw [hml3.2.1, hsru2o 2 (by unfold numSRegs; omega) (by decide), hsru1, hsru2, hx0 ik, hxDst ik]
          have hline := line_eq_C_add_C_mul_X (T.x₀ ik) (T.x ik)
          exact congrArg (truncSeries K) hline.symm
        rcases b4 : storeColToMemFn 6 (fun q : ColLoopSmall => slotX q.2) ((b, k), u3) with ⟨xb4, u4⟩
        have hb4 := step_storeCol (x := (b, k)) (col := 6) (slotFn := fun q : ColLoopSmall => slotX q.2) hvu3 hsx_b
          (by rw [hcu3, hcu2, hcu1, hcapk]; exact hsx_b)
        dsimp only at hb4; rw [b4] at hb4; obtain ⟨rfl, hvu4, hrsu4, hcu4, hmu4, hpu4⟩ := hb4
        -- Compute `T.Y ik (ε ik)` into col 2:
        let yStep : ColLoopSmall × MemState → ColLoopSmall × MemState := fun p =>
          if decide (0 < p.1.2) then denomFillOffYFn p
          else if p.1.1.epsBits.getD 0 false then doAoS (runScanFn 18 2 1 0) p
          else doAoS (runScanFn 0 2 0 0) p
        rcases b5 : yStep ((b, k), u4) with ⟨x5, u5⟩
        have h5 : x5 = (b, k) ∧ ValidMemState ctx L Mlen_den Mlen_den u5 ∧ u5.2.2 = u4.2.2 ∧
            ctrlMemCap u5.1 = Mlen_den ∧
            evalColSeries fLift ctx 2 K u5.2.1 = truncSeries K (T.Y ik (ε ik)) := by
          dsimp only [yStep] at b5
          by_cases hk0 : 0 < k
          · simp only [hk0, decide_true, ↓reduceIte] at b5
            have hine : ik ≠ T.o := fun h => by have := congrArg Fin.val h; change k = 0 at this; omega
            have hv_oT := hv_list b.ordT (by change (List.ofFn _).length = b.s; rw [List.length_ofFn]; exact hs_eq.symm) hv_oTL
            have hv_oF := hv_list b.ordF (by change (List.ofFn _).length = b.s; rw [List.length_ofFn]; exact hs_eq.symm) hv_oFL
            have hv_uT := hv_list b.ordU0T (by change (List.ofFn _).length = b.s; rw [List.length_ofFn]; exact hs_eq.symm) hv_uTL
            have hv_uF := hv_list b.ordU0F (by change (List.ofFn _).length = b.s; rw [List.length_ofFn]; exact hs_eq.symm) hv_uFL
            have hcapu4 : ctrlMemCap u4.1 = Mlen_den := by rw [hcu4, hcu3, hcu2, hcu1, hcapk]
            rcases y1 : loadMemToColFn 3 (fun _ : ColLoopSmall => slotA) ((b, k), u4) with ⟨xy1, v1⟩
            have hy1 := step_loadCol (x := (b, k)) (col := 3) (slotFn := fun _ : ColLoopSmall => slotA) hvu4 (by unfold numSlots; omega) hsa_b
              (by rw [hcapu4]; exact hsa_b)
            dsimp only at hy1; rw [y1] at hy1; obtain ⟨rfl, hvv1, hmv1, hcv1, hrdv1, hothv1⟩ := hy1
            rcases y2 : loadMemToColFn 4 (fun _ : ColLoopSmall => slotR) ((b, k), v1) with ⟨xy2, v2⟩
            have hy2 := step_loadCol (x := (b, k)) (col := 4) (slotFn := fun _ : ColLoopSmall => slotR) hvv1 (by unfold numSlots; omega) hsr_b
              (by rw [hcv1, hcapu4]; exact hsr_b)
            dsimp only at hy2; rw [y2] at hy2; obtain ⟨rfl, hvv2, hmv2, hcv2, hrdv2, hothv2⟩ := hy2
            rcases y3 : loadMemToColFn 5 (fun _ : ColLoopSmall => slotS) ((b, k), v2) with ⟨xy3, v3⟩
            have hy3 := step_loadCol (x := (b, k)) (col := 5) (slotFn := fun _ : ColLoopSmall => slotS) hvv2 (by unfold numSlots; omega) hss_b
              (by rw [hcv2, hcv1, hcapu4]; exact hss_b)
            dsimp only at hy3; rw [y3] at hy3; obtain ⟨rfl, hvv3, hmv3, hcv3, hrdv3, hothv3⟩ := hy3
            have hPa_u4 : memSeriesTrunc ctx K slotA u4.2.2 = truncSeries K P.a := by
              rw [hpu4 slotA (by unfold slotA slotX; omega) hsa_b, hmu3, hmu2, hmu1, hPak]
            have hPr_u4 : memSeriesTrunc ctx K slotR u4.2.2 = truncSeries K P.r := by
              rw [hpu4 slotR (by unfold slotR slotX; omega) hsr_b, hmu3, hmu2, hmu1, hPrk]
            have hPs_u4 : memSeriesTrunc ctx K slotS u4.2.2 = truncSeries K P.s := by
              rw [hpu4 slotS (by unfold slotS slotX; omega) hss_b, hmu3, hmu2, hmu1, hPsk]
            have hc6_v3 : evalColSeries fLift ctx 6 K v3.2.1 = truncSeries K (P.ξ ik) := by
              rw [hothv3 6 (by unfold numSlots; omega) (by decide), hothv2 6 (by unfold numSlots; omega) (by decide),
                hothv1 6 (by unfold numSlots; omega) (by decide), hrsu4, hc6_3]
            have hc3_v3 : evalColSeries fLift ctx 3 K v3.2.1 = truncSeries K P.a := by
              rw [hothv3 3 (by unfold numSlots; omega) (by decide), hothv2 3 (by unfold numSlots; omega) (by decide), hrdv1, hPa_u4]
            have hc4_v3 : evalColSeries fLift ctx 4 K v3.2.1 = truncSeries K P.r := by
              rw [hothv3 4 (by unfold numSlots; omega) (by decide), hrdv2, hmv1, hPr_u4]
            have hc5_v3 : evalColSeries fLift ctx 5 K v3.2.1 = truncSeries K P.s := by
              rw [hrdv3, hmv2, hmv1, hPs_u4]
            rcases y4 : doAoS (seriesMulFn 7 4 6 15) ((b, k), v3) with ⟨xy4, v4⟩
            have hy4 := step_doAoS_59 (x := (b, k)) (aos59_seriesMul 7 4 6 15) hvv3
            rw [y4] at hy4; obtain ⟨rfl, hvv4, hmv4, hcv4, haosy4⟩ := hy4
            obtain ⟨_, _, _, hvaly4, hney4⟩ := step_seriesMul hvv3.1 haosy4.symm
            rcases y5 : doAoS (runScanFn 3 0 7 3) ((b, k), v4) with ⟨xy5, v5⟩
            have hy5 := step_doAoS_59 (x := (b, k)) (aos59_runScan 3 0 7 3) hvv4
            rw [y5] at hy5; obtain ⟨rfl, hvv5, hmv5, hcv5, haosy5⟩ := hy5
            obtain ⟨_, _, _, hney5⟩ := step_runScan_pure hvv4.1 haosy5.symm (by omega) (by omega)
            have hTL_eq : (T.L ik : PowerSeries _) = P.r * P.ξ ik + P.a := by
              unfold Family.Data.L; split_ifs with h
              · exact absurd h hine
              · rw [Polynomial.coe_add, Polynomial.coe_mul, Family.lin_series, Family.lin_series, Family.lin_series]; rfl
            have hTN_eq : (T.N ik : PowerSeries _) = P.ξ ik ^ 3 + P.s * P.ξ ik ^ 2 := by
              unfold Family.Data.N; split_ifs with h
              · exact absurd h hine
              · rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow, Family.lin_series, Family.lin_series]; rfl
            have hc0_v5 : evalColSeries fLift ctx 0 K v5.2.1 = truncSeries K (T.L ik : PowerSeries (AdjoinRoot fPres)) := by
              have h := evalColSeries_runScan_add hvv4.1 (a := 0) (b := 7) (c := 3) (by unfold numSlots; omega)
              rw [haosy5.symm] at h
              rw [h, hvaly4, hc4_v3, hc6_v3, hney4 3 (by unfold numSlots; omega) (by decide) (by decide), hc3_v3]
              change seriesAdd (seriesMul (truncSeries K P.r) (truncSeries K (P.ξ ik))) (truncSeries K P.a) =
                truncSeries K (T.L ik : PowerSeries (AdjoinRoot fPres))
              rw [seriesMul_agrees, seriesAdd_agrees]
              exact congrArg (truncSeries K) hTL_eq.symm
            rcases y6 : doAoS (seriesMulFn 7 6 6 15) ((b, k), v5) with ⟨xy6, v6⟩
            have hy6 := step_doAoS_59 (x := (b, k)) (aos59_seriesMul 7 6 6 15) hvv5
            rw [y6] at hy6; obtain ⟨rfl, hvv6, hmv6, hcv6, haosy6⟩ := hy6
            obtain ⟨_, _, _, hvaly6, hney6⟩ := step_seriesMul hvv5.1 haosy6.symm
            have hc6_v5 : evalColSeries fLift ctx 6 K v5.2.1 = truncSeries K (P.ξ ik) := by
              rw [hney5 6 (by unfold numSlots; omega) (by decide), hney4 6 (by unfold numSlots; omega) (by decide) (by decide), hc6_v3]
            have hc7_v6 : evalColSeries fLift ctx 7 K v6.2.1 = truncSeries K (P.ξ ik ^ 2) := by
              rw [hvaly6, hc6_v5]
              exact (seriesMul_agrees (P.ξ ik) (P.ξ ik)).trans (congrArg (truncSeries K) (sq (P.ξ ik)).symm)
            rcases y7 : doAoS (seriesMulFn 8 7 6 15) ((b, k), v6) with ⟨xy7, v7⟩
            have hy7 := step_doAoS_59 (x := (b, k)) (aos59_seriesMul 8 7 6 15) hvv6
            rw [y7] at hy7; obtain ⟨rfl, hvv7, hmv7, hcv7, haosy7⟩ := hy7
            obtain ⟨_, _, _, hvaly7, hney7⟩ := step_seriesMul hvv6.1 haosy7.symm
            have hc8_v7 : evalColSeries fLift ctx 8 K v7.2.1 = truncSeries K (P.ξ ik ^ 3) := by
              rw [hvaly7, hc7_v6, hney6 6 (by unfold numSlots; omega) (by decide) (by decide), hc6_v5]
              exact (seriesMul_agrees (P.ξ ik ^ 2) (P.ξ ik)).trans (congrArg (truncSeries K) (pow_succ (P.ξ ik) 2).symm)
            rcases y8 : doAoS (seriesMulFn 9 5 7 15) ((b, k), v7) with ⟨xy8, v8⟩
            have hy8 := step_doAoS_59 (x := (b, k)) (aos59_seriesMul 9 5 7 15) hvv7
            rw [y8] at hy8; obtain ⟨rfl, hvv8, hmv8, hcv8, haosy8⟩ := hy8
            obtain ⟨_, _, _, hvaly8, hney8⟩ := step_seriesMul hvv7.1 haosy8.symm
            have hc9_v8 : evalColSeries fLift ctx 9 K v8.2.1 = truncSeries K (P.s * P.ξ ik ^ 2) := by
              rw [hvaly8, hney7 5 (by unfold numSlots; omega) (by decide) (by decide),
                hney6 5 (by unfold numSlots; omega) (by decide) (by decide),
                hney5 5 (by unfold numSlots; omega) (by decide),
                hney4 5 (by unfold numSlots; omega) (by decide) (by decide), hc5_v3,
                hney7 7 (by unfold numSlots; omega) (by decide) (by decide), hc7_v6]
              exact seriesMul_agrees P.s (P.ξ ik ^ 2)
            rcases y9 : doAoS (runScanFn 3 1 8 9) ((b, k), v8) with ⟨xy9, v9⟩
            have hy9 := step_doAoS_59 (x := (b, k)) (aos59_runScan 3 1 8 9) hvv8
            rw [y9] at hy9; obtain ⟨rfl, hvv9, hmv9, hcv9, haosy9⟩ := hy9
            obtain ⟨_, _, _, hney9⟩ := step_runScan_pure hvv8.1 haosy9.symm (by omega) (by omega)
            have hc1_v9 : evalColSeries fLift ctx 1 K v9.2.1 = truncSeries K (T.N ik : PowerSeries (AdjoinRoot fPres)) := by
              have h := evalColSeries_runScan_add hvv8.1 (a := 1) (b := 8) (c := 9) (by unfold numSlots; omega)
              rw [haosy9.symm] at h; rw [h, hney8 8 (by unfold numSlots; omega) (by decide) (by decide), hc8_v7, hc9_v8]
              exact (seriesAdd_agrees (P.ξ ik ^ 3) (P.s * P.ξ ik ^ 2)).trans (congrArg (truncSeries K) hTN_eq.symm)
            have hc0_v9 : evalColSeries fLift ctx 0 K v9.2.1 = truncSeries K (T.L ik : PowerSeries (AdjoinRoot fPres)) := by
              rw [hney9 0 (by unfold numSlots; omega) (by decide),
                hney8 0 (by unfold numSlots; omega) (by decide) (by decide),
                hney7 0 (by unfold numSlots; omega) (by decide) (by decide),
                hney6 0 (by unfold numSlots; omega) (by decide) (by decide), hc0_v5]
            let selOrd : ColLoopSmall × MemState → ColLoopSmall × MemState := fun p =>
              if p.1.1.epsBits.getD p.1.2 false then
                runMemSteps [setSR 4 (fun q : ColLoopSmall => q.1.ordT.getD q.2 []),
                             setSR 5 (fun q : ColLoopSmall => q.1.ordU0T.getD q.2 [])] p
              else
                runMemSteps [setSR 4 (fun q : ColLoopSmall => q.1.ordF.getD q.2 []),
                             setSR 5 (fun q : ColLoopSmall => q.1.ordU0F.getD q.2 [])] p
            rcases y10 : selOrd ((b, k), v9) with ⟨x10, v10⟩
            have hL0_eq : PowerSeries.constantCoeff (T.L ik : PowerSeries (AdjoinRoot fPres)) =
                Chart.r₀ (T.z T.o) * T.x₀ ik + Chart.a₀ (T.z T.o) := by
              rw [hTL_eq, map_add, map_mul, P.hr, P.ha, T.branch_anchor ε]
              change Chart.r₀ (T.z T.o) * PowerSeries.constantCoeff (ECSolve.Chart.line (T.x₀ ik) (T.x ik)) + Chart.a₀ (T.z T.o) = _
              rw [ECSolve.Chart.line_at_zero]
            have h2o_ne : 2 * PowerSeries.constantCoeff (T.Y ik (ε ik)) +
                (Chart.r₀ (T.z T.o) * T.x₀ ik + Chart.a₀ (T.z T.o)) ≠ 0 := by
              have ho_ne : PowerSeries.constantCoeff (T.Y ik true) - PowerSeries.constantCoeff (T.Y ik false) ≠ 0 := by
                have hu := PowerSeries.isUnit_iff_constantCoeff.mp (T.unit_Y ik)
                rw [map_sub] at hu; exact hu.ne_zero
              have hsum : PowerSeries.constantCoeff (T.Y ik true) + PowerSeries.constantCoeff (T.Y ik false) +
                  PowerSeries.constantCoeff (T.L ik : PowerSeries (AdjoinRoot fPres)) = 0 := by
                have hd : (T.Y ik true - T.Y ik false) *
                    (T.Y ik true + T.Y ik false + (T.L ik : PowerSeries _)) = 0 := by
                  have h1 := T.branch_equation ik true; have h2 := T.branch_equation ik false
                  linear_combination h1 - h2
                have h0 := congrArg PowerSeries.constantCoeff hd
                rw [map_mul, map_sub, map_add, map_add, map_zero] at h0
                exact (mul_eq_zero.mp h0).resolve_left ho_ne
              rw [← hL0_eq]
              cases ε ik
              · have : 2 * PowerSeries.constantCoeff (T.Y ik false) + PowerSeries.constantCoeff (T.L ik : PowerSeries (AdjoinRoot fPres)) =
                    -(PowerSeries.constantCoeff (T.Y ik true) - PowerSeries.constantCoeff (T.Y ik false)) := by linear_combination hsum
                rw [this]; exact neg_ne_zero.mpr ho_ne
              · have : 2 * PowerSeries.constantCoeff (T.Y ik true) + PowerSeries.constantCoeff (T.L ik : PowerSeries (AdjoinRoot fPres)) =
                    PowerSeries.constantCoeff (T.Y ik true) - PowerSeries.constantCoeff (T.Y ik false) := by linear_combination hsum
                rw [this]; exact ho_ne
            have h10 : x10 = (b, k) ∧ ValidMemState ctx L Mlen_den Mlen_den v10 ∧ v10.2.1 = v9.2.1 ∧ v10.2.2 = v9.2.2 ∧
                ctrlMemCap v10.1 = ctrlMemCap v9.1 ∧
                evalElem fLift (getSReg v10.1 4) = PowerSeries.constantCoeff (T.Y ik (ε ik)) ∧
                evalElem fLift (getSReg v10.1 5) =
                  (2 * PowerSeries.constantCoeff (T.Y ik (ε ik)) + (Chart.r₀ (T.z T.o) * T.x₀ ik + Chart.a₀ (T.z T.o)))⁻¹ := by
              dsimp only [selOrd] at y10
              rw [heps ik] at y10
              cases hεk : ε ik
              · rw [show decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx ik = false from hεk] at y10
                simp only [Bool.false_eq_true, ↓reduceIte, runMemSteps_cons, runMemSteps_nil] at y10
                rcases sa : setSR 4 (fun q : ColLoopSmall => q.1.ordF.getD q.2 []) ((b, k), v9) with ⟨xa, va⟩
                have hsa := step_setSR (x := (b, k)) (k := 4) (f := fun q : ColLoopSmall => q.1.ordF.getD q.2 []) hvv9 (by unfold numSRegs; omega) hv_oF
                dsimp only at hsa; rw [sa] at hsa; obtain ⟨rfl, hvva, hrsva, hmva, hcva, hsrva, _⟩ := hsa
                rw [sa] at y10
                have hsb := step_setSR (x := (b, k)) (k := 5) (f := fun q : ColLoopSmall => q.1.ordU0F.getD q.2 []) hvva (by unfold numSRegs; omega) hv_uF
                dsimp only at hsb; rw [y10] at hsb; obtain ⟨hx, hvvb, hrsvb, hmvb, hcvb, hsrvb, hsrvbo⟩ := hsb
                exact ⟨hx, hvvb, hrsvb.trans hrsva, hmvb.trans hmva, hcvb.trans hcva,
                  by rw [hsrvbo 4 (by unfold numSRegs; omega) (by decide), hsrva, hoF_ev ik],
                  by rw [hsrvb, hu0F_ev ik]⟩
              · rw [show decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx ik = true from hεk] at y10
                simp only [↓reduceIte, runMemSteps_cons, runMemSteps_nil] at y10
                rcases sa : setSR 4 (fun q : ColLoopSmall => q.1.ordT.getD q.2 []) ((b, k), v9) with ⟨xa, va⟩
                have hsa := step_setSR (x := (b, k)) (k := 4) (f := fun q : ColLoopSmall => q.1.ordT.getD q.2 []) hvv9 (by unfold numSRegs; omega) hv_oT
                dsimp only at hsa; rw [sa] at hsa; obtain ⟨rfl, hvva, hrsva, hmva, hcva, hsrva, _⟩ := hsa
                rw [sa] at y10
                have hsb := step_setSR (x := (b, k)) (k := 5) (f := fun q : ColLoopSmall => q.1.ordU0T.getD q.2 []) hvva (by unfold numSRegs; omega) hv_uT
                dsimp only at hsb; rw [y10] at hsb; obtain ⟨hx, hvvb, hrsvb, hmvb, hcvb, hsrvb, hsrvbo⟩ := hsb
                exact ⟨hx, hvvb, hrsvb.trans hrsva, hmvb.trans hmva, hcvb.trans hcva,
                  by rw [hsrvbo 4 (by unfold numSRegs; omega) (by decide), hsrva, hoT_ev ik],
                  by rw [hsrvb, hu0T_ev ik]⟩
            obtain ⟨rfl, hvv10, hrsv10, hmv10, hcv10, hsr10_4, hsr10_5⟩ := h10
            rcases y11 : doAoS quadHenselFn ((b, k), v10) with ⟨xy11, v11⟩
            have hy11 := step_doAoS_59 (x := (b, k)) aos59_quadHensel hvv10
            rw [y11] at hy11; obtain ⟨rfl, hvv11, hmv11, hcv11, haosy11⟩ := hy11
            have hqh := quadHenselFn_agrees hvv10.1
            rw [← haosy11] at hqh
            have hoff_eq : denomFillOffYFn ((b, k), u4) = ((b, k), v11) := by
              unfold denomFillOffYFn; simp only [runMemSteps_cons, runMemSteps_nil]
              rw [y1, y2, y3, y4, y5, y6, y7, y8, y9]
              change doAoS quadHenselFn (selOrd ((b, k), v9)) = _; rw [y10, y11]
            rw [hoff_eq] at b5; rcases Prod.mk.inj b5 with ⟨rfl, rfl⟩
            refine ⟨rfl, hvv11, by rw [hmv11, hmv10, hmv9, hmv8, hmv7, hmv6, hmv5, hmv4, hmv3, hmv2, hmv1],
              by rw [hcv11, hcv10, hcv9, hcv8, hcv7, hcv6, hcv5, hcv4, hcv3, hcv2, hcv1, hcapu4], ?_⟩
            rw [hqh.2.2.2, hrsv10, hc0_v9, hc1_v9, hsr10_4, hsr10_5]
            exact quadHensel_eq rfl (T.branch_equation ik (ε ik)) (by
              change (2 * PowerSeries.constantCoeff (T.Y ik (ε ik)) + PowerSeries.constantCoeff (T.L ik : PowerSeries (AdjoinRoot fPres))) * _ = 1
              rw [hL0_eq]; exact mul_inv_cancel₀ h2o_ne)
          · have hk_eq : k = 0 := by omega
            subst hk_eq
            have hik0 : ik = T.o := Fin.ext rfl
            simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte] at b5
            have heps0 : b.epsBits.getD 0 false = ε T.o := heps T.o
            rw [heps0] at b5
            have hcapu4 : ctrlMemCap u4.1 = Mlen_den := by rw [hcu4, hcu3, hcu2, hcu1, hcapk]
            cases hε0 : ε T.o
            · rw [hε0] at b5
              simp only [Bool.false_eq_true, ↓reduceIte] at b5
              have hb5 := step_doAoS_59 (x := (b, 0)) (aos59_runScan 0 2 0 0) hvu4
              rw [b5] at hb5; obtain ⟨hx, hvu5, hmu5, hcu5, haos5⟩ := hb5
              have hc2 := evalColSeries_runScan_zero hvu4.1 (a := 2) (b := 0) (c := 0) (by unfold numSlots; omega)
              rw [haos5.symm] at hc2
              refine ⟨hx, hvu5, hmu5, hcu5.trans hcapu4, ?_⟩
              rw [hc2, seriesZero_eq_truncSeries_zero, hik0, hε0]; simp [Family.Data.Y]; rfl
            · rw [hε0] at b5
              simp only [↓reduceIte] at b5
              have hb5 := step_doAoS_59 (x := (b, 0)) (aos59_runScan 18 2 1 0) hvu4
              rw [b5] at hb5; obtain ⟨hx, hvu5, hmu5, hcu5, haos5⟩ := hb5
              have hc2 := evalColSeries_runScan_constNat hvu4.1 (a := 2) (b := 1) (c := 0) (by unfold numSlots; omega) hm
              rw [haos5.symm] at hc2
              refine ⟨hx, hvu5, hmu5, hcu5.trans hcapu4, ?_⟩
              rw [hc2, Nat.cast_one, seriesConst_eq_truncSeries_C, map_one, hik0, hε0]; simp [Family.Data.Y]; rfl
        obtain ⟨rfl, hvu5, hmu5, hcapu5, hc2_u5⟩ := h5
        rcases b6 : storeColToMemFn 2 (fun q : ColLoopSmall => slotY (q.1.s - 1) q.2) ((b, k), u5) with ⟨xb6, u6⟩
        have hb6 := step_storeCol (x := (b, k)) (col := 2) (slotFn := fun q : ColLoopSmall => slotY (q.1.s - 1) q.2) hvu5 hsy_b
          (by rw [hcapu5]; exact hsy_b)
        dsimp only at hb6; rw [b6] at hb6; obtain ⟨rfl, hvu6, _, hcu6, hmu6, hpu6⟩ := hb6
        have hstep_eq : denomFillColStepFn ((b, k), stk) = ((b, k + 1), u6) := by
          unfold denomFillColStepFn denomFillColBodyFn
          simp only [runMemSteps_cons, runMemSteps_nil, b1, b2, b3, b4]
          change (((storeColToMemFn 2 (fun q : ColLoopSmall => slotY (q.1.s - 1) q.2) (yStep ((b, k), u4))).1.1,
            min ((storeColToMemFn 2 (fun q : ColLoopSmall => slotY (q.1.s - 1) q.2) (yStep ((b, k), u4))).1.2 + 1)
              (storeColToMemFn 2 (fun q : ColLoopSmall => slotY (q.1.s - 1) q.2) (yStep ((b, k), u4))).1.1.s),
            (storeColToMemFn 2 (fun q : ColLoopSmall => slotY (q.1.s - 1) q.2) (yStep ((b, k), u4))).2) = _
          rw [b5, b6, Nat.min_eq_left hk]
        rw [hstep_eq]
        refine ⟨rfl, hvu6, hcu6.trans hcapu5,
          by rw [hpu6 slotA (by unfold slotA slotY; omega) hsa_b, hmu5, hpu4 slotA (by unfold slotA slotX; omega) hsa_b, hmu3, hmu2, hmu1, hPak],
          by rw [hpu6 slotR (by unfold slotR slotY; omega) hsr_b, hmu5, hpu4 slotR (by unfold slotR slotX; omega) hsr_b, hmu3, hmu2, hmu1, hPrk],
          by rw [hpu6 slotS (by unfold slotS slotY; omega) hss_b, hmu5, hpu4 slotS (by unfold slotS slotX; omega) hss_b, hmu3, hmu2, hmu1, hPsk],
          ?_, ?_⟩
        · intro i hi
          have hisx_b : (slotX i.val + 1) * L ≤ Mlen_den :=
            (Nat.mul_le_mul_right L (by unfold slotX seriesOffAxis; have := i.isLt; omega)).trans hoff_le
          by_cases hik : i.val = k
          · have : i = ik := Fin.ext hik; subst this
            rw [hpu6 (slotX ik.val) (by unfold slotX slotY; have := ik.isLt; omega) hisx_b, hmu5, hmu4, hc6_3]
          · rw [hpu6 (slotX i.val) (by unfold slotX slotY; have := i.isLt; omega) hisx_b, hmu5,
              hpu4 (slotX i.val) (by unfold slotX; omega) hisx_b, hmu3, hmu2, hmu1, hXk i (by omega)]
        · intro i hi
          have hisy_b : (slotY m i.val + 1) * L ≤ Mlen_den :=
            (Nat.mul_le_mul_right L (by unfold slotY seriesOffAxis; have := i.isLt; omega)).trans hoff_le
          by_cases hik : i.val = k
          · have : i = ik := Fin.ext hik; subst this
            rw [hmu6, hc2_u5]
          · rw [hpu6 (slotY m i.val) (by unfold slotY; omega) hisy_b, hmu5,
              hpu4 (slotY m i.val) (by unfold slotY slotX; have := i.isLt; omega) hisy_b, hmu3, hmu2, hmu1, hYk i (by omega)]
    obtain ⟨hfst, hvF, hcapF, hPaF, hPrF, hPsF, hXF, hYF⟩ := hinv b.s le_rfl
    have heq : denomFillColLoopFn (b, st1) = (b, (denomFillColStepFn^[b.s] ((b, 0), st1)).2) := by
      unfold denomFillColLoopFn; dsimp only; rw [hfst]
    rw [heq] at eC; rcases Prod.mk.inj eC with ⟨rfl, rfl⟩
    exact ⟨rfl, hvF, hcapF, hPaF, hPrF, hPsF, fun i => hXF i i.isLt, fun i => hYF i i.isLt⟩
  obtain ⟨rfl, hv2, hcap2, hPa2, hPr2, hPs2, hX2, hY2⟩ := hC_spec
  -- 3. `denomFillNzLoopFn`: populates `MemHasNzGrid` while preserving `MemHasRingData`!
  rcases eN : denomFillNzLoopFn (b, st2) with ⟨x3, st3⟩
  have h59_st2 : getIReg st2.1 5 = m ∧ getIReg st2.1 9 = 3 ^ m := by
    have hL := denomFill_59_lines b stDen0 hv0
    rw [eL] at hL
    have hC := denomFill_59_col b st1 hL.1
    rw [eC] at hC
    exact ⟨hC.2.1.trans (hL.2.1.trans (by simp [stDen0, mkInitCtrl, getIReg])),
      hC.2.2.trans (hL.2.2.trans (by simp [stDen0, mkInitCtrl, getIReg]))⟩
  have hN_spec : x3 = b ∧ ValidMemState ctx L Mlen_den Mlen_den st3 ∧
      getIReg st3.1 5 = m ∧ getIReg st3.1 9 = 3 ^ m ∧
      (∀ idx < seriesNzBase m L (3 ^ m), st3.2.2.getD idx (rZero ctx.2.length) = st2.2.2.getD idx (rZero ctx.2.length)) ∧
      MemHasNzGrid ctx m K (3 ^ m) st3.2.2 b.nzGrid := by
    set w := 2 * m + 13
    have hw_pos : 0 < w := by dsimp only [w]; omega
    have htot : nzGridTotal b = 3 ^ m * w := by unfold nzGridTotal; rw [hnzlen]
    have hbit_dec : ∀ bit : Bool,
        decide ((if bit then rOne ctx.1 ctx.2.length else rZero ctx.2.length).getD 0 0 ≠ 0) = bit := by
      intro bit; cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte, rZero]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hm), List.getElem_replicate]; decide
      · simp only [↓reduceIte, rOne]
        rcases hl : ctx.2.length with _ | m'
        · exfalso; exact absurd hl (Nat.ne_of_gt hm)
        · simp [rConst, Nat.mod_eq_of_lt hp_gt1]
    have hinv : ∀ k ≤ 3 ^ m * w,
        let stk := denomFillNzStepFn^[k] ((b, 0), st2)
        stk.1 = (b, k) ∧ ValidMemState ctx L Mlen_den Mlen_den stk.2 ∧
        getIReg stk.2.1 5 = m ∧ getIReg stk.2.1 9 = 3 ^ m ∧
        (∀ idx < seriesNzBase m L (3 ^ m), stk.2.2.2.getD idx (rZero ctx.2.length) = st2.2.2.getD idx (rZero ctx.2.length)) ∧
        (∀ code < 3 ^ m, ∀ kIdx < w, code * w + kIdx < k →
          decide ((stk.2.2.2.getD (idxNzT m L (3 ^ m) code kIdx) (rZero ctx.2.length)).getD 0 0 ≠ 0) =
            ((b.nzGrid.getD code []).getD kIdx (false, false)).1 ∧
          decide ((stk.2.2.2.getD (idxNzP m L (3 ^ m) code kIdx) (rZero ctx.2.length)).getD 0 0 ≠ 0) =
            ((b.nzGrid.getD code []).getD kIdx (false, false)).2) := by
      intro k hk; induction k with
      | zero => exact ⟨rfl, hv2, h59_st2.1, h59_st2.2, fun _ _ => rfl, fun _ _ _ _ h => by omega⟩
      | succ k ih =>
        obtain ⟨hfst_k, hvk, h5k, h9k, hbase_k, hnz_k⟩ := ih (Nat.le_of_succ_le hk)
        rw [Function.iterate_succ_apply']
        rcases heqk : denomFillNzStepFn^[k] ((b, 0), st2) with ⟨qk, stk⟩
        rw [heqk] at hfst_k hvk h5k h9k hbase_k hnz_k
        dsimp only at hfst_k hvk h5k h9k hbase_k hnz_k; subst hfst_k
        have h4k : getIReg stk.1 4 = L := hvk.1.1.2.2.2.2.2.1
        have hcapk : ctrlMemCap stk.1 = Mlen_den := by unfold ctrlMemCap; rw [h5k, h4k, h9k]
        set code := k / w; set kIdx := k % w
        have hc_lt : code < 3 ^ m := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hk)
        have hk_lt : kIdx < w := Nat.mod_lt k hw_pos
        have hT_bd := idxNzT_bounds (L := L) hc_lt hk_lt
        have hP_bd := idxNzP_bounds (L := L) hc_lt hk_lt
        have hT_ne_P : idxNzT m L (3 ^ m) code kIdx ≠ idxNzP m L (3 ^ m) code kIdx := by unfold idxNzT idxNzP; omega
        -- Execute the 4 steps of `denomFillNzBodyFn`:
        set valT := if ((b.nzGrid.getD code []).getD kIdx (false, false)).1 = true
          then rOne ctx.1 ctx.2.length else rZero ctx.2.length
        have hvalT_eq : (if ((b.nzGrid.getD code []).getD kIdx (false, false)).1 = true
            then rOne (modSafe stk.1.1.1) stk.1.1.2.length else rZero stk.1.1.2.length) = valT := by
          rw [hvk.1.1.1, modSafe_eq hM]
        have hveT : ValidElem ctx valT := by dsimp only [valT]; split_ifs; exact rOne_valid hM; exact validElem_rZero hctx
        set c1 := setIReg (setSReg stk.1 0 valT) 3 (idxNzT m L (3 ^ m) code kIdx)
        have htgtT_eq : min (idxNzT (getIReg stk.1 5) (getIReg stk.1 4) (getIReg stk.1 9) code kIdx) (ctrlMemCap stk.1) =
            idxNzT m L (3 ^ m) code kIdx := by rw [h5k, h4k, h9k, hcapk]; exact Nat.min_eq_left hT_bd.2.le
        have h5_1 : getIReg c1 5 = m := (getIReg_set_ne (by simp [setSReg, hvk.1.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide)).trans h5k
        have h9_1 : getIReg c1 9 = 3 ^ m := (getIReg_set_ne (by simp [setSReg, hvk.1.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide)).trans h9k
        have h3_1 : getIReg c1 3 = idxNzT m L (3 ^ m) code kIdx :=
          getIReg_set_eq (by simp [setSReg, hvk.1.1.2.2.2.1]) (by unfold numIRegs; omega)
        have hs0_1 : getSReg c1 0 = valT := by
          dsimp only [c1]; change getSReg (setSReg stk.1 0 valT) 0 = valT
          exact getSReg_set_eq hvk.1.1.2.2.2.2.2.2.1 (by unfold numSRegs; omega)
        have hv1' : ValidMemState ctx L Mlen_den Mlen_den (c1, stk.2.1, stk.2.2) :=
          ⟨⟨validCtrl_setIReg (validCtrl_setSReg (k := 0) hvk.1.1 hveT) (by decide) hT_bd.2.le, hvk.1.2⟩,
            hvk.2.1, hvk.2.2.1, by simp [h5_1, h9_1, Mlen_den]⟩
        set s2 := memWriteFromSRegFn (c1, stk.2.1, stk.2.2)
        have hs2_sp := memWriteFromSRegFn_spec (K := K) hv1' (by rw [h3_1]; exact hT_bd.2)
        obtain ⟨hv2'_raw, _, hm2', hir2', _⟩ := hs2_sp
        have hv2' : ValidMemState ctx L Mlen_den Mlen_den s2 := hv2'_raw
        rw [h3_1, hs0_1] at hm2'
        have h5_2 : getIReg s2.1 5 = m := (hir2' 5 (by unfold numIRegs; omega) (by decide) (by decide)).trans h5_1
        have h9_2 : getIReg s2.1 9 = 3 ^ m := (hir2' 9 (by unfold numIRegs; omega) (by decide) (by decide)).trans h9_1
        have h4_2 : getIReg s2.1 4 = L := hv2'.1.1.2.2.2.2.2.1
        have hcap2' : ctrlMemCap s2.1 = Mlen_den := by unfold ctrlMemCap; rw [h5_2, h4_2, h9_2]
        set valP := if ((b.nzGrid.getD code []).getD kIdx (false, false)).2 = true
          then rOne ctx.1 ctx.2.length else rZero ctx.2.length
        have hvalP_eq : (if ((b.nzGrid.getD code []).getD kIdx (false, false)).2 = true
            then rOne (modSafe s2.1.1.1) s2.1.1.2.length else rZero s2.1.1.2.length) = valP := by
          rw [hv2'.1.1.1, modSafe_eq hM]
        have hveP : ValidElem ctx valP := by dsimp only [valP]; split_ifs; exact rOne_valid hM; exact validElem_rZero hctx
        set c3 := setIReg (setSReg s2.1 0 valP) 3 (idxNzP m L (3 ^ m) code kIdx)
        have htgtP_eq : min (idxNzP (getIReg s2.1 5) (getIReg s2.1 4) (getIReg s2.1 9) code kIdx) (ctrlMemCap s2.1) =
            idxNzP m L (3 ^ m) code kIdx := by rw [h5_2, h4_2, h9_2, hcap2']; exact Nat.min_eq_left hP_bd.2.le
        have h5_3 : getIReg c3 5 = m := (getIReg_set_ne (by simp [setSReg, hv2'.1.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide)).trans h5_2
        have h9_3 : getIReg c3 9 = 3 ^ m := (getIReg_set_ne (by simp [setSReg, hv2'.1.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide)).trans h9_2
        have h3_3 : getIReg c3 3 = idxNzP m L (3 ^ m) code kIdx :=
          getIReg_set_eq (by simp [setSReg, hv2'.1.1.2.2.2.1]) (by unfold numIRegs; omega)
        have hs0_3 : getSReg c3 0 = valP := by
          dsimp only [c3]; change getSReg (setSReg s2.1 0 valP) 0 = valP
          exact getSReg_set_eq hv2'.1.1.2.2.2.2.2.2.1 (by unfold numSRegs; omega)
        have hv3' : ValidMemState ctx L Mlen_den Mlen_den (c3, s2.2.1, s2.2.2) :=
          ⟨⟨validCtrl_setIReg (validCtrl_setSReg (k := 0) hv2'.1.1 hveP) (by decide) hP_bd.2.le, hv2'.1.2⟩,
            hv2'.2.1, hv2'.2.2.1, by simp [h5_3, h9_3, Mlen_den]⟩
        set s4 := memWriteFromSRegFn (c3, s2.2.1, s2.2.2)
        have hs4_sp := memWriteFromSRegFn_spec (K := K) hv3' (by rw [h3_3]; exact hP_bd.2)
        obtain ⟨hv4', _, hm4', hir4', _⟩ := hs4_sp
        rw [h3_3, hs0_3] at hm4'
        have hstep_eq : denomFillNzStepFn ((b, k), stk) = ((b, k + 1), s4) := by
          unfold denomFillNzStepFn denomFillNzBodyFn
          simp only [runMemSteps_cons, runMemSteps_nil, htot, Nat.min_eq_left hk]
          rw [show 2 * (b.s - 1) + 13 = w from rfl, hvalT_eq, htgtT_eq]
          change ((b, k + 1), memWriteFromSRegFn (setIReg (setSReg s2.1 0 _) 3 _, s2.2.1, s2.2.2)) = _
          rw [hvalP_eq, htgtP_eq]
        rw [hstep_eq]
        have hget_set : ∀ (xs : List RingElem) (j idx' : ℕ) (v : RingElem),
            j < xs.length → idx' < xs.length →
            (listSet xs j v).getD idx' (rZero ctx.2.length) =
              if idx' = j then v else xs.getD idx' (rZero ctx.2.length) := fun xs j idx' v _ hi =>
          listSet_getD xs j idx' v (rZero ctx.2.length) hi
        refine ⟨rfl, hv4',
          (hir4' 5 (by unfold numIRegs; omega) (by decide) (by decide)).trans h5_3,
          (hir4' 9 (by unfold numIRegs; omega) (by decide) (by decide)).trans h9_3,
          ?_, ?_⟩
        · intro idx hidx
          have hltM : idx < Mlen_den := hidx.trans_le (by unfold Mlen_den seriesMemLen; omega)
          rw [hm4', hget_set _ _ _ _ (by rw [hv2'.2.1]; exact hP_bd.2) (by rw [hv2'.2.1]; exact hltM),
            if_neg (by omega), hm2', hget_set _ _ _ _ (by rw [hvk.2.1]; exact hT_bd.2) (by rw [hvk.2.1]; exact hltM),
            if_neg (by omega)]
          exact hbase_k idx hidx
        · intro c' hc' ki' hki' hlt'
          have hT'_bd := idxNzT_bounds (L := L) hc' hki'
          have hP'_bd := idxNzP_bounds (L := L) hc' hki'
          by_cases heq' : c' * w + ki' = k
          · have hc_eq : c' = code := by
              dsimp only [code]; rw [← heq', mul_comm, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt hki', add_zero]
            have hk_eq : ki' = kIdx := by
              dsimp only [kIdx]; rw [← heq', mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hki']
            subst hc_eq; subst hk_eq
            constructor
            · rw [hm4', hget_set _ _ _ _ (by rw [hv2'.2.1]; exact hP_bd.2) (by rw [hv2'.2.1]; exact hT_bd.2),
                if_neg hT_ne_P, hm2', hget_set _ _ _ _ (by rw [hvk.2.1]; exact hT_bd.2) (by rw [hvk.2.1]; exact hT_bd.2),
                if_pos rfl]
              exact hbit_dec _
            · rw [hm4', hget_set _ _ _ _ (by rw [hv2'.2.1]; exact hP_bd.2) (by rw [hv2'.2.1]; exact hP_bd.2),
                if_pos rfl]
              exact hbit_dec _
          · have hne_idx : c' * w + ki' ≠ code * w + kIdx := by
              have hdiv : code * w + kIdx = k := by dsimp only [code, kIdx]; rw [mul_comm]; exact Nat.div_add_mod k w
              omega
            have hT_ne_T : idxNzT m L (3 ^ m) c' ki' ≠ idxNzT m L (3 ^ m) code kIdx := by
              unfold idxNzT; dsimp only [w] at hne_idx; omega
            have hT_ne_P' : idxNzT m L (3 ^ m) c' ki' ≠ idxNzP m L (3 ^ m) code kIdx := by
              unfold idxNzT idxNzP; dsimp only [w] at hne_idx; omega
            have hP_ne_T' : idxNzP m L (3 ^ m) c' ki' ≠ idxNzT m L (3 ^ m) code kIdx := by
              unfold idxNzT idxNzP; dsimp only [w] at hne_idx; omega
            have hP_ne_P : idxNzP m L (3 ^ m) c' ki' ≠ idxNzP m L (3 ^ m) code kIdx := by
              unfold idxNzP; dsimp only [w] at hne_idx; omega
            have hprev := hnz_k c' hc' ki' hki' (by omega)
            constructor
            · rw [hm4', hget_set _ _ _ _ (by rw [hv2'.2.1]; exact hP_bd.2) (by rw [hv2'.2.1]; exact hT'_bd.2),
                if_neg hT_ne_P', hm2', hget_set _ _ _ _ (by rw [hvk.2.1]; exact hT_bd.2) (by rw [hvk.2.1]; exact hT'_bd.2),
                if_neg hT_ne_T]
              exact hprev.1
            · rw [hm4', hget_set _ _ _ _ (by rw [hv2'.2.1]; exact hP_bd.2) (by rw [hv2'.2.1]; exact hP'_bd.2),
                if_neg hP_ne_P, hm2', hget_set _ _ _ _ (by rw [hvk.2.1]; exact hT_bd.2) (by rw [hvk.2.1]; exact hP'_bd.2),
                if_neg hP_ne_T']
              exact hprev.2
    obtain ⟨hfst, hvF, h5F, h9F, hbaseF, hnzF⟩ := hinv (3 ^ m * w) le_rfl
    have heq : denomFillNzLoopFn (b, st2) = (b, (denomFillNzStepFn^[3 ^ m * w] ((b, 0), st2)).2) := by
      unfold denomFillNzLoopFn; dsimp only; rw [htot, hfst]
    rw [heq] at eN; rcases Prod.mk.inj eN with ⟨rfl, rfl⟩
    refine ⟨rfl, hvF, h5F, h9F, hbaseF, fun c' hc' ki' hki' => hnzF c' hc' ki' hki' ?_⟩
    have h1 : (c' + 1) * w ≤ 3 ^ m * w := Nat.mul_le_mul_right w hc'
    have h2 : (c' + 1) * w = c' * w + w := by ring
    omega
  obtain ⟨rfl, hv3, h5_3, h9_3, hbase3, hNz3⟩ := hN_spec
  -- 4. `denomCommonMemoSeries_agrees` on `st3`:
  let evalBr : Project.Ring (Fin b.s) (AdjoinRoot fPres) →+* PowerSeries (AdjoinRoot fPres) :=
    (Pi.evalRingHom (fun _ : Fin b.s → Bool => PowerSeries (AdjoinRoot fPres)) ε).comp
      (RingHom.snd (AdjoinRoot fPres) _)
  let rdPS : RingData (Fin (m + 1)) (PowerSeries (AdjoinRoot fPres)) :=
    { a := P.a, r := P.r, s := P.s,
      X := fun i => P.ξ (finCongr eqS i),
      y := fun i => T.Y (finCongr eqS i) (ε (finCongr eqS i)) }
  have hRD3 : MemHasRingData ctx m K st3.2.2 (rdPS.map (ECIdentity.Uniqueness.cut (AdjoinRoot fLift) K)) := by
    have hmem_slot : ∀ sl < seriesOffAxis m,
        memSeriesJet ctx K sl st3.2.2 =
          ECIdentity.Uniqueness.cut (AdjoinRoot fLift) K (toPowerSeries (memSeriesTrunc ctx K sl st2.2.2)) := by
      intro sl hsl
      unfold memSeriesJet memSeriesTrunc
      congr 2; funext ⟨j, hj⟩
      have hidx : sl * L + j < seriesNzBase m L (3 ^ m) := by
        have h1 : (sl + 1) * L ≤ seriesOffAxis m * L := Nat.mul_le_mul_right L hsl
        have h2 : seriesOffAxis m * L ≤ seriesNzBase m L (3 ^ m) := by
          unfold seriesNzBase seriesNumSlots seriesOffDP seriesOffRow; exact Nat.mul_le_mul_right L (by omega)
        have h3 : sl * L + j < (sl + 1) * L := by
          have : (sl + 1) * L = sl * L + L := by ring
          dsimp only [L] at this ⊢; omega
        omega
      rw [hbase3 (sl * L + j) hidx]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hmem_slot slotA (by unfold slotA seriesOffAxis; omega), hPa2]; exact cut_toPowerSeries_truncSeries _
    · rw [hmem_slot slotR (by unfold slotR seriesOffAxis; omega), hPr2]; exact cut_toPowerSeries_truncSeries _
    · rw [hmem_slot slotS (by unfold slotS seriesOffAxis; omega), hPs2]; exact cut_toPowerSeries_truncSeries _
    · intro i
      rw [hmem_slot (slotX i.val) (by unfold slotX seriesOffAxis; have := i.isLt; omega),
        show memSeriesTrunc ctx K (slotX i.val) st2.2.2 = memSeriesTrunc ctx K (slotX (finCongr eqS i).val) st2.2.2 from rfl,
        hX2 (finCongr eqS i)]; exact cut_toPowerSeries_truncSeries _
    · intro i
      rw [hmem_slot (slotY m i.val) (by unfold slotY seriesOffAxis; have := i.isLt; omega),
        show memSeriesTrunc ctx K (slotY m i.val) st2.2.2 = memSeriesTrunc ctx K (slotY m (finCongr eqS i).val) st2.2.2 from rfl,
        hY2 (finCongr eqS i)]; exact cut_toPowerSeries_truncSeries _
  have hNzM : NzGridMatches m
      (fun v => BranchPrepPT.sphereNz (bigChartInput D) (aComp n) (dComp n) (gComp n) (BComp n) (YComp n)
        (v ∘ (finCongr eqS).symm)) b.nzGrid :=
    sphereNzGrid_matches (bigChartInput D) (aComp n) (dComp n) (gComp n) (BComp n) (YComp n)
  rcases e4 : denomCommonMemoSeriesFn st3 with ⟨c4, rs4, m4⟩
  set st4 : MemState := (c4, rs4, m4)
  have hv4 : ValidMemState ctx L Mlen_den Mlen_den st4 := by
    have h := memValidPres_denomCommonMemoSeries ctx L Mlen_den Mlen_den st3 hv3
    rwa [e4] at h
  have hden4 := denomCommonMemoSeries_agrees (K := K) hv3 hm h5_3 h9_3 hRD3 hNz3 hNzM
  rw [e4] at hden4
  have hD0_eq : ExplicitDenom.denomCommon rdPS 0 (List.finRange (m + 1))
      (fun v => BranchPrepPT.sphereNz (bigChartInput D) (aComp n) (dComp n) (gComp n) (BComp n) (YComp n)
        (v ∘ (finCongr eqS).symm)) = D₀.2 ε := by
    haveI : Fact (Nat.Prime (Primary.projected D.val.val).1.presentation.p) :=
      ⟨(Primary.projected D.val.val).1.presentation.prime_p⟩
    haveI : Fact (Irreducible fPres) := fRemOfPres_irreducible (Primary.projected D.val.val).1.presentation
    have hmap := ExplicitDenom.denomCommon_map evalBr
      (familyRingData T) T.o (List.finRange b.s)
      (BranchPrepPT.sphereNz (bigChartInput D) (aComp n) (dComp n) (gComp n) (BComp n) (YComp n))
    exact (denomCommon_cast eqS ((familyRingData T).map evalBr)
      (BranchPrepPT.sphereNz (bigChartInput D) (aComp n) (dComp n) (gComp n) (BComp n) (YComp n))).trans hmap.symm
  have hcolDen4 : evalColSeries fPres ctx colDen K st4.2.1 = truncSeries K (D₀.2 ε) := by
    rw [← truncSeries_toPowerSeries (evalColSeries fPres ctx colDen K st4.2.1), truncSeries_eq_iff_cut]
    exact hden4.trans (congrArg (ECIdentity.Uniqueness.cut (AdjoinRoot fPres) K) hD0_eq)
  -- 5. `denomBinPowFn`: raises `colDen` to `b.e₀` into `col 3`
  have hcap4 : ctrlMemCap st4.1 = Mlen_den := by
    have h59_4 := denomCommonMemoSeries_keep59 hv3 h5_3 h9_3
    rw [e4] at h59_4
    unfold ctrlMemCap; rw [h59_4.1, h59_4.2, show getIReg st4.1 4 = L from hv4.1.1.2.2.2.2.2.1]
  set c4' := setIRegCap 2 (fun _ => b.e₀) st4.1
  have hv4' : ValidMemState ctx L Mlen_den Mlen_den (c4', st4.2.1, st4.2.2) :=
    memValidPres_setIRegCap (r := 2) (by decide) (by decide) (by decide) (fun _ => b.e₀) ctx L Mlen_den Mlen_den st4 hv4
  have hir2_4' : getIReg c4' 2 = b.e₀ := by
    unfold c4' setIRegCap
    rw [getIReg_set_eq hv4.1.1.2.2.2.1 (by unfold numIRegs; omega), hcap4]
    exact Nat.min_eq_left he0_le
  rcases e5 : denomBinPowFn (b, st4) with ⟨x5, st5⟩
  have hv5 : ValidMemState ctx L Mlen_den Mlen_den st5 := by
    have h := (memStep_denomBinPow.vp ctx L Mlen_den Mlen_den (encode b).width b st4 hv4 le_rfl).1
    rwa [e5] at h
  have hcol3_5 : evalColSeries fPres ctx 3 K st5.2.1 = truncSeries K ((D₀.2 ε) ^ b.e₀) := by
    have hag := (seriesBinPowFn_agrees (dst := 3) (src := colDen) (base := 4) (tmp := 5) (mulScr := 15) (eReg := 2)
      hv4'.1 hm (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega)
      (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by unfold numIRegs; omega) (by decide) (by decide) (by decide)).1
    have hag' : evalColSeries fPres ctx 3 K (seriesBinPowFn 3 colDen 4 5 15 2 (c4', st4.2.1)).2 =
        seriesPow (evalColSeries fPres ctx colDen K st4.2.1) (getIReg c4' 2) := hag
    have hst5_rs : st5.2.1 = (seriesBinPowFn 3 colDen 4 5 15 2 (c4', st4.2.1)).2 := by
      have h : (denomBinPowFn (b, st4)).2.2.1 = (seriesBinPowFn 3 colDen 4 5 15 2 (c4', st4.2.1)).2 := rfl
      rwa [e5] at h
    rw [hst5_rs, hag', hcolDen4, hir2_4', seriesPow_agrees]
  -- 6. Store `col 3` of `st5` into `bwD0Pow = 2` of `mem_work`:
  have hst5_eq : denomComputeOnDenFn b (getIReg st.1 4) = st5 := by
    dsimp only [denomComputeOnDenFn]
    rw [h4, hnzlen]
    change (denomBinPowFn (b, denomCommonMemoSeriesFn (denomFillNzLoopFn (b, (denomFillColLoopFn (b, (denomFillLinesFn (b, stDen0)).2)).2)).2)).2 = _
    rw [eL, eC, eN, e4, e5]
  have hvMid : ValidMemState ctx L B Mlen (st.1, st5.2.1, st.2.2) :=
    ⟨⟨hv.1.1, hv5.1.2⟩, hv.2.1, hv.2.2.1, hv.2.2.2⟩
  have hd0_b := (slot_mul_le_work (bw_lt_work bwD0Pow (by decide))).trans hMlen
  have hd0_c := (slot_mul_le_work (bw_lt_work bwD0Pow (by decide))).trans hCap
  have hst_sp := step_storeCol (x := b) (col := 3) (slotFn := fun _ : BranchScalarInput => bwD0Pow) hvMid hd0_b hd0_c
  dsimp only at hst_sp
  have hres_eq : res = storeColToMemFn 3 (fun _ => bwD0Pow) (b, (st.1, st5.2.1, st.2.2)) := by
    dsimp only [res, denomPowMemFn]; rw [hst5_eq]
  rw [hres_eq]
  refine ⟨hst_sp.1, hst_sp.2.1, hst_sp.2.2.2.1,
    hst_sp.2.2.2.2.1.trans hcol3_5,
    fun sl hsl hne => hst_sp.2.2.2.2.2 sl hne ((slot_mul_le_work hsl).trans hMlen)⟩

/-- Exported `StackVM.Machine` realizing `denomPowMemFn`. -/
noncomputable def denomPowMachine : StackVM.Machine :=
  Classical.choose denomPowMachine_spaceRuns

end DenomPow

/-! ## Section 3: Full Stage A (`branchPrepStageFn`, `branchPrepMemFn`, `branchPrepMachine`, `branchPrepMachine_spec`) -/

section BranchPrep

/-- Combined in-place Stage A transformer on `(b, st_work)`:
runs `anchorAndColFn`, then `pairLoopFn`, then `denomPowMemFn`. -/
def branchPrepStageFn (p : BranchScalarInput × MemState) : BranchScalarInput × MemState :=
  denomPowMemFn (pairLoopFn (anchorAndColFn p))

private lemma branchPrepStageFn_fst (p : BranchScalarInput × MemState) :
    (branchPrepStageFn p).1 = p.1 := by
  have hcol_fst : ∀ (j : ℕ) (q : ColLoopSmall × MemState), (colLoopStepFn^[j] q).1.1 = q.1.1 := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro q; rw [Function.iterate_succ_apply']
      have h1 : (colLoopStepFn (colLoopStepFn^[j] q)).1.1 = (colLoopStepFn^[j] q).1.1 := by
        unfold colLoopStepFn; simp only [runMemSteps_cons, runMemSteps_nil]
        set q1 := colPointPartFn (colLoopStepFn^[j] q)
        have hq1 : q1.1 = (colLoopStepFn^[j] q).1 := colPointPartFn_fst _
        split_ifs
        · rw [colWeightPartFn_fst, colPointPartFn_fst]
        · exact congrArg Prod.fst (colPointPartFn_fst _)
      exact h1.trans (ih q)
  have hpair_fst : ∀ (j : ℕ) (q : PairLoopSmall × MemState), (pairStepFn^[j] q).1.1 = q.1.1 := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro q; rw [Function.iterate_succ_apply']
      have h1 : (pairStepFn (pairStepFn^[j] q)).1.1 = (pairStepFn^[j] q).1.1 := by
        unfold pairStepFn; simp only [runMemSteps_cons, runMemSteps_nil, pairBodyFn_fst]
      exact h1.trans (ih q)
  have h1 : (anchorAndColFn p).1 = p.1 := by
    unfold anchorAndColFn colLoopFn
    exact (hcol_fst _ _).trans (anchorPrepFn_fst p)
  have h2 : (pairLoopFn (anchorAndColFn p)).1 = p.1 := by
    unfold pairLoopFn
    exact (hpair_fst _ _).trans h1
  unfold branchPrepStageFn denomPowMemFn
  exact h2

/-- Canonical initial `MemState` for standalone Stage A (`mem_work` of length `branchWorkSlots b.s * (b.K_deg + 1)`). -/
def mkBranchWorkInit (b : BranchScalarInput) : MemState :=
  let ctx : RingCtx := (b.p, b.fRem)
  let L := b.K_deg + 1
  let Mlen := branchWorkSlots b.s * L
  (mkInitCtrl ctx L (b.s - 1) 0, List.replicate L (mkZeroRow ctx), List.replicate Mlen (rZero ctx.2.length))

/-- Pure functional semantics of standalone `branchPrepMachine`:
produces the fully populated Stage-A `MemState` `(c_work, rs_work, mem_work)` from `b : BranchScalarInput`. -/
def branchPrepMemFn (b : BranchScalarInput) : MemState :=
  (branchPrepStageFn (b, mkBranchWorkInit b)).2

/-- In-place Stage A `SpaceRuns` on any preallocated `smallMemStore b st s u`
(works for ANY `Mlen ≥ branchWorkSlots b.s * (K + 1)`, including `branchWorkSlots + groupUnitSlots` for Stage B!). -/
theorem branchPrepOnMem_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ (ctx : RingCtx) (K B Mlen Wx : ℕ) (b : BranchScalarInput) (st : MemState) (s u : Word),
        ctx = (b.p, b.fRem) →
        b.nzGrid.length = 3 ^ (b.s - 1) →
        0 < b.s →
        ValidMemState ctx (K + 1) B Mlen st →
        (encode b).width ≤ Wx →
        b.s ≤ Wx →
        let L := K + 1
        let m := b.s - 1
        let Mlen_den := seriesMemLen m L (3 ^ m)
        let N_den := 3 ^ (m + 1) * (2 * (m + 1) + 13)
        let B_max := max B Mlen_den
        let res := branchPrepStageFn (b, st)
        SpaceRuns M
          (smallMemStore b st s u)
          (smallMemStore res.1 res.2 s u)
          (C * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
            (D_unit ctx B_max + Wx + 2) ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen_den + memWidthBound ctx Mlen +
            s.length + u.length +
            C * (N_den * L * D_ring ctx ^ k + (D_unit ctx B_max + Wx + 2) ^ k)) := by
  obtain ⟨M₁, C₁, k₁, hM₁⟩ := anchorAndColFn_spaceRuns
  obtain ⟨M₂, C₂, k₂, hM₂⟩ := pairLoopFn_spaceRuns
  obtain ⟨M₃, C₃, k₃, hM₃⟩ := denomPowMachine_spaceRuns
  refine ⟨M₁.seq (M₂.seq M₃), C₁ + C₂ + C₃, max (max k₁ k₂) k₃,
    fun ctx K B Mlen Wx b st s u hctx hnzlen hs_pos hv hwb hbs => ?_⟩
  set L := K + 1
  set m := b.s - 1
  set Mlen_den := seriesMemLen m L (3 ^ m)
  set N_den := 3 ^ (m + 1) * (2 * (m + 1) + 13)
  set B_max := max B Mlen_den
  set kM := max (max k₁ k₂) k₃
  have hDB_le : D_unit ctx B ≤ D_unit ctx B_max := by
    have : B.size ≤ B_max.size := Nat.size_le_size (le_max_left B Mlen_den)
    unfold D_unit ctrlWidthBound numIRegs; omega
  have hbase_pos : 1 ≤ D_unit ctx B_max + Wx + 2 := by omega
  -- State 1: after `anchorAndColFn`
  rcases e1 : anchorAndColFn (b, st) with ⟨b1, st1⟩
  have hvp1 : b1 = b ∧ ValidMemState ctx L B Mlen st1 := by
    have ha := memStep_anchorPrep.vp ctx L B Mlen Wx b st hv hwb
    have hfa := anchorPrepFn_fst (b, st)
    rcases ea : anchorPrepFn (b, st) with ⟨xa, sa⟩
    rw [ea] at ha hfa; dsimp only at ha hfa; subst xa
    have hcol : ∀ j ≤ b.s, (colLoopStepFn^[j] ((b, 0), sa)).1 = (b, j) ∧
        ValidMemState ctx L B Mlen (colLoopStepFn^[j] ((b, 0), sa)).2 := by
      intro j hj; induction j with
      | zero => exact ⟨rfl, ha.1⟩
      | succ j ih =>
        obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hj)
        rw [Function.iterate_succ_apply']
        rcases heq : colLoopStepFn^[j] ((b, 0), sa) with ⟨qj, sj⟩
        rw [heq] at h1 h2; dsimp only at h1 h2; subst h1
        have hstep := memStep_colLoopStep_bounded b ctx L B Mlen (encode (b, b.s)).width j sj h2
          (by change (encode b).width + (encode j).width + 1 ≤ (encode b).width + (encode b.s).width + 1
              rw [width_encode_nat, width_encode_nat]; have := Nat.size_le_size (Nat.le_of_succ_le hj); omega)
          le_rfl
        have hfst : (colLoopStepFn ((b, j), sj)).1 = (b, j + 1) := by
          unfold colLoopStepFn; simp only [runMemSteps_cons, runMemSteps_nil]
          have hpt := colPointPartFn_fst ((b, j), sj)
          have hwt : (if 0 < (colPointPartFn ((b, j), sj)).1.2
              then colWeightPartFn (colPointPartFn ((b, j), sj)) else colPointPartFn ((b, j), sj)).1 = (b, j) := by
            rw [hpt]; by_cases h0 : 0 < j
            · simp only [h0, ↓reduceIte]; rw [colWeightPartFn_fst, hpt]
            · simp only [h0, ↓reduceIte]; exact hpt
          rw [hwt]; simp [Nat.min_eq_left hj]
        exact ⟨hfst, hstep.1⟩
    have hfin : anchorAndColFn (b, st) = (b, (colLoopStepFn^[b.s] ((b, 0), sa)).2) := by
      unfold anchorAndColFn colLoopFn; dsimp only; rw [ea]; dsimp only; rw [(hcol b.s le_rfl).1]
    rw [hfin] at e1
    have ⟨hb1, hst1⟩ := Prod.mk.inj e1
    exact ⟨hb1.symm, hst1 ▸ (hcol b.s le_rfl).2⟩
  obtain ⟨hb1_eq, hv1⟩ := hvp1; subst b1
  -- State 2: after `pairLoopFn`
  rcases e2 : pairLoopFn (b, st1) with ⟨b2, st2⟩
  have hvp2 : b2 = b ∧ ValidMemState ctx L B Mlen st2 := by
    have hiter : ∀ j ≤ b.s * b.s, (pairStepFn^[j] ((b, 0), st1)).1 = (b, j) ∧
        ValidMemState ctx L B Mlen (pairStepFn^[j] ((b, 0), st1)).2 := by
      intro j hj; induction j with
      | zero => exact ⟨rfl, hv1⟩
      | succ j ih =>
        obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hj)
        rw [Function.iterate_succ_apply']
        rcases heq : pairStepFn^[j] ((b, 0), st1) with ⟨⟨qb, qk⟩, sj⟩
        rw [heq] at h1 h2; dsimp only at h1 h2
        rcases Prod.mk.inj h1.symm with ⟨rfl, rfl⟩
        have hpb := memStep_pairBody.vp ctx L B Mlen (encode (b, j)).width (b, j) sj h2 le_rfl
        have hff := pairBodyFn_fst ((b, j), sj)
        have hs_eq : pairStepFn ((b, j), sj) = ((b, j + 1), (pairBodyFn ((b, j), sj)).2) := by
          unfold pairStepFn; simp only [runMemSteps_cons, runMemSteps_nil, hff, Nat.min_eq_left hj]
        rw [hs_eq]; exact ⟨rfl, hpb.1⟩
    have hfin : pairLoopFn (b, st1) = (b, (pairStepFn^[b.s * b.s] ((b, 0), st1)).2) := by
      unfold pairLoopFn; dsimp only; rw [(hiter (b.s * b.s) le_rfl).1]
    rw [hfin] at e2
    have ⟨hb2, hst2⟩ := Prod.mk.inj e2
    exact ⟨hb2.symm, hst2 ▸ (hiter (b.s * b.s) le_rfl).2⟩
  obtain ⟨hb2_eq, hv2⟩ := hvp2; subst b2
  have hr1 := hM₁ ctx L B Mlen Wx b st s u hv hwb hbs; rw [e1] at hr1
  have hr2 := hM₂ ctx L B Mlen Wx b st1 s u hv1 hwb hbs; rw [e2] at hr2
  have hr3 := hM₃ ctx K B Mlen Wx b st2 s u hctx hnzlen hs_pos hv2 hwb hbs
  have hfin : branchPrepStageFn (b, st) = denomPowMemFn (b, st2) := by
    unfold branchPrepStageFn; rw [e1, e2]
  rw [hfin]
  have hk1 : (D_unit ctx B + Wx + 2) ^ k₁ ≤ (D_unit ctx B_max + Wx + 2) ^ kM :=
    (Nat.pow_le_pow_left (by omega) k₁).trans (Nat.pow_le_pow_right hbase_pos ((le_max_left k₁ k₂).trans (le_max_left _ _)))
  have hk2 : (D_unit ctx B + Wx + 2) ^ k₂ ≤ (D_unit ctx B_max + Wx + 2) ^ kM :=
    (Nat.pow_le_pow_left (by omega) k₂).trans (Nat.pow_le_pow_right hbase_pos ((le_max_right k₁ k₂).trans (le_max_left _ _)))
  have hk3 : (D_unit ctx B_max + Wx + 2) ^ k₃ ≤ (D_unit ctx B_max + Wx + 2) ^ kM :=
    Nat.pow_le_pow_right hbase_pos (le_max_right _ _)
  have hDr3 : D_ring ctx ^ k₃ ≤ D_ring ctx ^ kM :=
    Nat.pow_le_pow_right (by have := D_ring_ge_three ctx; omega) (le_max_right _ _)
  have hfac12 : (Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 ≤
      N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 := by
    have := Nat.mul_le_mul_right ((L + 1) ^ 2) (show Mlen + L + 1 ≤ Mlen_den + Mlen + L + 1 by omega)
    omega
  refine (seq_space hr1 (seq_space hr2 hr3)).mono ?_ ?_
  · have ht1 : C₁ * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ k₁ ≤
        C₁ * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
          (D_unit ctx B_max + Wx + 2) ^ kM :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C₁ hfac12) hk1
    have ht2 : C₂ * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ k₂ ≤
        C₂ * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
          (D_unit ctx B_max + Wx + 2) ^ kM :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C₂ hfac12) hk2
    have ht3 := Nat.mul_le_mul_left (C₃ * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) hk3
    have hdist : (C₁ + C₂ + C₃) * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
          (D_unit ctx B_max + Wx + 2) ^ kM =
        C₁ * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B_max + Wx + 2) ^ kM +
        C₂ * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B_max + Wx + 2) ^ kM +
        C₃ * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B_max + Wx + 2) ^ kM := by ring
    dsimp only [N_den, Mlen_den, B_max, L, m] at ht1 ht2 ht3 hdist ⊢; omega
  · have hs1 : C₁ * (D_unit ctx B + Wx + 2) ^ k₁ ≤ (C₁ + C₂ + C₃) * (N_den * L * D_ring ctx ^ kM + (D_unit ctx B_max + Wx + 2) ^ kM) :=
      (Nat.mul_le_mul (by omega) hk1).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    have hs2 : C₂ * (D_unit ctx B + Wx + 2) ^ k₂ ≤ (C₁ + C₂ + C₃) * (N_den * L * D_ring ctx ^ kM + (D_unit ctx B_max + Wx + 2) ^ kM) :=
      (Nat.mul_le_mul (by omega) hk2).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    have hs3 : C₃ * (N_den * L * D_ring ctx ^ k₃ + (D_unit ctx B_max + Wx + 2) ^ k₃) ≤
        (C₁ + C₂ + C₃) * (N_den * L * D_ring ctx ^ kM + (D_unit ctx B_max + Wx + 2) ^ kM) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.mul_le_mul_left _ hDr3) hk3)
    dsimp only [N_den, Mlen_den, B_max, L, m] at hs1 hs2 hs3 ⊢; omega

/-- Exported in-place Stage A `StackVM.Machine` (`branchPrepOnMemMachine`). -/
noncomputable def branchPrepOnMemMachine : StackVM.Machine :=
  Classical.choose branchPrepOnMem_spaceRuns

set_option maxHeartbeats 1200000 in
/-- Helper `SpaceRuns` for standalone `branchPrepMachine`: allocates `mem_work`, `rs_work`, `c_init`
from `b : BranchScalarInput` and runs `branchPrepOnMemMachine`. -/
theorem branchPrepMachine_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ (b : BranchScalarInput) (Wx : ℕ) (s u : Word),
        let ctx : RingCtx := (b.p, b.fRem)
        let L := b.K_deg + 1
        let m := b.s - 1
        let Mlen_work := branchWorkSlots b.s * L
        let Mlen_den := seriesMemLen m L (3 ^ m)
        let N_den := 3 ^ (m + 1) * (2 * (m + 1) + 13)
        ValidRingCtx ctx →
        b.nzGrid.length = 3 ^ m →
        0 < b.s →
        (encode b).width ≤ Wx →
        b.s ≤ Wx →
        SpaceRuns M
          (io ((encode b).bits ++ s) u)
          (smallMemStore b (branchPrepMemFn b) s u)
          (C * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen_work + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
            (D_unit ctx Mlen_den + Wx + 2) ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen_den + memWidthBound ctx Mlen_work +
            s.length + u.length +
            C * (N_den * L * D_ring ctx ^ k + (D_unit ctx Mlen_den + Wx + 2) ^ k)) := by
  obtain ⟨C_al, k_al, hAlloc⟩ := allocArray_space
  obtain ⟨M_stage, C_st, k_st, hM_stage⟩ := branchPrepOnMem_spaceRuns
  have hb := P.input (fun b : BranchScalarInput => encode b)
  have bp := bsiP hb
  have hctx_P : P (fun b : BranchScalarInput => encode b) (fun b => (b.p, b.fRem)) :=
    bp.p.pair bp.fRem
  have hrem_sm := bp.fRem.length_small
  have hL_P := bp.K_deg.nadd (P.const _ 1)
  have hs_P := bp.s
  have hMwork_P : P (fun b : BranchScalarInput => encode b) (fun b => branchWorkSlots b.s * (b.K_deg + 1)) :=
    ((((P.const _ 11).nadd ((P.const _ 4).nmul hs_P)).nadd (hs_P.nmul hs_P)).nmul hL_P).congr fun _ => by
      unfold branchWorkSlots; rfl
  have hrZero_P : P (fun b : BranchScalarInput => encode b) (fun b => encode (rZero b.fRem.length)) :=
    P.of_raw (OuterVMKit.P_rZero bp.fRem.length hrem_sm).raw
  have hRow0_P : P (fun b : BranchScalarInput => encode b) (fun b => encode (mkZeroRow (b.p, b.fRem))) :=
    P.of_raw (P_mkZeroRow hctx_P hrem_sm).raw
  have hcInit_P : P (fun b : BranchScalarInput => encode b)
      (fun b => mkInitCtrl (b.p, b.fRem) (b.K_deg + 1) (b.s - 1) 0) :=
    P_mkInitCtrl hctx_P hrem_sm hL_P (hs_P.nsub (P.const _ 1)) (P.const _ 0)
  obtain ⟨M_p1, k_p1, hM_p1⟩ := P_spaceRuns_tight (X := fun b : BranchScalarInput => encode b)
    (f := fun b => (b, (branchWorkSlots b.s * (b.K_deg + 1), encode (rZero b.fRem.length))))
    (hb.pair (hMwork_P.pair hrZero_P))
  obtain ⟨M_p2, k_p2, hM_p2⟩ := P_spaceRuns_tight (X := fun b : BranchScalarInput => encode b)
    (f := fun b => (b, (b.K_deg + 1, encode (mkZeroRow (b.p, b.fRem)))))
    (hb.pair (hL_P.pair hRow0_P))
  obtain ⟨M_p3, k_p3, hM_p3⟩ := P_spaceRuns_tight (X := fun b : BranchScalarInput => encode b)
    (f := fun b => (b, mkInitCtrl (b.p, b.fRem) (b.K_deg + 1) (b.s - 1) 0))
    (hb.pair hcInit_P)
  let M_allocWork : StackVM.Machine := M_p1.seq (unpairTag.seq (stash.seq (allocArrayMachine.seq restore)))
  let M_allocRs : StackVM.Machine := M_p2.seq (unpairTag.seq (stash.seq (allocArrayMachine.seq restore)))
  let M_all : StackVM.Machine := M_allocWork.seq (M_allocRs.seq (M_p3.seq M_stage))
  let kMax := k_al + k_st + k_p1 + k_p2 + k_p3 + 2
  let C_sum := C_al + C_st + 200
  refine ⟨M_all, 100 * 4 ^ kMax * C_sum, kMax + 2, fun b Wx s u hctx hnzlen hs_pos hwb hbs => ?_⟩
  set ctx : RingCtx := (b.p, b.fRem)
  set L := b.K_deg + 1
  set m := b.s - 1
  set Mlen_work := branchWorkSlots b.s * L
  set Mlen_den := seriesMemLen m L (3 ^ m)
  set N_den := 3 ^ (m + 1) * (2 * (m + 1) + 13)
  set B_work := seriesMemLen m L 0
  have hBwork_le : B_work ≤ Mlen_den := by
    unfold B_work Mlen_den seriesMemLen seriesNzBase seriesNumSlots
    have h1 : seriesOffDP m * L ≤ (seriesOffDP m + 2 * 3 ^ m * (2 * m + 13)) * L :=
      Nat.mul_le_mul_right L (by omega)
    simp only [mul_zero, zero_mul, add_zero]
    omega
  have hBmax_eq : max B_work Mlen_den = Mlen_den := max_eq_right hBwork_le
  have hL_le_Bw : L ≤ B_work := by
    have h1 : 1 ≤ seriesNumSlots m 0 := by unfold seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis; omega
    have h2 : L ≤ seriesNumSlots m 0 * L := Nat.le_mul_of_pos_left L h1
    unfold B_work seriesMemLen seriesNzBase; omega
  have hm_le_Bw : m ≤ B_work := by
    have h1 : m ≤ seriesNumSlots m 0 := by unfold seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis; omega
    have h2 : seriesNumSlots m 0 ≤ seriesNumSlots m 0 * L := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    unfold B_work seriesMemLen seriesNzBase; omega
  have hMwork_le_Bw : Mlen_work ≤ B_work := by
    have h1 := branchWorkSlots_le_seriesNumSlots b.s hs_pos
    have h2 : branchWorkSlots b.s * L ≤ seriesNumSlots m 0 * L := Nat.mul_le_mul_right L h1
    unfold Mlen_work B_work seriesMemLen seriesNzBase; omega
  have hvInit : ValidMemState ctx L B_work Mlen_work (mkBranchWorkInit b) :=
    validMemState_mkInit hctx hL_le_Bw hm_le_Bw (Nat.zero_le _) le_rfl
  set D0 := D_unit ctx Mlen_den + Wx + 2
  have hD0_pos : 1 ≤ D0 := by dsimp only [D0]; omega
  have hD0_k : D0 ^ kMax ≤ D0 ^ (kMax + 2) := Nat.pow_le_pow_right hD0_pos (by omega)
  have hD0_1 : D0 ≤ D0 ^ (kMax + 2) := Nat.le_self_pow (by omega) D0
  have h4k_pos : 1 ≤ 4 ^ kMax := Nat.one_le_pow _ _ (by decide)
  have hcsum_pos : 1 ≤ C_sum := by dsimp only [C_sum]; omega
  have hrw_le_D0 : rowWidthBound ctx ≤ D0 := by
    have : rowWidthBound ctx ≤ D_unit ctx Mlen_den := by unfold D_unit; omega
    dsimp only [D0]; omega
  have hew_le_D0 : elemWidthBound ctx ≤ D0 := by
    have : elemWidthBound ctx ≤ rowWidthBound ctx := by unfold rowWidthBound numSlots; omega
    omega
  set W_tot := arrayWidthBound ctx L + memWidthBound ctx Mlen_den + memWidthBound ctx Mlen_work +
    s.length + u.length + 100 * 4 ^ kMax * C_sum * (N_den * L * D_ring ctx ^ (kMax + 2) + D0 ^ (kMax + 2))
  have hW_tot_eq : W_tot = arrayWidthBound ctx L + memWidthBound ctx Mlen_den + memWidthBound ctx Mlen_work +
      s.length + u.length +
      100 * (4 ^ kMax * C_sum * (N_den * L * D_ring ctx ^ (kMax + 2))) +
      100 * (4 ^ kMax * C_sum * D0 ^ (kMax + 2)) := by dsimp only [W_tot]; ring
  have h1' : D0 ^ kMax ≤ 4 ^ kMax * C_sum * D0 ^ (kMax + 2) :=
    hD0_k.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos h4k_pos hcsum_pos))
  have h2' : D0 ≤ 4 ^ kMax * C_sum * D0 ^ (kMax + 2) :=
    hD0_1.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos h4k_pos hcsum_pos))
  have hZ_nn : 0 ≤ 4 ^ kMax * C_sum * (N_den * L * D_ring ctx ^ (kMax + 2)) := Nat.zero_le _
  have hpow_b : ∀ e ≤ kMax, ((encode b).width + 2) ^ e ≤ D0 ^ kMax := fun e he =>
    (Nat.pow_le_pow_left (by dsimp only [D0]; omega) e).trans (Nat.pow_le_pow_right hD0_pos he)
  -- Phase 1: allocate `mem_work`
  set mem0 := List.replicate Mlen_work (rZero ctx.2.length)
  have hP1 : SpaceRuns M_allocWork (io ((encode b).bits ++ s) u)
      (io ((encode b).bits ++ (arrayBits (mem0.map encode) ++ s)) u)
      (C_al * (Mlen_work + 1) * (Mlen_work.size + elemWidthBound ctx + 2) ^ k_al +
        D0 ^ kMax + 12 * (encode b).width + 7) W_tot := by
    have h1 := hM_p1 b s u
    have h2 := unpairTag_space (encode b) (encode (Mlen_work, encode (rZero ctx.2.length))) s u
    have h3 := stash_space (encode b) ((encode (Mlen_work, encode (rZero ctx.2.length))).bits ++ s) u
    have h4 := hAlloc Mlen_work (encode (rZero ctx.2.length)) s ((encode b).bits ++ u)
    have hmap0 : List.replicate Mlen_work (encode (rZero ctx.2.length)) = mem0.map encode := by simp [mem0]
    rw [hmap0] at h4
    have h5 := restore_space (encode b) (arrayBits (mem0.map encode) ++ s) u
    have hew0 : (encode (rZero ctx.2.length)).width ≤ elemWidthBound ctx :=
      width_encode_ringElem_le (validElem_rZero hctx)
    have hMw_sz : Mlen_work.size + elemWidthBound ctx + 2 ≤ D0 := by
      have hsz : Mlen_work.size ≤ Mlen_den.size := Nat.size_le_size (hMwork_le_Bw.trans hBwork_le)
      have : Mlen_den.size + elemWidthBound ctx + 2 ≤ D_unit ctx Mlen_den := by
        have : elemWidthBound ctx ≤ rowWidthBound ctx := by unfold rowWidthBound numSlots; omega
        unfold D_unit ctrlWidthBound numIRegs; omega
      dsimp only [D0]; omega
    have hpow_p1 := hpow_b k_p1 (by dsimp only [kMax]; omega)
    have hpow_al : (Mlen_work.size + (encode (rZero ctx.2.length)).width + 2) ^ k_al ≤
        (Mlen_work.size + elemWidthBound ctx + 2) ^ k_al := Nat.pow_le_pow_left (by omega) k_al
    have hpow_alD : (Mlen_work.size + (encode (rZero ctx.2.length)).width + 2) ^ k_al ≤ D0 ^ (kMax + 2) :=
      (hpow_al.trans (Nat.pow_le_pow_left hMw_sz k_al)).trans (Nat.pow_le_pow_right hD0_pos (by dsimp only [kMax]; omega))
    have hw_m0 : (arrayBits (mem0.map encode)).length ≤ memWidthBound ctx Mlen_work :=
      arrayBits_mem_length_le List.length_replicate fun e he => by rw [List.mem_replicate] at he; rw [he.2]; exact validElem_rZero hctx
    refine (seq_space h1 (seq_space h2 (seq_space h3 (seq_space h4 h5)))).mono ?_ ?_
    · have := Nat.mul_le_mul_left (C_al * (Mlen_work + 1)) hpow_al; omega
    · simp only [List.length_append, Tree.bits_length]
      have hw_p : (encode (Mlen_work, encode (rZero ctx.2.length))).width ≤ D0 := by
        change (encode Mlen_work).width + (encode (rZero ctx.2.length)).width + 1 ≤ D0
        rw [width_encode_nat]; omega
      have hmul_mw : Mlen_work * (2 * (encode (rZero ctx.2.length)).width + 1) + 1 ≤ memWidthBound ctx Mlen_work := by
        unfold memWidthBound; exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega))
      have hcal : C_al * (Mlen_work.size + (encode (rZero ctx.2.length)).width + 2) ^ k_al ≤
          4 ^ kMax * C_sum * D0 ^ (kMax + 2) :=
        Nat.mul_le_mul (le_trans (show C_al ≤ C_sum by dsimp only [C_sum]; omega) (Nat.le_mul_of_pos_left _ h4k_pos)) hpow_alD
      have hwb_le_D0 : (encode b).width ≤ D0 := by dsimp only [D0]; omega
      rw [hW_tot_eq]; simp only [max_add_eq, add_max_eq]; repeat any_goals apply max_le
      all_goals linarith only [hZ_nn, hw_m0, hw_p, hmul_mw, hcal, hpow_p1, hwb_le_D0, h1', h2', hD0_pos]
  -- Phase 2: allocate `rs_work`
  set rs0 := List.replicate L (mkZeroRow ctx)
  have hP2 : SpaceRuns M_allocRs (io ((encode b).bits ++ (arrayBits (mem0.map encode) ++ s)) u)
      (io ((encode b).bits ++ (arrayBits (rs0.map encode) ++ (arrayBits (mem0.map encode) ++ s))) u)
      (C_al * (L + 1) * (L.size + rowWidthBound ctx + 2) ^ k_al + D0 ^ kMax + 12 * (encode b).width + 7) W_tot := by
    set tail1 := arrayBits (mem0.map encode) ++ s
    have h1 := hM_p2 b tail1 u
    have h2 := unpairTag_space (encode b) (encode (L, encode (mkZeroRow ctx))) tail1 u
    have h3 := stash_space (encode b) ((encode (L, encode (mkZeroRow ctx))).bits ++ tail1) u
    have h4 := hAlloc L (encode (mkZeroRow ctx)) tail1 ((encode b).bits ++ u)
    have hmap0 : List.replicate L (encode (mkZeroRow ctx)) = rs0.map encode := by simp [rs0]
    rw [hmap0] at h4
    have h5 := restore_space (encode b) (arrayBits (rs0.map encode) ++ tail1) u
    have hrw0 : (encode (mkZeroRow ctx)).width ≤ rowWidthBound ctx := width_encode_row_le (validRow_mkZeroRow hctx)
    have hL_sz : L.size + rowWidthBound ctx + 2 ≤ D0 := by
      have hsz : L.size ≤ Mlen_den.size := Nat.size_le_size (hL_le_Bw.trans hBwork_le)
      have : Mlen_den.size + rowWidthBound ctx + 2 ≤ D_unit ctx Mlen_den := by
        unfold D_unit ctrlWidthBound numIRegs; omega
      dsimp only [D0]; omega
    have hpow_p2 := hpow_b k_p2 (by dsimp only [kMax]; omega)
    have hpow_al : (L.size + (encode (mkZeroRow ctx)).width + 2) ^ k_al ≤ (L.size + rowWidthBound ctx + 2) ^ k_al :=
      Nat.pow_le_pow_left (by omega) k_al
    have hpow_alD : (L.size + (encode (mkZeroRow ctx)).width + 2) ^ k_al ≤ D0 ^ (kMax + 2) :=
      (hpow_al.trans (Nat.pow_le_pow_left hL_sz k_al)).trans (Nat.pow_le_pow_right hD0_pos (by dsimp only [kMax]; omega))
    have hw_m0 : (arrayBits (mem0.map encode)).length ≤ memWidthBound ctx Mlen_work :=
      arrayBits_mem_length_le List.length_replicate fun e he => by rw [List.mem_replicate] at he; rw [he.2]; exact validElem_rZero hctx
    have hw_r0 : (arrayBits (rs0.map encode)).length ≤ arrayWidthBound ctx L :=
      arrayBits_rows_le List.length_replicate fun r hr => by rw [List.mem_replicate] at hr; rw [hr.2]; exact validRow_mkZeroRow hctx
    refine (seq_space h1 (seq_space h2 (seq_space h3 (seq_space h4 h5)))).mono ?_ ?_
    · have := Nat.mul_le_mul_left (C_al * (L + 1)) hpow_al; omega
    · simp only [tail1, List.length_append, Tree.bits_length]
      have hw_p : (encode (L, encode (mkZeroRow ctx))).width ≤ D0 := by
        change (encode L).width + (encode (mkZeroRow ctx)).width + 1 ≤ D0; rw [width_encode_nat]; omega
      have hmul_rs : L * (2 * (encode (mkZeroRow ctx)).width + 1) + 1 ≤ arrayWidthBound ctx L := by
        unfold arrayWidthBound; exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega))
      have hcal : C_al * (L.size + (encode (mkZeroRow ctx)).width + 2) ^ k_al ≤
          4 ^ kMax * C_sum * D0 ^ (kMax + 2) :=
        Nat.mul_le_mul (le_trans (show C_al ≤ C_sum by dsimp only [C_sum]; omega) (Nat.le_mul_of_pos_left _ h4k_pos)) hpow_alD
      have hwb_le_D0 : (encode b).width ≤ D0 := by dsimp only [D0]; omega
      rw [hW_tot_eq]; simp only [max_add_eq, add_max_eq]; repeat any_goals apply max_le
      all_goals linarith only [hZ_nn, hw_m0, hw_r0, hw_p, hmul_rs, hcal, hpow_p2, hwb_le_D0, h1', h2', hD0_pos]
  -- Phase 3: build `c_init`
  have hP3 : SpaceRuns M_p3
      (io ((encode b).bits ++ (arrayBits (rs0.map encode) ++ (arrayBits (mem0.map encode) ++ s))) u)
      (smallMemStore b (mkBranchWorkInit b) s u)
      (D0 ^ kMax) W_tot := by
    set tail2 := arrayBits (rs0.map encode) ++ (arrayBits (mem0.map encode) ++ s)
    have hw_m0 : (arrayBits (mem0.map encode)).length ≤ memWidthBound ctx Mlen_work :=
      arrayBits_mem_length_le List.length_replicate fun e he => by rw [List.mem_replicate] at he; rw [he.2]; exact validElem_rZero hctx
    have hw_r0 : (arrayBits (rs0.map encode)).length ≤ arrayWidthBound ctx L :=
      arrayBits_rows_le List.length_replicate fun r hr => by rw [List.mem_replicate] at hr; rw [hr.2]; exact validRow_mkZeroRow hctx
    have hpow_p3 := hpow_b k_p3 (by dsimp only [kMax]; omega)
    refine (hM_p3 b tail2 u).mono hpow_p3 ?_
    simp only [tail2, List.length_append]
    have hwb_le_D0 : (encode b).width ≤ D0 := by dsimp only [D0]; omega
    rw [hW_tot_eq]; simp only [max_add_eq]; repeat any_goals apply max_le
    all_goals linarith only [hZ_nn, hw_m0, hw_r0, hpow_p3, hwb_le_D0, h1', h2', hD0_pos]
  -- Phase 4: run `M_stage`
  have hfst_stage : (branchPrepStageFn (b, mkBranchWorkInit b)).1 = b :=
    branchPrepStageFn_fst (b, mkBranchWorkInit b)
  have hP4_raw := hM_stage ctx b.K_deg B_work Mlen_work Wx b (mkBranchWorkInit b) s u rfl hnzlen hs_pos hvInit hwb hbs
  dsimp only at hP4_raw; rw [hBmax_eq] at hP4_raw
  have hP4 : SpaceRuns M_stage (smallMemStore b (mkBranchWorkInit b) s u)
      (smallMemStore b (branchPrepMemFn b) s u)
      (C_st * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen_work + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
        D0 ^ (kMax + 2)) W_tot := by
    have hpow_st : D0 ^ k_st ≤ D0 ^ (kMax + 2) := Nat.pow_le_pow_right hD0_pos (by dsimp only [kMax]; omega)
    have hDr_st : D_ring ctx ^ k_st ≤ D_ring ctx ^ (kMax + 2) :=
      Nat.pow_le_pow_right (by have := D_ring_ge_three ctx; omega) (by dsimp only [kMax]; omega)
    have hres_eq : smallMemStore (branchPrepStageFn (b, mkBranchWorkInit b)).1
        (branchPrepStageFn (b, mkBranchWorkInit b)).2 s u = smallMemStore b (branchPrepMemFn b) s u := by
      unfold branchPrepMemFn; rw [hfst_stage]
    rw [hres_eq] at hP4_raw
    refine hP4_raw.mono (Nat.mul_le_mul_left _ hpow_st) ?_
    have h1 : C_st * (N_den * L * D_ring ctx ^ k_st + D0 ^ k_st) ≤
        4 ^ kMax * C_sum * (N_den * L * D_ring ctx ^ (kMax + 2) + D0 ^ (kMax + 2)) :=
      Nat.mul_le_mul (le_trans (show C_st ≤ C_sum by dsimp only [C_sum]; omega) (Nat.le_mul_of_pos_left _ h4k_pos))
        (Nat.add_le_add (Nat.mul_le_mul_left _ hDr_st) hpow_st)
    have h1_dist : 4 ^ kMax * C_sum * (N_den * L * D_ring ctx ^ (kMax + 2) + D0 ^ (kMax + 2)) =
        4 ^ kMax * C_sum * (N_den * L * D_ring ctx ^ (kMax + 2)) + 4 ^ kMax * C_sum * D0 ^ (kMax + 2) := by ring
    rw [hW_tot_eq]
    dsimp only [L, Mlen_den, N_den, D0] at h1 h1_dist hZ_nn h2' ⊢
    linarith only [hZ_nn, h1, h1_dist, h2', hD0_pos]
  -- Combine Phases 1..4:
  refine (seq_space hP1 (seq_space hP2 (seq_space hP3 hP4))).mono ?_ (by simp only [max_self]; exact le_rfl)
  set U := (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen_work + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * D0 ^ (kMax + 2)
  have hfac_pos : 1 ≤ N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen_work + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 := by
    have := Nat.one_le_pow 4 (L + 1) (Nat.succ_pos L); omega
  have hU_ge_D : D0 ^ (kMax + 2) ≤ U := Nat.le_mul_of_pos_left _ hfac_pos
  have hU_ge_MD : (Mlen_den + Mlen_work + L + 1) * D0 ^ (kMax + 2) ≤ U := by
    have h1 : Mlen_den + Mlen_work + L + 1 ≤
        N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen_work + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 := by
      have := Nat.le_mul_of_pos_right (Mlen_den + Mlen_work + L + 1) (Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L))
      omega
    exact Nat.mul_le_mul_right _ h1
  have hMw_sz : Mlen_work.size + elemWidthBound ctx + 2 ≤ D0 := by
    have hsz : Mlen_work.size ≤ Mlen_den.size := Nat.size_le_size (hMwork_le_Bw.trans hBwork_le)
    have : Mlen_den.size + elemWidthBound ctx + 2 ≤ D_unit ctx Mlen_den := by
      have : elemWidthBound ctx ≤ rowWidthBound ctx := by unfold rowWidthBound numSlots; omega
      unfold D_unit ctrlWidthBound numIRegs; omega
    dsimp only [D0]; omega
  have hL_sz : L.size + rowWidthBound ctx + 2 ≤ D0 := by
    have hsz : L.size ≤ Mlen_den.size := Nat.size_le_size (hL_le_Bw.trans hBwork_le)
    have : Mlen_den.size + rowWidthBound ctx + 2 ≤ D_unit ctx Mlen_den := by
      unfold D_unit ctrlWidthBound numIRegs; omega
    dsimp only [D0]; omega
  have hAl1 : C_al * (Mlen_work + 1) * (Mlen_work.size + elemWidthBound ctx + 2) ^ k_al ≤ C_al * U := by
    have h1 := (Nat.mul_le_mul (show Mlen_work + 1 ≤ Mlen_den + Mlen_work + L + 1 by omega)
      ((Nat.pow_le_pow_left hMw_sz k_al).trans (Nat.pow_le_pow_right hD0_pos (by dsimp only [kMax]; omega)))).trans hU_ge_MD
    calc _ = C_al * ((Mlen_work + 1) * (Mlen_work.size + elemWidthBound ctx + 2) ^ k_al) := by ring
      _ ≤ C_al * U := Nat.mul_le_mul_left C_al h1
  have hAl2 : C_al * (L + 1) * (L.size + rowWidthBound ctx + 2) ^ k_al ≤ C_al * U := by
    have h1 := (Nat.mul_le_mul (show L + 1 ≤ Mlen_den + Mlen_work + L + 1 by omega)
      ((Nat.pow_le_pow_left hL_sz k_al).trans (Nat.pow_le_pow_right hD0_pos (by dsimp only [kMax]; omega)))).trans hU_ge_MD
    calc _ = C_al * ((L + 1) * (L.size + rowWidthBound ctx + 2) ^ k_al) := by ring
      _ ≤ C_al * U := Nat.mul_le_mul_left C_al h1
  have hRhs : 100 * 4 ^ kMax * C_sum *
      (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen_work + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * D0 ^ (kMax + 2) =
      100 * (4 ^ kMax * C_sum * U) := by dsimp only [U]; ring
  rw [hRhs]
  have hCalU : C_al * U ≤ 4 ^ kMax * C_sum * U :=
    Nat.mul_le_mul_right U (le_trans (show C_al ≤ C_sum by dsimp only [C_sum]; omega) (Nat.le_mul_of_pos_left _ h4k_pos))
  have hCstU : C_st * U ≤ 4 ^ kMax * C_sum * U :=
    Nat.mul_le_mul_right U (le_trans (show C_st ≤ C_sum by dsimp only [C_sum]; omega) (Nat.le_mul_of_pos_left _ h4k_pos))
  have hDU : D0 ≤ U := hD0_1.trans hU_ge_D
  have hDkU : D0 ^ kMax ≤ U := hD0_k.trans hU_ge_D
  have h1U : 1 ≤ U := hD0_pos.trans hDU
  have h200U : 200 * U ≤ 4 ^ kMax * C_sum * U :=
    Nat.mul_le_mul_right U (le_trans (show 200 ≤ C_sum by dsimp only [C_sum]; omega) (Nat.le_mul_of_pos_left _ h4k_pos))
  have hSt_eq : C_st * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen_work + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
      D0 ^ (kMax + 2) = C_st * U := by dsimp only [U]; ring
  rw [hSt_eq]
  omega

/-- Exported standalone Stage A `StackVM.Machine` (`branchPrepMachine`). -/
noncomputable def branchPrepMachine : StackVM.Machine :=
  Classical.choose branchPrepMachine_spaceRuns


end BranchPrep

end Sqrt12.OuterBranchVM
