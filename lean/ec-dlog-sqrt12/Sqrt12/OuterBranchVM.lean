import Sqrt12.OuterBranchVM4
import Mathlib.Tactic

/-!
# Stage A Master Algebraic Agreement & Standalone Specification (`OuterBranchVM`)

Thin wrapper over `Sqrt12.OuterBranchVM4` proving `branchPrepOnMem_agrees` and
`branchPrepMachine_spec` via opaque free-variable stage wrappers so Lean's
definitional-equality checker never unfolds `anchorAndColFn`, `pairLoopFn`,
`denomPowMemFn`, or `branchPrepStageFn` into `runMemSteps`.
-/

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

section BranchPrepSpec

private lemma step1_agrees_eq (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st : MemState}
    (hK : 0 < K)
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st)
    (hMlen : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ Mlen)
    (hCap : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ ctrlMemCap st.1)
    (r1 : BranchScalarInput × MemState)
    (e1 : anchorAndColFn (mkBranchScalarInput D εIdx, st) = r1) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let P := T.path ε
    let hs := T.seed ε
    let M := P.main hs
    let pb := ECSolve.Expand.pathBases P hs (fun i : Fin 0 => i.elim0)
    let S_tr := seriesRev (truncSeries K M.t) (PowerSeries.coeff 1 M.t)⁻¹
    r1.1 = b ∧
    ValidMemState ctx (K + 1) B Mlen r1.2 ∧
    ctrlMemCap r1.2.1 = ctrlMemCap st.1 ∧
    memSeriesTrunc ctx K bwTS r1.2.2.2 = truncSeries K M.t ∧
    memSeriesTrunc ctx K bwWeight r1.2.2.2 = truncSeries K (Project.weight T.y₀ T.Y ε) ∧
    memSeriesTrunc ctx K bwRevG r1.2.2.2 = seriesComp (truncSeries K pb.g.val) S_tr ∧
    memSeriesTrunc ctx K bwRevLam r1.2.2.2 = seriesComp (truncSeries K pb.lam.val) S_tr ∧
    memSeriesTrunc ctx K bwSt r1.2.2.2 = S_tr ∧
    memSeriesTrunc ctx K bwGamma r1.2.2.2 = truncSeries K M.γ.val ∧
    memSeriesTrunc ctx K bwRHom r1.2.2.2 =
      truncSeries K (PowerSeries.C (nodalX (T.z T.o)) - M.γ.val ^ 2 * M.home) ∧
    memSeriesTrunc ctx K bwPa r1.2.2.2 = truncSeries K P.a ∧
    memSeriesTrunc ctx K bwPr r1.2.2.2 = truncSeries K P.r ∧
    memSeriesTrunc ctx K bwPs r1.2.2.2 = truncSeries K P.s ∧
    (∀ i : Fin b.s,
      memSeriesTrunc ctx K (bwU i.val) r1.2.2.2 = truncSeries K (pb.U i).val ∧
      memSeriesTrunc ctx K (bwUInv b.s i.val) r1.2.2.2 = truncSeries K (pb.U i)⁻¹.val ∧
      memSeriesTrunc ctx K (bwRevU b.s i.val) r1.2.2.2 = seriesComp (truncSeries K (pb.U i).val) S_tr ∧
      memSeriesTrunc ctx K (bwRevAx b.s i.val) r1.2.2.2 = seriesComp (truncSeries K (pb.x i).val) S_tr) := by
  subst e1
  have h := anchorAndColFn_agrees D εIdx hz₂ hK hv hMlen hCap
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

private lemma step2_agrees_eq (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st1 : MemState}
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st1)
    (hMlen : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ Mlen)
    (hCap : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ ctrlMemCap st1.1)
    (hmTS : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwTS st1.2.2 =
      truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t)
    (hmSt : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwSt st1.2.2 =
      seriesRev (truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t)
        (PowerSeries.coeff 1 ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
          ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t)⁻¹)
    (hmU : ∀ i : Fin (mkBranchScalarInput D εIdx).s,
      memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K (bwU i.val) st1.2.2 =
        truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).arg
          ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)) i).val)
    (hmUInv : ∀ i : Fin (mkBranchScalarInput D εIdx).s,
      memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K
        (bwUInv (mkBranchScalarInput D εIdx).s i.val) st1.2.2 =
        truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).arg
          ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)) i)⁻¹.val)
    (r2 : BranchScalarInput × MemState)
    (e2 : pairLoopFn (mkBranchScalarInput D εIdx, st1) = r2) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let P := T.path ε
    let hs := T.seed ε
    let M := P.main hs
    let pb := ECSolve.Expand.pathBases P hs (fun i : Fin 0 => i.elim0)
    let S_tr := seriesRev (truncSeries K M.t) (PowerSeries.coeff 1 M.t)⁻¹
    r2.1 = b ∧
    ValidMemState ctx (K + 1) B Mlen r2.2 ∧
    ctrlMemCap r2.2.1 = ctrlMemCap st1.1 ∧
    (∀ i j : Fin b.s,
      memSeriesTrunc ctx K (bwRevAy b.s i.val j.val) r2.2.2.2 =
        seriesComp (truncSeries K (pb.y i j).val) S_tr) ∧
    (∀ sl < 11 + 4 * b.s,
      memSeriesTrunc ctx K sl r2.2.2.2 = memSeriesTrunc ctx K sl st1.2.2) := by
  subst e2
  exact pairLoopFn_agrees D εIdx hz₂ hv hMlen hCap hmTS hmSt hmU hmUInv

private lemma step3_agrees_eq (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st2 : MemState}
    (hK : 0 < K)
    (he0_le : (mkBranchScalarInput D εIdx).e₀ ≤
      seriesMemLen ((mkBranchScalarInput D εIdx).s - 1) (K + 1) (3 ^ ((mkBranchScalarInput D εIdx).s - 1)))
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st2)
    (hMlen : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ Mlen)
    (hCap : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ ctrlMemCap st2.1)
    (r3 : BranchScalarInput × MemState)
    (e3 : denomPowMemFn (mkBranchScalarInput D εIdx, st2) = r3) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let n := ECIdentity.Rate.bits D.val.val.q
    let D₀ := ExplicitDenom.denomCommon (familyRingData T) T.o (List.finRange b.s)
      (BranchPrepPT.sphereNz (bigChartInput D) (aComp n) (dComp n) (gComp n) (BComp n) (YComp n))
    r3.1 = b ∧
    ValidMemState ctx (K + 1) B Mlen r3.2 ∧
    ctrlMemCap r3.2.1 = ctrlMemCap st2.1 ∧
    memSeriesTrunc ctx K bwD0Pow r3.2.2.2 = truncSeries K ((D₀.2 ε) ^ b.e₀) ∧
    (∀ sl < branchWorkSlots b.s, sl ≠ bwD0Pow →
      memSeriesTrunc ctx K sl r3.2.2.2 = memSeriesTrunc ctx K sl st2.2.2) := by
  subst e3
  exact denomPowMachine_agrees D εIdx hz₂ hK he0_le hv hMlen hCap

private lemma branchPrep_chain_combine
    {ctx : RingCtx} {K B Mlen : ℕ} {b : BranchScalarInput} {st : MemState}
    (r1 r2 r3 res : BranchScalarInput × MemState)
    (hres : res = r3)
    {t_s wt_s d0_s revG_s revLam_s st_s gam_s rhom_s pa_s pr_s ps_s :
      TruncSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K}
    {u_s uInv_s revU_s revAx_s : Fin b.s → TruncSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K}
    {revAy_s : Fin b.s → Fin b.s → TruncSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K}
    (h1 : r1.1 = b ∧ ValidMemState ctx (K + 1) B Mlen r1.2 ∧ ctrlMemCap r1.2.1 = ctrlMemCap st.1 ∧
      memSeriesTrunc ctx K bwTS r1.2.2.2 = t_s ∧
      memSeriesTrunc ctx K bwWeight r1.2.2.2 = wt_s ∧
      memSeriesTrunc ctx K bwRevG r1.2.2.2 = revG_s ∧
      memSeriesTrunc ctx K bwRevLam r1.2.2.2 = revLam_s ∧
      memSeriesTrunc ctx K bwSt r1.2.2.2 = st_s ∧
      memSeriesTrunc ctx K bwGamma r1.2.2.2 = gam_s ∧
      memSeriesTrunc ctx K bwRHom r1.2.2.2 = rhom_s ∧
      memSeriesTrunc ctx K bwPa r1.2.2.2 = pa_s ∧
      memSeriesTrunc ctx K bwPr r1.2.2.2 = pr_s ∧
      memSeriesTrunc ctx K bwPs r1.2.2.2 = ps_s ∧
      (∀ i : Fin b.s,
        memSeriesTrunc ctx K (bwU i.val) r1.2.2.2 = u_s i ∧
        memSeriesTrunc ctx K (bwUInv b.s i.val) r1.2.2.2 = uInv_s i ∧
        memSeriesTrunc ctx K (bwRevU b.s i.val) r1.2.2.2 = revU_s i ∧
        memSeriesTrunc ctx K (bwRevAx b.s i.val) r1.2.2.2 = revAx_s i))
    (h2 : r2.1 = b ∧ ValidMemState ctx (K + 1) B Mlen r2.2 ∧ ctrlMemCap r2.2.1 = ctrlMemCap r1.2.1 ∧
      (∀ i j : Fin b.s, memSeriesTrunc ctx K (bwRevAy b.s i.val j.val) r2.2.2.2 = revAy_s i j) ∧
      (∀ sl < 11 + 4 * b.s, memSeriesTrunc ctx K sl r2.2.2.2 = memSeriesTrunc ctx K sl r1.2.2.2))
    (h3 : r3.1 = b ∧ ValidMemState ctx (K + 1) B Mlen r3.2 ∧ ctrlMemCap r3.2.1 = ctrlMemCap r2.2.1 ∧
      memSeriesTrunc ctx K bwD0Pow r3.2.2.2 = d0_s ∧
      (∀ sl < branchWorkSlots b.s, sl ≠ bwD0Pow →
        memSeriesTrunc ctx K sl r3.2.2.2 = memSeriesTrunc ctx K sl r2.2.2.2)) :
    res.1 = b ∧ ValidMemState ctx (K + 1) B Mlen res.2 ∧ ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    memSeriesTrunc ctx K bwTS res.2.2.2 = t_s ∧
    memSeriesTrunc ctx K bwWeight res.2.2.2 = wt_s ∧
    memSeriesTrunc ctx K bwD0Pow res.2.2.2 = d0_s ∧
    memSeriesTrunc ctx K bwRevG res.2.2.2 = revG_s ∧
    memSeriesTrunc ctx K bwRevLam res.2.2.2 = revLam_s ∧
    memSeriesTrunc ctx K bwSt res.2.2.2 = st_s ∧
    memSeriesTrunc ctx K bwGamma res.2.2.2 = gam_s ∧
    memSeriesTrunc ctx K bwRHom res.2.2.2 = rhom_s ∧
    memSeriesTrunc ctx K bwPa res.2.2.2 = pa_s ∧
    memSeriesTrunc ctx K bwPr res.2.2.2 = pr_s ∧
    memSeriesTrunc ctx K bwPs res.2.2.2 = ps_s ∧
    (∀ i : Fin b.s,
      memSeriesTrunc ctx K (bwU i.val) res.2.2.2 = u_s i ∧
      memSeriesTrunc ctx K (bwUInv b.s i.val) res.2.2.2 = uInv_s i ∧
      memSeriesTrunc ctx K (bwRevU b.s i.val) res.2.2.2 = revU_s i ∧
      memSeriesTrunc ctx K (bwRevAx b.s i.val) res.2.2.2 = revAx_s i) ∧
    (∀ i j : Fin b.s, memSeriesTrunc ctx K (bwRevAy b.s i.val j.val) res.2.2.2 = revAy_s i j) := by
  subst hres
  obtain ⟨_, _, hc1, hts1, hwt1, hrg1, hrl1, hst1, hgm1, hrh1, hpa1, hpr1, hps1, hcols1⟩ := h1
  obtain ⟨_, _, hc2, hpairs2, hpre2⟩ := h2
  obtain ⟨hx3, hv3, hc3, hd03, hpre3⟩ := h3
  refine ⟨hx3, hv3, hc3.trans (hc2.trans hc1),
    (hpre3 bwTS (bw_lt_work _ (by decide)) (by decide)).trans ((hpre2 bwTS (by unfold bwTS; omega)).trans hts1),
    (hpre3 bwWeight (bw_lt_work _ (by decide)) (by decide)).trans ((hpre2 bwWeight (by unfold bwWeight; omega)).trans hwt1),
    hd03,
    (hpre3 bwRevG (bw_lt_work _ (by decide)) (by decide)).trans ((hpre2 bwRevG (by unfold bwRevG; omega)).trans hrg1),
    (hpre3 bwRevLam (bw_lt_work _ (by decide)) (by decide)).trans ((hpre2 bwRevLam (by unfold bwRevLam; omega)).trans hrl1),
    (hpre3 bwSt (bw_lt_work _ (by decide)) (by decide)).trans ((hpre2 bwSt (by unfold bwSt; omega)).trans hst1),
    (hpre3 bwGamma (bw_lt_work _ (by decide)) (by decide)).trans ((hpre2 bwGamma (by unfold bwGamma; omega)).trans hgm1),
    (hpre3 bwRHom (bw_lt_work _ (by decide)) (by decide)).trans ((hpre2 bwRHom (by unfold bwRHom; omega)).trans hrh1),
    (hpre3 bwPa (bw_lt_work _ (by decide)) (by decide)).trans ((hpre2 bwPa (by unfold bwPa; omega)).trans hpa1),
    (hpre3 bwPr (bw_lt_work _ (by decide)) (by decide)).trans ((hpre2 bwPr (by unfold bwPr; omega)).trans hpr1),
    (hpre3 bwPs (bw_lt_work _ (by decide)) (by decide)).trans ((hpre2 bwPs (by unfold bwPs; omega)).trans hps1),
    fun i => ⟨
      (hpre3 _ (bwU_lt_work i.isLt) (by unfold bwU bwD0Pow; omega)).trans
        ((hpre2 _ (by unfold bwU; have := i.isLt; omega)).trans (hcols1 i).1),
      (hpre3 _ (bwUInv_lt_work i.isLt) (by unfold bwUInv bwD0Pow; omega)).trans
        ((hpre2 _ (by unfold bwUInv; have := i.isLt; omega)).trans (hcols1 i).2.1),
      (hpre3 _ (bwRevU_lt_work i.isLt) (by unfold bwRevU bwD0Pow; omega)).trans
        ((hpre2 _ (by unfold bwRevU; have := i.isLt; omega)).trans (hcols1 i).2.2.1),
      (hpre3 _ (bwRevAx_lt_work i.isLt) (by unfold bwRevAx bwD0Pow; omega)).trans
        ((hpre2 _ (by unfold bwRevAx; have := i.isLt; omega)).trans (hcols1 i).2.2.2)⟩,
    fun i j => (hpre3 _ (bwRevAy_lt_work i.isLt j.isLt) (by unfold bwRevAy bwD0Pow; omega)).trans (hpairs2 i j)⟩

/-- **Exact algebraic agreement of `branchPrepStageFn`** on ALL `11 + 4 * s + s * s` slots of `mem_work`! -/
theorem branchPrepOnMem_agrees (D : BigInput) (εIdx : ℕ)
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
    let P := T.path ε
    let hs := T.seed ε
    let M := P.main hs
    let pb := ECSolve.Expand.pathBases P hs (fun i : Fin 0 => i.elim0)
    let S_tr := seriesRev (truncSeries K M.t) (PowerSeries.coeff 1 M.t)⁻¹
    let n := ECIdentity.Rate.bits D.val.val.q
    let D₀ := ExplicitDenom.denomCommon (familyRingData T) T.o (List.finRange b.s)
      (BranchPrepPT.sphereNz (bigChartInput D) (aComp n) (dComp n) (gComp n) (BComp n) (YComp n))
    let res := branchPrepStageFn (b, st)
    res.1 = b ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    memSeriesTrunc ctx K bwTS res.2.2.2 = truncSeries K M.t ∧
    memSeriesTrunc ctx K bwWeight res.2.2.2 = truncSeries K (Project.weight T.y₀ T.Y ε) ∧
    memSeriesTrunc ctx K bwD0Pow res.2.2.2 = truncSeries K ((D₀.2 ε) ^ b.e₀) ∧
    memSeriesTrunc ctx K bwRevG res.2.2.2 = seriesComp (truncSeries K pb.g.val) S_tr ∧
    memSeriesTrunc ctx K bwRevLam res.2.2.2 = seriesComp (truncSeries K pb.lam.val) S_tr ∧
    memSeriesTrunc ctx K bwSt res.2.2.2 = S_tr ∧
    memSeriesTrunc ctx K bwGamma res.2.2.2 = truncSeries K M.γ.val ∧
    memSeriesTrunc ctx K bwRHom res.2.2.2 =
      truncSeries K (PowerSeries.C (nodalX (T.z T.o)) - M.γ.val ^ 2 * M.home) ∧
    memSeriesTrunc ctx K bwPa res.2.2.2 = truncSeries K P.a ∧
    memSeriesTrunc ctx K bwPr res.2.2.2 = truncSeries K P.r ∧
    memSeriesTrunc ctx K bwPs res.2.2.2 = truncSeries K P.s ∧
    (∀ i : Fin b.s,
      memSeriesTrunc ctx K (bwU i.val) res.2.2.2 = truncSeries K (pb.U i).val ∧
      memSeriesTrunc ctx K (bwUInv b.s i.val) res.2.2.2 = truncSeries K (pb.U i)⁻¹.val ∧
      memSeriesTrunc ctx K (bwRevU b.s i.val) res.2.2.2 = seriesComp (truncSeries K (pb.U i).val) S_tr ∧
      memSeriesTrunc ctx K (bwRevAx b.s i.val) res.2.2.2 = seriesComp (truncSeries K (pb.x i).val) S_tr) ∧
    (∀ i j : Fin b.s,
      memSeriesTrunc ctx K (bwRevAy b.s i.val j.val) res.2.2.2 =
        seriesComp (truncSeries K (pb.y i j).val) S_tr) := by
  intro b ctx T ε P hs M pb S_tr n D₀ res
  rcases e1 : anchorAndColFn (mkBranchScalarInput D εIdx, st) with ⟨x1, s1⟩
  have h1 := step1_agrees_eq D εIdx hz₂ hK hv hMlen hCap (x1, s1) e1
  rcases e2 : pairLoopFn (mkBranchScalarInput D εIdx, s1) with ⟨x2, s2⟩
  have h2 := step2_agrees_eq D εIdx hz₂ h1.2.1 hMlen (by rw [h1.2.2.1]; exact hCap)
    h1.2.2.2.1 h1.2.2.2.2.2.2.2.1
    (fun i => (h1.2.2.2.2.2.2.2.2.2.2.2.2.2 i).1)
    (fun i => (h1.2.2.2.2.2.2.2.2.2.2.2.2.2 i).2.1) (x2, s2) e2
  rcases e3 : denomPowMemFn (mkBranchScalarInput D εIdx, s2) with ⟨x3, s3⟩
  have h3 := step3_agrees_eq D εIdx hz₂ hK he0_le h2.2.1 hMlen (by rw [h2.2.2.1, h1.2.2.1]; exact hCap)
    (x3, s3) e3
  have hres_eq : res = (x3, s3) := by
    change denomPowMemFn (pairLoopFn (anchorAndColFn (mkBranchScalarInput D εIdx, st))) = (x3, s3)
    have hx1 : x1 = mkBranchScalarInput D εIdx := h1.1
    have hx2 : x2 = mkBranchScalarInput D εIdx := h2.1
    rw [e1, hx1, e2, hx2, e3]
  exact branchPrep_chain_combine (x1, s1) (x2, s2) (x3, s3) res hres_eq h1 h2 h3

private lemma branchPrepMachine_spec_of_eq (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    (hK_pos : 0 < (mkBranchScalarInput D εIdx).K_deg)
    (he0_le : (mkBranchScalarInput D εIdx).e₀ ≤
      seriesMemLen ((mkBranchScalarInput D εIdx).s - 1) ((mkBranchScalarInput D εIdx).K_deg + 1)
        (3 ^ ((mkBranchScalarInput D εIdx).s - 1)))
    (hv0 : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem)
      ((mkBranchScalarInput D εIdx).K_deg + 1)
      (seriesMemLen ((mkBranchScalarInput D εIdx).s - 1) ((mkBranchScalarInput D εIdx).K_deg + 1) 0)
      (branchWorkSlots (mkBranchScalarInput D εIdx).s * ((mkBranchScalarInput D εIdx).K_deg + 1))
      (mkBranchWorkInit (mkBranchScalarInput D εIdx)))
    (hcap0 : branchWorkSlots (mkBranchScalarInput D εIdx).s * ((mkBranchScalarInput D εIdx).K_deg + 1) ≤
      ctrlMemCap (mkBranchWorkInit (mkBranchScalarInput D εIdx)).1)
    (stF : MemState)
    (hstF : (branchPrepStageFn (mkBranchScalarInput D εIdx, mkBranchWorkInit (mkBranchScalarInput D εIdx))).2 = stF) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let K := b.K_deg
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let P := T.path ε
    let hs := T.seed ε
    let M := P.main hs
    let pb := ECSolve.Expand.pathBases P hs (fun i : Fin 0 => i.elim0)
    let S_tr := seriesRev (truncSeries K M.t) (PowerSeries.coeff 1 M.t)⁻¹
    let n := ECIdentity.Rate.bits D.val.val.q
    let D₀ := ExplicitDenom.denomCommon (familyRingData T) T.o (List.finRange b.s)
      (BranchPrepPT.sphereNz (bigChartInput D) (aComp n) (dComp n) (gComp n) (BComp n) (YComp n))
    ValidMemState ctx (K + 1) (seriesMemLen (b.s - 1) (K + 1) 0) (branchWorkSlots b.s * (K + 1)) stF ∧
    memSeriesTrunc ctx K bwTS stF.2.2 = truncSeries K M.t ∧
    memSeriesTrunc ctx K bwWeight stF.2.2 = truncSeries K (Project.weight T.y₀ T.Y ε) ∧
    memSeriesTrunc ctx K bwD0Pow stF.2.2 = truncSeries K ((D₀.2 ε) ^ b.e₀) ∧
    memSeriesTrunc ctx K bwRevG stF.2.2 = seriesComp (truncSeries K pb.g.val) S_tr ∧
    memSeriesTrunc ctx K bwRevLam stF.2.2 = seriesComp (truncSeries K pb.lam.val) S_tr ∧
    memSeriesTrunc ctx K bwSt stF.2.2 = S_tr ∧
    memSeriesTrunc ctx K bwGamma stF.2.2 = truncSeries K M.γ.val ∧
    memSeriesTrunc ctx K bwRHom stF.2.2 =
      truncSeries K (PowerSeries.C (nodalX (T.z T.o)) - M.γ.val ^ 2 * M.home) ∧
    memSeriesTrunc ctx K bwPa stF.2.2 = truncSeries K P.a ∧
    memSeriesTrunc ctx K bwPr stF.2.2 = truncSeries K P.r ∧
    memSeriesTrunc ctx K bwPs stF.2.2 = truncSeries K P.s ∧
    (∀ i : Fin b.s,
      memSeriesTrunc ctx K (bwU i.val) stF.2.2 = truncSeries K (pb.U i).val ∧
      memSeriesTrunc ctx K (bwUInv b.s i.val) stF.2.2 = truncSeries K (pb.U i)⁻¹.val ∧
      memSeriesTrunc ctx K (bwRevU b.s i.val) stF.2.2 = seriesComp (truncSeries K (pb.U i).val) S_tr ∧
      memSeriesTrunc ctx K (bwRevAx b.s i.val) stF.2.2 = seriesComp (truncSeries K (pb.x i).val) S_tr) ∧
    (∀ i j : Fin b.s,
      memSeriesTrunc ctx K (bwRevAy b.s i.val j.val) stF.2.2 =
        seriesComp (truncSeries K (pb.y i j).val) S_tr) := by
  subst hstF
  have hA := branchPrepOnMem_agrees D εIdx hz₂ hK_pos he0_le hv0 le_rfl hcap0
  exact ⟨hA.2.1, hA.2.2.2⟩

/-- **Master Stage A Specification (`branchPrepMachine_spec`)**:
Single universal `StackVM.Machine` `branchPrepMachine` transforming `io ((encode b).bits ++ s) u`
into `smallMemStore b (branchPrepMemFn b) s u` with polynomial time, linear space, and exact
algebraic agreement of ALL `11 + 4 * s + s * s` slots of `mem_work`. -/
theorem branchPrepMachine_spec :
    ∃ C k : ℕ,
      (∀ (b : BranchScalarInput) (Wx : ℕ) (s u : Word),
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
        SpaceRuns branchPrepMachine
          (io ((encode b).bits ++ s) u)
          (smallMemStore b (branchPrepMemFn b) s u)
          (C * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen_work + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
            (D_unit ctx Mlen_den + Wx + 2) ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen_den + memWidthBound ctx Mlen_work +
            s.length + u.length +
            C * (N_den * L * D_ring ctx ^ k + (D_unit ctx Mlen_den + Wx + 2) ^ k))) ∧
      (∀ (D : BigInput) (εIdx : ℕ)
         {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0),
        let b := mkBranchScalarInput D εIdx
        let ctx : RingCtx := (b.p, b.fRem)
        let K := b.K_deg
        let T := bigSphereFamily D hz₂
        let ε := decodeEpsFn b.s εIdx
        let P := T.path ε
        let hs := T.seed ε
        let M := P.main hs
        let pb := ECSolve.Expand.pathBases P hs (fun i : Fin 0 => i.elim0)
        let S_tr := seriesRev (truncSeries K M.t) (PowerSeries.coeff 1 M.t)⁻¹
        let n := ECIdentity.Rate.bits D.val.val.q
        let D₀ := ExplicitDenom.denomCommon (familyRingData T) T.o (List.finRange b.s)
          (BranchPrepPT.sphereNz (bigChartInput D) (aComp n) (dComp n) (gComp n) (BComp n) (YComp n))
        let stF := branchPrepMemFn b
        ValidMemState ctx (K + 1) (seriesMemLen (b.s - 1) (K + 1) 0) (branchWorkSlots b.s * (K + 1)) stF ∧
        memSeriesTrunc ctx K bwTS stF.2.2 = truncSeries K M.t ∧
        memSeriesTrunc ctx K bwWeight stF.2.2 = truncSeries K (Project.weight T.y₀ T.Y ε) ∧
        memSeriesTrunc ctx K bwD0Pow stF.2.2 = truncSeries K ((D₀.2 ε) ^ b.e₀) ∧
        memSeriesTrunc ctx K bwRevG stF.2.2 = seriesComp (truncSeries K pb.g.val) S_tr ∧
        memSeriesTrunc ctx K bwRevLam stF.2.2 = seriesComp (truncSeries K pb.lam.val) S_tr ∧
        memSeriesTrunc ctx K bwSt stF.2.2 = S_tr ∧
        memSeriesTrunc ctx K bwGamma stF.2.2 = truncSeries K M.γ.val ∧
        memSeriesTrunc ctx K bwRHom stF.2.2 =
          truncSeries K (PowerSeries.C (nodalX (T.z T.o)) - M.γ.val ^ 2 * M.home) ∧
        memSeriesTrunc ctx K bwPa stF.2.2 = truncSeries K P.a ∧
        memSeriesTrunc ctx K bwPr stF.2.2 = truncSeries K P.r ∧
        memSeriesTrunc ctx K bwPs stF.2.2 = truncSeries K P.s ∧
        (∀ i : Fin b.s,
          memSeriesTrunc ctx K (bwU i.val) stF.2.2 = truncSeries K (pb.U i).val ∧
          memSeriesTrunc ctx K (bwUInv b.s i.val) stF.2.2 = truncSeries K (pb.U i)⁻¹.val ∧
          memSeriesTrunc ctx K (bwRevU b.s i.val) stF.2.2 = seriesComp (truncSeries K (pb.U i).val) S_tr ∧
          memSeriesTrunc ctx K (bwRevAx b.s i.val) stF.2.2 = seriesComp (truncSeries K (pb.x i).val) S_tr) ∧
        (∀ i j : Fin b.s,
          memSeriesTrunc ctx K (bwRevAy b.s i.val j.val) stF.2.2 =
            seriesComp (truncSeries K (pb.y i j).val) S_tr)) := by
  obtain ⟨C, k, hRun⟩ := Classical.choose_spec branchPrepMachine_spaceRuns
  refine ⟨C, k, hRun, fun D εIdx z₂ hz₂ => ?_⟩
  intro b ctx K T ε P hs M pb S_tr n D₀ stF
  set m := b.s - 1
  obtain ⟨hctx, _, _, hs_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    mkBranchScalarInput_valid D εIdx
  have hK_pos : 0 < K := by
    change 0 < outerKDeg (ECIdentity.Rate.bits D.val.val.q)
    unfold outerKDeg; exact lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
  have he0_le_K : b.e₀ ≤ K := by
    change outerE0 (ECIdentity.Rate.bits D.val.val.q) ≤ outerKDeg (ECIdentity.Rate.bits D.val.val.q)
    unfold outerKDeg
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (le_max_right _ _)
  have he0_le : b.e₀ ≤ seriesMemLen m (K + 1) (3 ^ m) := by
    have h1 : 1 ≤ seriesNumSlots m (3 ^ m) := by unfold seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis; omega
    have h2 : K + 1 ≤ seriesNumSlots m (3 ^ m) * (K + 1) := Nat.le_mul_of_pos_left _ h1
    unfold seriesMemLen seriesNzBase; omega
  have hL_le_Bw : K + 1 ≤ seriesMemLen m (K + 1) 0 := by
    have h1 : 1 ≤ seriesNumSlots m 0 := by unfold seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis; omega
    have h2 : K + 1 ≤ seriesNumSlots m 0 * (K + 1) := Nat.le_mul_of_pos_left _ h1
    unfold seriesMemLen seriesNzBase; omega
  have hm_le_Bw : m ≤ seriesMemLen m (K + 1) 0 := by
    have h1 : m ≤ seriesNumSlots m 0 := by unfold seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis; omega
    have h2 : seriesNumSlots m 0 ≤ seriesNumSlots m 0 * (K + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    unfold seriesMemLen seriesNzBase; omega
  have hv0 : ValidMemState ctx (K + 1) (seriesMemLen m (K + 1) 0) (branchWorkSlots b.s * (K + 1)) (mkBranchWorkInit b) :=
    validMemState_mkInit hctx hL_le_Bw hm_le_Bw (Nat.zero_le _) le_rfl
  have hcap0 : branchWorkSlots b.s * (K + 1) ≤ ctrlMemCap (mkBranchWorkInit b).1 := by
    have h1 := branchWorkSlots_le_seriesNumSlots b.s hs_pos
    have h2 : branchWorkSlots b.s * (K + 1) ≤ seriesNumSlots m 0 * (K + 1) := Nat.mul_le_mul_right _ h1
    unfold ctrlMemCap mkBranchWorkInit seriesMemLen seriesNzBase
    simp only [mkInitCtrl, getIReg, List.getD_cons_zero, List.getD_cons_succ, mul_zero, zero_mul, add_zero]
    exact h2
  exact branchPrepMachine_spec_of_eq D εIdx hz₂ hK_pos he0_le hv0 hcap0 stF rfl

end BranchPrepSpec

end Sqrt12.OuterBranchVM

#print axioms Sqrt12.OuterBranchVM.branchPrepOnMem_agrees
#print axioms Sqrt12.OuterBranchVM.branchPrepMachine_spec
