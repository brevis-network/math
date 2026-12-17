import Sqrt12.OuterBranchVM2
import Sqrt12.OuterNodeBuildPT
import Sqrt12.InnerMachine
import Sqrt12.TwoZoneDSL
import Mathlib.Tactic

/-!
# Outer Query Helpers: `TwoZoneProg` Loops, Inner Mask-Loop, & Finalization (`OuterQueryHelpers`)

Provides the self-contained building blocks used by `OuterQueryVM.lean`:
1. **`TwoZoneProg` Control Combinators (`branchPairTZ`, `ctrlWhileTZ`)**:
   Guarded branch and bounded while-loop over `TwoZoneProg inner` with explicit `Runs` bounds.
2. **Inner Mask-Loop (`maskLoopProg`, `maskLoopProg_spec`)**:
   Iterates `mask = 0 .. 2 ^ gd.σCodes.length - 1`, filters by `tauMaskValidCodes gd.σCodes mask`,
   builds `NodeInput` via `OuterNodeBuildPT.P_buildNodeInput`, calls `TwoZoneDSL.callInnerTree InnerMachine.innerMachine`,
   and accumulates `nodeTargetRem` mod `(p ^ (e_w + 1), fRem)`.
   Matches `∑ τ ∈ gd.toSpec.validTaus, evalElem fLift (nodeTargetRem (buildNodeInput ... τ))`
   identically via `OuterGroupPT.sum_validTaus_eq_mask`.
3. **Branch Finalization (`finalizeBranchFn`, `finalizeBranch_spaceRuns`, `finalizeBranch_agrees`)**:
   Given `recSum` in column `0` of `rs` and `mem_work` holding `bwTS`, `bwD0Pow`, `bwWeight`,
   computes `seriesComp recSum t_S * D0_pow_ε * w_ε` and adds it into `totalJet` in column `1` of `rs`.
4. **Evaluation at `1` & Nonzero Test (`evalAtOneNeZeroFn`, `evalAtOneNeZero_spaceRuns`, `evalAtOneNeZero_agrees`)**:
   Evaluates `totalJet` at `1` via `hornerEvalFn` and tests whether any coordinate is nonzero,
   matching `evalAtOne (evalColSeries fLift (p, fRem) 1 K rs) ≠ 0` identically.
-/

namespace Sqrt12.OuterQueryHelpers

open Finset BigOperators Polynomial PowerSeries
open ECSolve ECSolve.Primary ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open ECIdentity ECIdentity.Rate ECIdentity.Sector
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.SeriesOps
open Sqrt12.PadicLift Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.GroupLayout Sqrt12.NodeInputBridge
open Sqrt12.OuterParams Sqrt12.OuterGroupPT Sqrt12.OuterNodeBuildPT Sqrt12.InnerMachine
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM Sqrt12.DenomMemoVM Sqrt12.OuterVMKit Sqrt12.OuterBranchVM1 Sqrt12.OuterBranchVM2

/-! ## Section 1: `TwoZoneProg` Control Combinators -/

section TwoZoneControl

variable {inner : StackVM.Machine}

private lemma encode_true_bits : (encode true).bits = [true, true, false, false] := rfl
private lemma encode_false_bits : (encode false).bits = [false, false] := rfl

private def pop2M : StackVM.Machine := popMain.seq popMain
private def pop4M : StackVM.Machine := pop2M.seq pop2M
private def pop2R : TwoZoneProg inner := TwoZoneProg.liftR pop2M
private def pop4R : TwoZoneProg inner := TwoZoneProg.liftR pop4M

private theorem pop2M_space (b₁ b₂ : Bool) (w u : Word) :
    SpaceRuns pop2M (io (b₁ :: b₂ :: w) u) (io w u) 2 (max (w.length + 2) u.length) := by
  have h1 := popMain_space b₁ (b₂ :: w) u
  have h2 := popMain_space b₂ w u
  refine (seq_space h1 h2).mono le_rfl ?_
  simp only [width_io_two, List.length_cons]
  omega

private theorem pop4M_space (b₁ b₂ b₃ b₄ : Bool) (w u : Word) :
    SpaceRuns pop4M (io (b₁ :: b₂ :: b₃ :: b₄ :: w) u) (io w u) 4 (max (w.length + 4) u.length) := by
  have h1 := pop2M_space b₁ b₂ (b₃ :: b₄ :: w) u
  have h2 := pop2M_space b₃ b₄ w u
  refine (seq_space h1 h2).mono le_rfl ?_
  simp only [List.length_cons]
  omega

/-- Guarded conditional on `TwoZoneProg`: `prepM` transforms `x` into `Tree.pair (encode b) y`;
runs `pT` on `y` if `b = true`, else `pF` on `y`. -/
def branchPairTZ (prepM : StackVM.Machine) (pT pF : TwoZoneProg inner) : TwoZoneProg inner :=
  (TwoZoneProg.liftR (prepM.seq unpairTag)).seq
    (TwoZoneProg.branchOn (fun vR _ => vR.main.1 == some true) (pop4R.seq pT) (pop2R.seq pF))

theorem branchPairTZ_true_runs {prepM : StackVM.Machine} {pT pF : TwoZoneProg inner}
    {x y : Tree} {s u : Word} {r' l' : Store}
    {T_prep W_prep S_T L₀ S₀ G_T N_T : ℕ}
    (hprep : SpaceRuns prepM (io (x.bits ++ s) u)
      (io ((Tree.pair (encode true) y).bits ++ s) u) T_prep W_prep)
    (hT : pT.Runs S_T L₀ S₀ (io (y.bits ++ s) u) (io [] []) r' l' G_T N_T) :
    (branchPairTZ prepM pT pF).Runs (max W_prep S_T + 4) L₀ S₀
      (io (x.bits ++ s) u) (io [] []) r' l' (T_prep + G_T + 6) N_T := by
  have hwend := spaceRuns_width_end hprep
  have hu : SpaceRuns unpairTag
      (io ((Tree.pair (encode true) y).bits ++ s) u)
      (io ((encode true).bits ++ (y.bits ++ s)) u) 1 W_prep := by
    refine (unpairTag_space (encode true) y s u).mono le_rfl ?_
    simp only [width_io_two, List.length_append, Tree.bits_length, Tree.width] at hwend ⊢
    omega
  have hprepU : (TwoZoneProg.liftR (inner := inner) (prepM.seq unpairTag)).Runs
      (max W_prep S_T + 4) L₀ S₀
      (io (x.bits ++ s) u) (io [] [])
      (io ((encode true).bits ++ (y.bits ++ s)) u) (io [] []) (T_prep + 1) 0 := by
    have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
      (seq_space hprep hu)
    refine h1.mono (by omega) le_rfl (by simp [width_io_two]) le_rfl le_rfl
  obtain ⟨hry, _⟩ := hT.width_start
  have hp4 : (pop4R (inner := inner)).Runs (max W_prep S_T + 4) L₀ S₀
      (io ((encode true).bits ++ (y.bits ++ s)) u) (io [] [])
      (io (y.bits ++ s) u) (io [] []) 4 0 := by
    rw [encode_true_bits]
    have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
      (pop4M_space true true false false (y.bits ++ s) u)
    refine h1.mono ?_ le_rfl (by simp [width_io_two]) le_rfl le_rfl
    simp only [width_io_two] at hry
    omega
  have hbranch := TwoZoneProg.branchOn_true_runs
    (g := fun vR _ => vR.main.1 == some true)
    (P₁ := pop4R.seq pT) (P₂ := pop2R.seq pF)
    (by rw [encode_true_bits]; simp [observe, io, peek])
    (TwoZoneProg.seq_runs hp4 (hT.mono (by omega : S_T ≤ max W_prep S_T + 4) le_rfl le_rfl le_rfl le_rfl))
  exact (TwoZoneProg.seq_runs hprepU hbranch).mono
    (by simp) (by simp) (by simp) (by omega) (by omega)

theorem branchPairTZ_false_runs {prepM : StackVM.Machine} {pT pF : TwoZoneProg inner}
    {x y : Tree} {s u : Word} {r' l' : Store}
    {T_prep W_prep S_F L₀ S₀ G_F N_F : ℕ}
    (hprep : SpaceRuns prepM (io (x.bits ++ s) u)
      (io ((Tree.pair (encode false) y).bits ++ s) u) T_prep W_prep)
    (hF : pF.Runs S_F L₀ S₀ (io (y.bits ++ s) u) (io [] []) r' l' G_F N_F) :
    (branchPairTZ prepM pT pF).Runs (max W_prep S_F + 4) L₀ S₀
      (io (x.bits ++ s) u) (io [] []) r' l' (T_prep + G_F + 4) N_F := by
  have hwend := spaceRuns_width_end hprep
  have hu : SpaceRuns unpairTag
      (io ((Tree.pair (encode false) y).bits ++ s) u)
      (io ((encode false).bits ++ (y.bits ++ s)) u) 1 W_prep := by
    refine (unpairTag_space (encode false) y s u).mono le_rfl ?_
    simp only [width_io_two, List.length_append, Tree.bits_length, Tree.width] at hwend ⊢
    omega
  have hprepU : (TwoZoneProg.liftR (inner := inner) (prepM.seq unpairTag)).Runs
      (max W_prep S_F + 4) L₀ S₀
      (io (x.bits ++ s) u) (io [] [])
      (io ((encode false).bits ++ (y.bits ++ s)) u) (io [] []) (T_prep + 1) 0 := by
    have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
      (seq_space hprep hu)
    refine h1.mono (by omega) le_rfl (by simp [width_io_two]) le_rfl le_rfl
  obtain ⟨hry, _⟩ := hF.width_start
  have hp2 : (pop2R (inner := inner)).Runs (max W_prep S_F + 4) L₀ S₀
      (io ((encode false).bits ++ (y.bits ++ s)) u) (io [] [])
      (io (y.bits ++ s) u) (io [] []) 2 0 := by
    rw [encode_false_bits]
    have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
      (pop2M_space false false (y.bits ++ s) u)
    refine h1.mono ?_ le_rfl (by simp [width_io_two]) le_rfl le_rfl
    simp only [width_io_two] at hry
    omega
  have hbranch := TwoZoneProg.branchOn_false_runs
    (g := fun vR _ => vR.main.1 == some true)
    (P₁ := pop4R.seq pT) (P₂ := pop2R.seq pF)
    (by rw [encode_false_bits]; simp [observe, io, peek])
    (TwoZoneProg.seq_runs hp2 (hF.mono (by omega : S_F ≤ max W_prep S_F + 4) le_rfl le_rfl le_rfl le_rfl))
  exact (TwoZoneProg.seq_runs hprepU hbranch).mono
    (by simp) (by simp) (by simp) (by omega) (by omega)

/-- Control-guarded while-loop on `TwoZoneProg`: `condOp` maps `x ↦ Tree.pair (encode b) x`. -/
def ctrlWhileTZ (condOp : StackVM.Machine) (body : TwoZoneProg inner) : TwoZoneProg inner :=
  (TwoZoneProg.liftR (condOp.seq unpairTag)).seq
    ((TwoZoneProg.loop (fun vR _ => vR.main.1 == some true)
      (pop4R.seq (body.seq (TwoZoneProg.liftR (condOp.seq unpairTag))))).seq pop2R)

theorem ctrlWhileTZ_runs (condOp : StackVM.Machine) (body : TwoZoneProg inner)
    (xs : ℕ → Tree) (bs : ℕ → Bool) (s u : Word)
    (N T_cond W_cond G_body N_body S_body L₀ S₀ : ℕ)
    (hgo : ∀ j < N, bs j = true)
    (hend : bs N = false)
    (hcond : ∀ j ≤ N,
      SpaceRuns condOp (io ((xs j).bits ++ s) u)
        (io ((Tree.pair (encode (bs j)) (xs j)).bits ++ s) u) T_cond W_cond)
    (hbody : ∀ j < N,
      body.Runs S_body L₀ S₀
        (io ((xs j).bits ++ s) u) (io [] [])
        (io ((xs (j + 1)).bits ++ s) u) (io [] []) G_body N_body) :
    (ctrlWhileTZ condOp body).Runs (max W_cond S_body + 4) L₀ S₀
      (io ((xs 0).bits ++ s) u) (io [] [])
      (io ((xs N).bits ++ s) u) (io [] [])
      (N * (G_body + T_cond + 6) + T_cond + 4) (N * N_body) := by
  let S_tot := max W_cond S_body + 4
  have hcondU : ∀ j ≤ N,
      (TwoZoneProg.liftR (inner := inner) (condOp.seq unpairTag)).Runs S_tot L₀ S₀
        (io ((xs j).bits ++ s) u) (io [] [])
        (io ((encode (bs j)).bits ++ ((xs j).bits ++ s)) u) (io [] []) (T_cond + 1) 0 := by
    intro j hj
    have hc := hcond j hj
    have hwend := spaceRuns_width_end hc
    have hu : SpaceRuns unpairTag
        (io ((Tree.pair (encode (bs j)) (xs j)).bits ++ s) u)
        (io ((encode (bs j)).bits ++ ((xs j).bits ++ s)) u) 1 W_cond := by
      refine (unpairTag_space (encode (bs j)) (xs j) s u).mono le_rfl ?_
      simp only [width_io_two, List.length_append, Tree.bits_length, Tree.width] at hwend ⊢
      omega
    have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
      (seq_space hc hu)
    refine h1.mono (by dsimp only [S_tot]; omega) le_rfl (by simp [width_io_two]) le_rfl le_rfl
  let rs : ℕ → Store := fun j => io ((encode (bs j)).bits ++ ((xs j).bits ++ s)) u
  let ls : ℕ → Store := fun _ => io [] []
  have hloop : (TwoZoneProg.loop (fun vR _ => vR.main.1 == some true)
      (pop4R.seq (body.seq (TwoZoneProg.liftR (condOp.seq unpairTag))))).Runs
      S_tot L₀ S₀ (rs 0) (ls 0) (rs N) (ls N)
      (N * ((4 + (G_body + (T_cond + 1))) + 1) + 1) (N * N_body) := by
    refine TwoZoneProg.loop_series _ rs ls N (4 + (G_body + (T_cond + 1))) N_body S_tot L₀ S₀
      ?_ ?_ ?_ ?_ (by simp [ls, width_io_two])
    · intro j hj
      dsimp only [rs]
      rw [hgo j hj, encode_true_bits]
      simp [observe, io, peek]
    · intro j hj
      have hbj := hbody j hj
      obtain ⟨hrj, _⟩ := hbj.width_start
      have hp4 : (pop4R (inner := inner)).Runs S_tot L₀ S₀
          (rs j) (ls j) (io ((xs j).bits ++ s) u) (io [] []) 4 0 := by
        dsimp only [rs, ls]
        rw [hgo j hj, encode_true_bits]
        have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
          (pop4M_space true true false false ((xs j).bits ++ s) u)
        refine h1.mono ?_ le_rfl (by simp [width_io_two]) le_rfl le_rfl
        simp only [width_io_two] at hrj
        dsimp only [S_tot]
        omega
      have hstep := TwoZoneProg.seq_runs hp4
        (TwoZoneProg.seq_runs (hbj.mono (show S_body ≤ S_tot by dsimp only [S_tot]; omega) le_rfl le_rfl le_rfl le_rfl)
          (hcondU (j + 1) hj))
      exact hstep.mono (by simp) (by simp) (by simp) le_rfl (by omega)
    · dsimp only [rs]
      rw [hend, encode_false_bits]
      simp [observe, io, peek]
    · have hcN := hcond N le_rfl
      have hwend := spaceRuns_width_end hcN
      simp only [rs, width_io_two, List.length_append, Tree.bits_length, Tree.width] at hwend ⊢
      dsimp only [S_tot]
      omega
  have hpop2 : (pop2R (inner := inner)).Runs S_tot L₀ S₀
      (rs N) (ls N) (io ((xs N).bits ++ s) u) (io [] []) 2 0 := by
    dsimp only [rs, ls]
    rw [hend, encode_false_bits]
    have hcN := hcond N le_rfl
    have hws := spaceRuns_width_start hcN
    have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
      (pop2M_space false false ((xs N).bits ++ s) u)
    refine h1.mono ?_ le_rfl (by simp [width_io_two]) le_rfl le_rfl
    simp only [width_io_two, List.length_append, Tree.bits_length] at hws ⊢
    dsimp only [S_tot]
    omega
  have hGeq : T_cond + 1 + (N * (4 + (G_body + (T_cond + 1)) + 1) + 1 + 2) =
      N * (G_body + T_cond + 6) + T_cond + 4 := by ring
  exact (TwoZoneProg.seq_runs (hcondU 0 (Nat.zero_le _)) (TwoZoneProg.seq_runs hloop hpop2)).mono
    (by simp [S_tot]) (by simp) (by simp) (by omega) (by omega)

/-- Same as `ctrlWhileTZ_runs`, but allowing a per-iteration `rest : ℕ → Word` (e.g. changing
`rs`/`mem` tail on the main stack while the control header stays a `Tree`). -/
theorem ctrlWhileTZ_runs_rest (condOp : StackVM.Machine) (body : TwoZoneProg inner)
    (xs : ℕ → Tree) (rests : ℕ → Word) (bs : ℕ → Bool) (u : Word)
    (N T_cond W_cond G_body N_body S_body L₀ S₀ : ℕ)
    (hgo : ∀ j < N, bs j = true)
    (hend : bs N = false)
    (hcond : ∀ j ≤ N,
      SpaceRuns condOp (io ((xs j).bits ++ rests j) u)
        (io ((Tree.pair (encode (bs j)) (xs j)).bits ++ rests j) u) T_cond W_cond)
    (hbody : ∀ j < N,
      body.Runs S_body L₀ S₀
        (io ((xs j).bits ++ rests j) u) (io [] [])
        (io ((xs (j + 1)).bits ++ rests (j + 1)) u) (io [] []) G_body N_body) :
    (ctrlWhileTZ condOp body).Runs (max W_cond S_body + 4) L₀ S₀
      (io ((xs 0).bits ++ rests 0) u) (io [] [])
      (io ((xs N).bits ++ rests N) u) (io [] [])
      (N * (G_body + T_cond + 6) + T_cond + 4) (N * N_body) := by
  let S_tot := max W_cond S_body + 4
  have hcondU : ∀ j ≤ N,
      (TwoZoneProg.liftR (inner := inner) (condOp.seq unpairTag)).Runs S_tot L₀ S₀
        (io ((xs j).bits ++ rests j) u) (io [] [])
        (io ((encode (bs j)).bits ++ ((xs j).bits ++ rests j)) u) (io [] []) (T_cond + 1) 0 := by
    intro j hj
    have hc := hcond j hj
    have hwend := spaceRuns_width_end hc
    have hu : SpaceRuns unpairTag
        (io ((Tree.pair (encode (bs j)) (xs j)).bits ++ rests j) u)
        (io ((encode (bs j)).bits ++ ((xs j).bits ++ rests j)) u) 1 W_cond := by
      refine (unpairTag_space (encode (bs j)) (xs j) (rests j) u).mono le_rfl ?_
      simp only [width_io_two, List.length_append, Tree.bits_length, Tree.width] at hwend ⊢
      omega
    have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
      (seq_space hc hu)
    refine h1.mono (by dsimp only [S_tot]; omega) le_rfl (by simp [width_io_two]) le_rfl le_rfl
  let rs : ℕ → Store := fun j => io ((encode (bs j)).bits ++ ((xs j).bits ++ rests j)) u
  let ls : ℕ → Store := fun _ => io [] []
  have hloop : (TwoZoneProg.loop (fun vR _ => vR.main.1 == some true)
      (pop4R.seq (body.seq (TwoZoneProg.liftR (condOp.seq unpairTag))))).Runs
      S_tot L₀ S₀ (rs 0) (ls 0) (rs N) (ls N)
      (N * ((4 + (G_body + (T_cond + 1))) + 1) + 1) (N * N_body) := by
    refine TwoZoneProg.loop_series _ rs ls N (4 + (G_body + (T_cond + 1))) N_body S_tot L₀ S₀
      ?_ ?_ ?_ ?_ (by simp [ls, width_io_two])
    · intro j hj
      dsimp only [rs]
      rw [hgo j hj, encode_true_bits]
      simp [observe, io, peek]
    · intro j hj
      have hbj := hbody j hj
      obtain ⟨hrj, _⟩ := hbj.width_start
      have hp4 : (pop4R (inner := inner)).Runs S_tot L₀ S₀
          (rs j) (ls j) (io ((xs j).bits ++ rests j) u) (io [] []) 4 0 := by
        dsimp only [rs, ls]
        rw [hgo j hj, encode_true_bits]
        have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
          (pop4M_space true true false false ((xs j).bits ++ rests j) u)
        refine h1.mono ?_ le_rfl (by simp [width_io_two]) le_rfl le_rfl
        simp only [width_io_two] at hrj
        dsimp only [S_tot]
        omega
      have hstep := TwoZoneProg.seq_runs hp4
        (TwoZoneProg.seq_runs (hbj.mono (show S_body ≤ S_tot by dsimp only [S_tot]; omega) le_rfl le_rfl le_rfl le_rfl)
          (hcondU (j + 1) hj))
      exact hstep.mono (by simp) (by simp) (by simp) le_rfl (by omega)
    · dsimp only [rs]
      rw [hend, encode_false_bits]
      simp [observe, io, peek]
    · have hcN := hcond N le_rfl
      have hwend := spaceRuns_width_end hcN
      simp only [rs, width_io_two, List.length_append, Tree.bits_length, Tree.width] at hwend ⊢
      dsimp only [S_tot]
      omega
  have hpop2 : (pop2R (inner := inner)).Runs S_tot L₀ S₀
      (rs N) (ls N) (io ((xs N).bits ++ rests N) u) (io [] []) 2 0 := by
    dsimp only [rs, ls]
    rw [hend, encode_false_bits]
    have hcN := hcond N le_rfl
    have hws := spaceRuns_width_start hcN
    have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
      (pop2M_space false false ((xs N).bits ++ rests N) u)
    refine h1.mono ?_ le_rfl (by simp [width_io_two]) le_rfl le_rfl
    simp only [width_io_two, List.length_append, Tree.bits_length] at hws ⊢
    dsimp only [S_tot]
    omega
  have hGeq : T_cond + 1 + (N * (4 + (G_body + (T_cond + 1)) + 1) + 1 + 2) =
      N * (G_body + T_cond + 6) + T_cond + 4 := by ring
  exact (TwoZoneProg.seq_runs (hcondU 0 (Nat.zero_le _)) (TwoZoneProg.seq_runs hloop hpop2)).mono
    (by simp [S_tot]) (by simp) (by simp) (by omega) (by omega)

end TwoZoneControl

/-! ## Section 2: Inner `mask < 2 ^ gd.σCodes.length` Loop (`maskLoopProg`) -/

section MaskLoop

/-- Packed context for summing `nodeTargetRem (buildNodeInput ... τ)` over `τ ∈ G.validTaus`.
Carries `pad : List Bool` so all size parameters (`e_w, k₀, h₀, dim, g, A, J_sh, V_top, requiredPadLen`)
are uniformly `Small` on `ValidMaskCtx`. -/
structure MaskCtx where
  gd : GroupData
  p : ℕ
  e_w : ℕ
  m : ℕ
  fRem : List ℕ
  constPoly : List ℕ
  basePairs : List (List ℕ × List ℕ × QuadFormData)
  pad : List Bool

instance : Pack MaskCtx where
  encode c := encode ((c.gd, (c.p, (c.e_w, c.m))), (c.fRem, (c.constPoly, (c.basePairs, c.pad))))

/-- Validity predicate guaranteeing `Small` bounds for `OuterNodeBuildPT.P_buildNodeInput` and
valid `InnerMachine` execution on every `mask < 2 ^ gd.σCodes.length`. -/
def MaskCtx.Ok (c : MaskCtx) : Prop :=
  0 < c.p ∧
  c.fRem.length = c.m ∧
  c.e_w ≤ c.pad.length ∧
  c.gd.k₀ ≤ c.pad.length ∧
  c.gd.h₀ ≤ c.pad.length ∧
  c.gd.toSpec.dim ≤ c.pad.length ∧
  c.gd.g ≤ c.pad.length ∧
  c.gd.A ≤ c.pad.length ∧
  c.gd.J_sh ≤ c.pad.length ∧
  c.gd.V_top ≤ c.pad.length ∧
  2 ^ c.gd.σCodes.length ≤ c.pad.length ∧
  (∀ mask < 2 ^ c.gd.σCodes.length,
    requiredPadLen (buildNodeInputRaw c.gd.toSpec c.p c.e_w c.m c.fRem c.constPoly c.basePairs
      (decodeTauMask c.gd.toSpec.σ.length mask)) ≤ c.pad.length) ∧
  (∀ mask < 2 ^ c.gd.σCodes.length,
    tauMaskValidCodes c.gd.σCodes mask = true →
      (buildNodeInput c.gd.toSpec c.p c.e_w c.m c.fRem c.constPoly c.basePairs
        (decodeTauMask c.gd.toSpec.σ.length mask)).Valid)

/-- State of the mask loop: `(ctx, (mask, acc))`. -/
abbrev MaskState := MaskCtx × (ℕ × RingElem)

/-- Valid loop state during `mask ≤ 2 ^ c.gd.σCodes.length`. -/
def MaskState.Ok (st : MaskState) : Prop :=
  st.1.Ok ∧
  st.2.1 ≤ 2 ^ st.1.gd.σCodes.length ∧
  ValidElem (st.1.p ^ (st.1.e_w + 1), st.1.fRem) st.2.2

private lemma P_mc_proj {I : Type} {X : I → Tree} {c : I → MaskCtx} (hc : P X c) :
    P X (fun i => (c i).gd) ∧ P X (fun i => (c i).p) ∧ P X (fun i => (c i).e_w) ∧
    P X (fun i => (c i).m) ∧ P X (fun i => (c i).fRem) ∧ P X (fun i => (c i).constPoly) ∧
    P X (fun i => (c i).basePairs) ∧ P X (fun i => (c i).pad) := by
  have h1 : P X (fun i => ((c i).gd, ((c i).p, ((c i).e_w, (c i).m)))) := P.of_raw hc.raw.left
  have h2 : P X (fun i => ((c i).fRem, ((c i).constPoly, ((c i).basePairs, (c i).pad)))) := P.of_raw hc.raw.right
  exact ⟨h1.fst, h1.snd.fst, h1.snd.snd.fst, h1.snd.snd.snd, h2.fst, h2.snd.fst, h2.snd.snd.fst, h2.snd.snd.snd⟩

/-- One step of the pure mask-loop accumulation function (for `mask < 2 ^ σ.length`). -/
noncomputable def maskStepFn (st : MaskState) : MaskState :=
  let c := st.1
  let mask := st.2.1
  let acc := st.2.2
  let M₀ := c.p ^ (c.e_w + 1)
  let acc' :=
    if tauMaskValidCodes c.gd.σCodes mask then
      rAdd M₀ acc (nodeTargetRem (buildNodeInput c.gd.toSpec c.p c.e_w c.m c.fRem c.constPoly c.basePairs
        (decodeTauMask c.gd.toSpec.σ.length mask)))
    else acc
  (c, (mask + 1, acc'))

/-- Pure mask-loop output starting from `(c, 0, rZero c.m)` after `2 ^ c.gd.σCodes.length` steps. -/
noncomputable def maskLoopFn (c : MaskCtx) : RingElem :=
  (maskStepFn^[2 ^ c.gd.σCodes.length] (c, (0, rZero c.m))).2.2

/-- Exact algebraic agreement of `maskLoopFn` with `∑ τ ∈ G.validTaus, evalElem ... (nodeTargetRem ...)`. -/
theorem maskLoopFn_agrees (c : MaskCtx)
    (hok : c.Ok)
    (hcodes : ∀ x ∈ c.gd.σCodes, x < c.gd.g + 2) :
    let ctx_w : RingCtx := (c.p ^ (c.e_w + 1), c.fRem)
    let fLift := ctxPoly ctx_w.1 ctx_w.2
    ValidElem ctx_w (maskLoopFn c) ∧
    evalElem fLift (maskLoopFn c) =
      ∑ τ ∈ c.gd.toSpec.validTaus,
        evalElem fLift (nodeTargetRem (buildNodeInput c.gd.toSpec c.p c.e_w c.m c.fRem c.constPoly c.basePairs τ)) := by
  set ctx_w : RingCtx := (c.p ^ (c.e_w + 1), c.fRem)
  set fLift := ctxPoly ctx_w.1 ctx_w.2
  have hM0_pos : 0 < ctx_w.1 := pow_pos hok.1 _
  have hfm : c.fRem.length = c.m := hok.2.1
  have hinv : ∀ k ≤ 2 ^ c.gd.σCodes.length,
      let st := maskStepFn^[k] (c, (0, rZero c.m))
      st.1 = c ∧ st.2.1 = k ∧ ValidElem ctx_w st.2.2 ∧
      evalElem fLift st.2.2 =
        ∑ mask ∈ Finset.range k,
          if tauMaskValidCodes c.gd.σCodes mask then
            evalElem fLift (nodeTargetRem (buildNodeInput c.gd.toSpec c.p c.e_w c.m c.fRem c.constPoly c.basePairs
              (decodeTauMask c.gd.toSpec.σ.length mask)))
          else 0 := by
    intro k hk
    induction k with
    | zero =>
      simp only [Function.iterate_zero_apply, Finset.range_zero, Finset.sum_empty]
      refine ⟨trivial, trivial, ?_, evalElem_rZero fLift c.m⟩
      rw [← hfm]; exact rZero_valid hM0_pos
    | succ k ih =>
      obtain ⟨hc_eq, hk_eq, hv_k, heval_k⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', Finset.sum_range_succ]
      rcases hst : maskStepFn^[k] (c, (0, rZero c.m)) with ⟨c', m', acc'⟩
      rw [hst] at hc_eq hk_eq hv_k heval_k
      dsimp only at hc_eq hk_eq hv_k heval_k
      rw [hc_eq, hk_eq]
      dsimp only [maskStepFn]
      refine ⟨rfl, rfl, ?_, ?_⟩
      · split_ifs with hval
        · exact rAdd_valid hM0_pos hv_k.1
        · exact hv_k
      · rw [← heval_k]
        split_ifs with hval
        · have hV := hok.2.2.2.2.2.2.2.2.2.2.2.2 k (by omega) hval
          have hrem_len : (nodeTargetRem (buildNodeInput c.gd.toSpec c.p c.e_w c.m
              c.fRem c.constPoly c.basePairs (decodeTauMask c.gd.toSpec.σ.length k))).length = c.m :=
            nodeTargetRem_length hV
          have hlen_eq : acc'.length = (nodeTargetRem (buildNodeInput c.gd.toSpec c.p c.e_w c.m
              c.fRem c.constPoly c.basePairs (decodeTauMask c.gd.toSpec.σ.length k))).length := by
            rw [hv_k.1, hfm, hrem_len]
          exact evalElem_rAdd fLift hlen_eq
        · rw [add_zero]
  obtain ⟨_, _, hv_fin, heval_fin⟩ := hinv (2 ^ c.gd.σCodes.length) le_rfl
  refine ⟨hv_fin, heval_fin.trans ?_⟩
  have hσ_len : c.gd.σCodes.length = c.gd.toSpec.σ.length := by
    simp [GroupData.toSpec]
  have hsum := sum_validTaus_eq_mask c.gd.toSpec c.gd.σCodes hσ_len hcodes rfl
    (fun τ => evalElem fLift (nodeTargetRem (buildNodeInput c.gd.toSpec c.p c.e_w c.m c.fRem c.constPoly c.basePairs τ)))
  rw [hsum]
  exact Finset.sum_congr (by rw [hσ_len]) fun _ _ => rfl

-- Machines for `maskLoopProg`:
private abbrev ValidMaskCtx := { c : MaskCtx // c.Ok }
private abbrev ValidMaskState := { st : MaskState // st.Ok }
private abbrev ValidActiveMaskState :=
  { st : MaskState // st.Ok ∧ st.2.1 < 2 ^ st.1.gd.σCodes.length }
private abbrev ValidRunMaskState :=
  { st : MaskState // st.Ok ∧ st.2.1 < 2 ^ st.1.gd.σCodes.length ∧
      tauMaskValidCodes st.1.gd.σCodes st.2.1 = true }
private abbrev ValidAddState :=
  { p : MaskState × RingElem // p.1.Ok ∧ p.2.length = p.1.1.m }

private lemma P_maskInit :
    P (fun x : ValidMaskCtx => encode x.val)
      (fun x : ValidMaskCtx => ((x.val, (0, rZero x.val.m)) : MaskState)) := by
  have hc := P.input (fun x : ValidMaskCtx => encode x.val)
  obtain ⟨_, _, _, hm, _, _, _, hpad⟩ := P_mc_proj hc
  have hsm : Small (fun x : ValidMaskCtx => encode x.val) (fun x => x.val.m) := by
    have hfl := (P_mc_proj hc).2.2.2.2.1.length_small
    exact hfl.mono fun x => by rw [x.property.2.1]
  exact hc.pair ((P.const _ 0).pair (ArrayScanVM.P_rZero hm hsm))

private lemma P_maskCond :
    P (fun x : ValidMaskState => encode x.val)
      (fun x : ValidMaskState => (decide (x.val.2.1 < 2 ^ x.val.1.gd.σCodes.length), x.val)) := by
  have hst := P.input (fun x : ValidMaskState => encode x.val)
  obtain ⟨hgd, _, _, _, _, _, _, _⟩ := P_mc_proj hst.fst
  have hσ := P_gd_σCodes hgd
  have h2pow : P (fun x : ValidMaskState => encode x.val) (fun x => 2 ^ x.val.1.gd.σCodes.length) :=
    (P.const _ 2).npow hσ.length hσ.length_small
  exact (hst.snd.fst.nlt h2pow).pair hst

private lemma P_maskCheckValid :
    P (fun x : ValidActiveMaskState => encode x.val)
      (fun x : ValidActiveMaskState => (tauMaskValidCodes x.val.1.gd.σCodes x.val.2.1, x.val)) := by
  have hst := P.input (fun x : ValidActiveMaskState => encode x.val)
  obtain ⟨hgd, _, _, _, _, _, _, _⟩ := P_mc_proj hst.fst
  exact (P_tauMaskValidCodes (P_gd_σCodes hgd) hst.snd.fst).pair hst

private lemma P_maskBuildNode :
    P (fun x : ValidRunMaskState => encode x.val)
      (fun x : ValidRunMaskState =>
        buildNodeInput x.val.1.gd.toSpec x.val.1.p x.val.1.e_w x.val.1.m
          x.val.1.fRem x.val.1.constPoly x.val.1.basePairs
          (decodeTauMask x.val.1.gd.toSpec.σ.length x.val.2.1)) := by
  have hst := P.input (fun x : ValidRunMaskState => encode x.val)
  obtain ⟨hgd, hp, hew, hm, hfRem, hcp, hbp, hpad⟩ := P_mc_proj hst.fst
  have hsp := hpad.length_small
  exact P_buildNodeInput hgd hp hew (hsp.mono fun x => x.property.1.1.2.2.1) hm hfRem hcp hbp hst.snd.fst
    (hsp.mono fun x => x.property.1.1.2.2.2.1)
    (hsp.mono fun x => x.property.1.1.2.2.2.2.1)
    (hsp.mono fun x => x.property.1.1.2.2.2.2.2.1)
    (hsp.mono fun x => x.property.1.1.2.2.2.2.2.2.1)
    (hsp.mono fun x => x.property.1.1.2.2.2.2.2.2.2.1)
    (hsp.mono fun x => x.property.1.1.2.2.2.2.2.2.2.2.1)
    (hsp.mono fun x => x.property.1.1.2.2.2.2.2.2.2.2.2.1)
    (hsp.mono fun x => x.property.1.1.2.2.2.2.2.2.2.2.2.2.2.1 x.val.2.1 x.property.2.1)

private lemma P_maskAddStep :
    P (fun x : ValidAddState => encode x.val)
      (fun x : ValidAddState =>
        ((x.val.1.1, (x.val.1.2.1 + 1,
          rAdd (x.val.1.1.p ^ (x.val.1.1.e_w + 1)) x.val.1.2.2 x.val.2)) : MaskState)) := by
  have hx := P.input (fun x : ValidAddState => encode x.val)
  obtain ⟨_, hp, hew, _, _, _, _, hpad⟩ := P_mc_proj hx.fst.fst
  have hsew : Small (fun x : ValidAddState => encode x.val) (fun x => x.val.1.1.e_w) :=
    hpad.length_small.mono fun x => x.property.1.1.2.2.1
  have hM0 := hp.npow (hew.nadd (P.const _ 1)) hsew.succ
  exact hx.fst.fst.pair ((hx.fst.snd.fst.nadd (P.const _ 1)).pair (PTKit.P.rAdd hM0 hx.fst.snd.snd hx.snd))

private lemma P_maskSkipStep :
    P (fun x : ValidActiveMaskState => encode x.val)
      (fun x : ValidActiveMaskState => ((x.val.1, (x.val.2.1 + 1, x.val.2.2)) : MaskState)) := by
  have hst := P.input (fun x : ValidActiveMaskState => encode x.val)
  exact hst.fst.pair ((hst.snd.fst.nadd (P.const _ 1)).pair hst.snd.snd)

private lemma P_maskFinish :
    P (fun x : ValidMaskState => encode x.val) (fun x : ValidMaskState => x.val.2.2) :=
  (P.input (fun x : ValidMaskState => encode x.val)).snd.snd

private noncomputable def maskInitM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_maskInit)
private noncomputable def maskInitK : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_maskInit))
private noncomputable def maskCondM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_maskCond)
private noncomputable def maskCondK : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_maskCond))
private noncomputable def maskCheckM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_maskCheckValid)
private noncomputable def maskCheckK : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_maskCheckValid))
private noncomputable def maskBuildM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_maskBuildNode)
private noncomputable def maskBuildK : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_maskBuildNode))
private noncomputable def maskAddM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_maskAddStep)
private noncomputable def maskAddK : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_maskAddStep))
private noncomputable def maskSkipM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_maskSkipStep)
private noncomputable def maskSkipK : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_maskSkipStep))
private noncomputable def maskFinM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_maskFinish)
private noncomputable def maskFinK : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_maskFinish))

/-- Complete inner `mask < 2 ^ gd.σCodes.length` two-zone program calling `InnerMachine.innerMachine`. -/
noncomputable def maskLoopProg : TwoZoneProg innerMachine :=
  (TwoZoneProg.liftR maskInitM).seq
    ((ctrlWhileTZ maskCondM
      (branchPairTZ maskCheckM
        ((TwoZoneProg.liftR (duplicate.seq maskBuildM)).seq
          ((TwoZoneProg.callInnerTree (inner := innerMachine)).seq
            (TwoZoneProg.liftR (restore.seq (pairTag.seq maskAddM)))))
        (TwoZoneProg.liftR maskSkipM))).seq
      (TwoZoneProg.liftR maskFinM))

private lemma width_encode_validElem_le {M₀ : ℕ} {fRem a : RingElem}
    (hv : ValidElem (M₀, fRem) a) :
    (encode a).width ≤ fRem.length * (M₀.size + 2) + 1 := by
  have h1 : ∀ l : List ℕ, (∀ x ∈ l, x < M₀) → (encode l).width ≤ l.length * (M₀.size + 2) + 1 := by
    intro l hl
    induction l with
    | nil =>
      change (Tree.num 0).width ≤ 0 * (M₀.size + 2) + 1; simp [Tree.width]
    | cons x xs ih =>
      have hx : x < M₀ := hl x List.mem_cons_self
      have hxs := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      have hwx : (encode x).width ≤ M₀.size + 1 := by
        rw [width_encode_nat]; have := Nat.size_le_size hx.le; omega
      have hcons : (encode (x :: xs)).width = (encode x).width + (encode xs).width + 1 := rfl
      rw [hcons]; simp only [List.length_cons]
      nlinarith
  rw [← hv.1]
  exact h1 a hv.2

/-- Complete `TwoZoneProg.Runs` specification for `maskLoopProg`! -/
theorem maskLoopProg_spec :
    ∃ k_m : ℕ,
      ∀ (c : MaskCtx) (_ : c.Ok) (s u : Word) (W_node L_node S0_node : ℕ),
        (∀ mask < 2 ^ c.gd.σCodes.length, tauMaskValidCodes c.gd.σCodes mask = true →
          let inp := buildNodeInput c.gd.toSpec c.p c.e_w c.m c.fRem c.constPoly c.basePairs
            (decodeTauMask c.gd.toSpec.σ.length mask)
          (encode inp).width ≤ W_node ∧ innerTime inp ≤ L_node ∧ innerSpace inp ≤ S0_node) →
        let M₀ := c.p ^ (c.e_w + 1)
        let W_base := (encode c).width + c.m * (M₀.size + 2) + W_node + 4
        maskLoopProg.Runs
          (max s.length u.length + (W_base + 2) ^ k_m)
          L_node
          (max S0_node (2 * W_base))
          (io ((encode c).bits ++ s) u) (io [] [])
          (io ((encode (maskLoopFn c)).bits ++ s) u) (io [] [])
          ((2 ^ c.gd.σCodes.length + 1) * (W_base + 2) ^ k_m)
          (2 ^ c.gd.σCodes.length) := by
  let kMax := max (max maskInitK (max maskCondK maskCheckK))
    (max (max maskBuildK maskAddK) (max maskSkipK maskFinK))
  refine ⟨2 * kMax + 10, fun c hok s u W_node L_node S0_node hnode => ?_⟩
  set M₀ := c.p ^ (c.e_w + 1)
  set W_base := (encode c).width + c.m * (M₀.size + 2) + W_node + 4
  set N := 2 ^ c.gd.σCodes.length
  have hM0_pos : 0 < M₀ := pow_pos hok.1 _
  have hN_le_pad : N ≤ c.pad.length := hok.2.2.2.2.2.2.2.2.2.2.1
  have hpad_w : c.pad.length ≤ (encode c).width := by
    have h1 : c.pad.length ≤ (encode c.pad).width := (width_encode_bool_list c.pad).1
    change c.pad.length ≤ ((encode c.gd).width + ((encode c.p).width + ((encode c.e_w).width + (encode c.m).width + 1) + 1) + 1) +
      ((encode c.fRem).width + ((encode c.constPoly).width + ((encode c.basePairs).width + (encode c.pad).width + 1) + 1) + 1) + 1
    omega
  have hN_le_W : N ≤ W_base := by omega
  have hiter : ∀ j ≤ N,
      let st := maskStepFn^[j] (c, (0, rZero c.m))
      st.Ok ∧ st.1 = c ∧ st.2.1 = j ∧
      (encode st).width ≤ 2 * W_base := by
    intro j hj
    induction j with
    | zero =>
      simp only [Function.iterate_zero_apply]
      have hv0 : ValidElem (M₀, c.fRem) (rZero c.m) := by rw [← hok.2.1]; exact rZero_valid hM0_pos
      refine ⟨⟨hok, Nat.zero_le _, hv0⟩, trivial, trivial, ?_⟩
      have hw_r0 := width_encode_validElem_le hv0
      rw [hok.2.1] at hw_r0
      change (encode c).width + ((encode (0 : ℕ)).width + (encode (rZero c.m)).width + 1) + 1 ≤ 2 * W_base
      rw [width_encode_nat]; simp only [Nat.size_zero]; omega
    | succ j ih =>
      obtain ⟨hok_j, hc_j, hm_j, _⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      rcases hst : maskStepFn^[j] (c, (0, rZero c.m)) with ⟨c', m', acc'⟩
      rw [hst] at hok_j hc_j hm_j; dsimp only at hok_j hc_j hm_j
      rw [hc_j, hm_j]
      have hv' : ValidElem (M₀, c.fRem) (maskStepFn (c, (j, acc'))).2.2 := by
        dsimp only [maskStepFn]
        split_ifs with hval
        · exact rAdd_valid hM0_pos (by simpa [hc_j] using hok_j.2.2.1)
        · simpa [hc_j, M₀] using hok_j.2.2
      have hw_acc := width_encode_validElem_le hv'
      rw [hok.2.1] at hw_acc
      have hsz_j1 : (j + 1).size ≤ W_base := by
        have h1 : j + 1 ≤ N := hj
        have h2 : (j + 1).size ≤ N := by
          cases h : j + 1 with
          | zero => simp
          | succ m => exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
        omega
      refine ⟨⟨hok, hj, hv'⟩, rfl, rfl, ?_⟩
      change (encode c).width + ((encode (j + 1)).width + (encode (maskStepFn (c, (j, acc'))).2.2).width + 1) + 1 ≤ 2 * W_base
      rw [width_encode_nat]; omega
  let B := (W_base + 2) ^ (2 * kMax + 4)
  have hWb_ge : 4 ≤ W_base := by dsimp only [W_base]; omega
  have hB_ge4 : (W_base + 2) ^ 4 ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow4 : ∀ k ≤ kMax, (4 * W_base + 2) ^ k ≤ B := by
    intro k hk
    have h4l : 4 * W_base + 2 ≤ (W_base + 2) ^ 2 := by nlinarith
    calc (4 * W_base + 2) ^ k ≤ ((W_base + 2) ^ 2) ^ k := Nat.pow_le_pow_left h4l k
      _ = (W_base + 2) ^ (2 * k) := (pow_mul _ _ _).symm
      _ ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
  have hW_le_B : 64 * W_base + 200 ≤ B := by
    have h1 : (W_base + 2) ^ 2 = W_base * W_base + 4 * W_base + 4 := by ring
    have h2 : 36 ≤ (W_base + 2) ^ 2 := by nlinarith
    have h3 : (W_base + 2) ^ 4 = (W_base + 2) ^ 2 * (W_base + 2) ^ 2 := by ring
    have h4 : 36 * (W_base + 2) ^ 2 ≤ (W_base + 2) ^ 4 := by rw [h3]; exact Nat.mul_le_mul_right _ h2
    have h5 : 64 * W_base + 200 ≤ 36 * (W_base + 2) ^ 2 := by nlinarith
    omega
  have hB100_le : 100 * B ≤ (W_base + 2) ^ (2 * kMax + 10) := by
    have h6 : 100 ≤ (W_base + 2) ^ 6 := by
      have : 6 ≤ W_base + 2 := by omega
      calc 100 ≤ 6 ^ 6 := by decide
        _ ≤ (W_base + 2) ^ 6 := Nat.pow_le_pow_left this 6
    calc 100 * B ≤ (W_base + 2) ^ 6 * B := Nat.mul_le_mul_right _ h6
      _ = (W_base + 2) ^ (2 * kMax + 10) := by dsimp only [B]; rw [← pow_add]; congr 1; omega
  let S_big := max s.length u.length + 40 * B
  let S0_big := max S0_node (2 * W_base)
  have hInit : (TwoZoneProg.liftR (inner := innerMachine) maskInitM).Runs S_big L_node S0_big
      (io ((encode c).bits ++ s) u) (io [] [])
      (io ((encode (maskStepFn^[0] (c, (0, rZero c.m)))).bits ++ s) u) (io [] []) B 0 := by
    have h0 : SpaceRuns maskInitM (io ((encode c).bits ++ s) u)
        (io ((encode (c, (0, rZero c.m))).bits ++ s) u)
        (((encode c).width + 2) ^ maskInitK)
        (max (2 * (encode c).width + s.length) u.length + 2 * ((encode c).width + 2) ^ maskInitK) :=
      Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_maskInit)) ⟨c, hok⟩ s u
    have hcw : (encode c).width ≤ W_base := by dsimp only [W_base]; omega
    have hp : ((encode c).width + 2) ^ maskInitK ≤ B :=
      (Nat.pow_le_pow_left (by omega) _).trans (hpow4 maskInitK (by dsimp only [kMax]; omega))
    have h1 := TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_node)
      (h0.mono hp (show max (2 * (encode c).width + s.length) u.length + 2 * ((encode c).width + 2) ^ maskInitK ≤ S_big by
        dsimp only [S_big]; omega))
    exact h1.mono le_rfl le_rfl (by simp [width_io_two]) le_rfl le_rfl
  let xs : ℕ → Tree := fun j => encode (maskStepFn^[j] (c, (0, rZero c.m)))
  have hCond : ∀ j ≤ N,
      SpaceRuns maskCondM (io ((xs j).bits ++ s) u)
        (io ((Tree.pair (encode (decide (j < N))) (xs j)).bits ++ s) u) B (max s.length u.length + 10 * B) := by
    intro j hj
    obtain ⟨hok_j, hc_j, hm_j, hw_j⟩ := hiter j hj
    have h0 : SpaceRuns maskCondM (io ((xs j).bits ++ s) u)
        (io ((Tree.pair (encode (decide ((maskStepFn^[j] (c, (0, rZero c.m))).2.1 <
            2 ^ (maskStepFn^[j] (c, (0, rZero c.m))).1.gd.σCodes.length))) (xs j)).bits ++ s) u)
        (((xs j).width + 2) ^ maskCondK)
        (max (2 * (xs j).width + s.length) u.length + 2 * ((xs j).width + 2) ^ maskCondK) :=
      Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_maskCond))
        ⟨maskStepFn^[j] (c, (0, rZero c.m)), hok_j⟩ s u
    have hxw : (xs j).width ≤ 2 * W_base := hw_j
    have hp : ((xs j).width + 2) ^ maskCondK ≤ B :=
      (Nat.pow_le_pow_left (by omega) _).trans (hpow4 maskCondK (by dsimp only [kMax]; omega))
    have hcond_eq : decide ((maskStepFn^[j] (c, (0, rZero c.m))).2.1 <
        2 ^ (maskStepFn^[j] (c, (0, rZero c.m))).1.gd.σCodes.length) = decide (j < N) := by
      rw [hc_j, hm_j]
    rw [hcond_eq] at h0
    exact h0.mono hp (by omega)
  have hBody : ∀ j < N,
      (branchPairTZ maskCheckM
        ((TwoZoneProg.liftR (duplicate.seq maskBuildM)).seq
          ((TwoZoneProg.callInnerTree (inner := innerMachine)).seq
            (TwoZoneProg.liftR (restore.seq (pairTag.seq maskAddM)))))
        (TwoZoneProg.liftR maskSkipM)).Runs
        (max s.length u.length + 30 * B) L_node S0_big
        (io ((xs j).bits ++ s) u) (io [] [])
        (io ((xs (j + 1)).bits ++ s) u) (io [] [])
        (40 * B) 1 := by
    intro j hj
    obtain ⟨hok_j, hc_j, hm_j, hw_j⟩ := hiter j hj.le
    have hxw : (xs j).width ≤ 2 * W_base := hw_j
    have hact : (maskStepFn^[j] (c, (0, rZero c.m))).Ok ∧
        (maskStepFn^[j] (c, (0, rZero c.m))).2.1 < 2 ^ (maskStepFn^[j] (c, (0, rZero c.m))).1.gd.σCodes.length :=
      ⟨hok_j, by rw [hc_j, hm_j]; exact hj⟩
    have hchk0 : SpaceRuns maskCheckM (io ((xs j).bits ++ s) u)
        (io ((Tree.pair (encode (tauMaskValidCodes (maskStepFn^[j] (c, (0, rZero c.m))).1.gd.σCodes
            (maskStepFn^[j] (c, (0, rZero c.m))).2.1)) (xs j)).bits ++ s) u)
        (((xs j).width + 2) ^ maskCheckK)
        (max (2 * (xs j).width + s.length) u.length + 2 * ((xs j).width + 2) ^ maskCheckK) :=
      Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_maskCheckValid))
        ⟨maskStepFn^[j] (c, (0, rZero c.m)), hact⟩ s u
    have hp_chk : ((xs j).width + 2) ^ maskCheckK ≤ B :=
      (Nat.pow_le_pow_left (by omega) _).trans (hpow4 maskCheckK (by dsimp only [kMax]; omega))
    have hchk : SpaceRuns maskCheckM (io ((xs j).bits ++ s) u)
        (io ((Tree.pair (encode (tauMaskValidCodes c.gd.σCodes j)) (xs j)).bits ++ s) u)
        B (max s.length u.length + 10 * B) := by
      rw [hc_j, hm_j] at hchk0
      exact hchk0.mono hp_chk (by omega)
    have hstep_eq : maskStepFn^[j + 1] (c, (0, rZero c.m)) =
        maskStepFn (maskStepFn^[j] (c, (0, rZero c.m))) := Function.iterate_succ_apply' _ _ _
    by_cases hval : tauMaskValidCodes c.gd.σCodes j = true
    · rw [hval] at hchk
      set stj := maskStepFn^[j] (c, (0, rZero c.m))
      set inp := buildNodeInput c.gd.toSpec c.p c.e_w c.m c.fRem c.constPoly c.basePairs
        (decodeTauMask c.gd.toSpec.σ.length j)
      have hrun_ok : stj.Ok ∧ stj.2.1 < 2 ^ stj.1.gd.σCodes.length ∧
          tauMaskValidCodes stj.1.gd.σCodes stj.2.1 = true :=
        ⟨hok_j, hact.2, by rw [hc_j, hm_j]; exact hval⟩
      obtain ⟨hWinp, hLinp, hS0inp⟩ := hnode j hj hval
      have hVinp : inp.Valid := hok.2.2.2.2.2.2.2.2.2.2.2.2 j hj hval
      have hrem_v : ValidElem (M₀, c.fRem) (nodeTargetRem inp) :=
        ⟨by rw [hok.2.1]; exact nodeTargetRem_length hVinp, fun x hx => nodeTargetRem_mem_lt hVinp x hx⟩
      have hrem_w : (encode (nodeTargetRem inp)).width ≤ W_base := by
        have h := width_encode_validElem_le hrem_v; rw [hok.2.1] at h; omega
      have hdup := duplicate_space (xs j) s u
      have hbld0 : SpaceRuns maskBuildM (io ((xs j).bits ++ s) ((xs j).bits ++ u))
          (io ((encode (buildNodeInput stj.1.gd.toSpec stj.1.p stj.1.e_w stj.1.m stj.1.fRem stj.1.constPoly stj.1.basePairs
            (decodeTauMask stj.1.gd.toSpec.σ.length stj.2.1))).bits ++ s) ((xs j).bits ++ u))
          (((xs j).width + 2) ^ maskBuildK)
          (max (2 * (xs j).width + s.length) ((xs j).bits ++ u).length + 2 * ((xs j).width + 2) ^ maskBuildK) :=
        Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_maskBuildNode))
          ⟨stj, hrun_ok⟩ s ((xs j).bits ++ u)
      have hinp_eq : buildNodeInput stj.1.gd.toSpec stj.1.p stj.1.e_w stj.1.m stj.1.fRem stj.1.constPoly stj.1.basePairs
          (decodeTauMask stj.1.gd.toSpec.σ.length stj.2.1) = inp := by
        rw [hc_j, hm_j]
      rw [hinp_eq] at hbld0
      have hp_bld : ((xs j).width + 2) ^ maskBuildK ≤ B :=
        (Nat.pow_le_pow_left (by omega) _).trans (hpow4 maskBuildK (by dsimp only [kMax]; omega))
      have h12 : (TwoZoneProg.liftR (inner := innerMachine) (duplicate.seq maskBuildM)).Runs
          (max s.length u.length + 20 * B) L_node S0_big
          (io ((xs j).bits ++ s) u) (io [] [])
          (io ((encode inp).bits ++ s) ((xs j).bits ++ u)) (io [] []) (2 * B) 0 := by
        have hseq := seq_space hdup hbld0
        have htr := TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_node)
          (hseq.mono (show 6 * (xs j).width + 3 + ((xs j).width + 2) ^ maskBuildK ≤ 2 * B by omega)
            (show max (max (2 * (xs j).width + s.length) u.length + 12 * (xs j).width + 6)
                (max (2 * (xs j).width + s.length) ((xs j).bits ++ u).length + 2 * ((xs j).width + 2) ^ maskBuildK) ≤
                max s.length u.length + 20 * B by
              simp only [List.length_append, Tree.bits_length]; omega))
        exact htr.mono le_rfl le_rfl (by simp [width_io_two]) le_rfl le_rfl
      have hinner_raw := innerMachine_runs hVinp
      have hcall := TwoZoneProg.callInnerTree_runs (s := s) (u := (xs j).bits ++ u)
        (hinner_raw.mono hLinp hS0inp)
      have hcall' : (TwoZoneProg.callInnerTree (inner := innerMachine)).Runs
          (max s.length u.length + 20 * B) L_node S0_big
          (io ((encode inp).bits ++ s) ((xs j).bits ++ u)) (io [] [])
          (io ((encode (nodeTargetRem inp)).bits ++ s) ((xs j).bits ++ u)) (io [] []) (2 * B) 1 := by
        have hWinp' : (encode inp).width ≤ W_base := by
          have : (encode inp).width ≤ W_node := hWinp
          dsimp only [W_base]; omega
        refine hcall.mono ?_ le_rfl ?_ ?_ le_rfl
        · simp only [List.length_append, Tree.bits_length]; omega
        · simp only [Tree.bits_length]; dsimp only [S0_big]; omega
        · simp only [Tree.bits_length]; omega
      have hrest := restore_space (xs j) ((encode (nodeTargetRem inp)).bits ++ s) u
      have hpair := pairTag_space (xs j) (encode (nodeTargetRem inp)) s u
      have hadd_ok : stj.Ok ∧ (nodeTargetRem inp).length = stj.1.m :=
        ⟨hok_j, by rw [hc_j]; exact nodeTargetRem_length hVinp⟩
      have hadd0 : SpaceRuns maskAddM
          (io ((encode (stj, nodeTargetRem inp)).bits ++ s) u)
          (io ((encode (stj.1, (stj.2.1 + 1, rAdd (stj.1.p ^ (stj.1.e_w + 1)) stj.2.2 (nodeTargetRem inp)))).bits ++ s) u)
          (((encode (stj, nodeTargetRem inp)).width + 2) ^ maskAddK)
          (max (2 * (encode (stj, nodeTargetRem inp)).width + s.length) u.length +
            2 * ((encode (stj, nodeTargetRem inp)).width + 2) ^ maskAddK) :=
        Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_maskAddStep))
          ⟨(stj, nodeTargetRem inp), hadd_ok⟩ s u
      have hadd_out : (stj.1, (stj.2.1 + 1, rAdd (stj.1.p ^ (stj.1.e_w + 1)) stj.2.2 (nodeTargetRem inp))) =
          maskStepFn^[j + 1] (c, (0, rZero c.m)) := by
        rw [hstep_eq]; dsimp only [maskStepFn]
        change (stj.1, (stj.2.1 + 1, rAdd (stj.1.p ^ (stj.1.e_w + 1)) stj.2.2 (nodeTargetRem inp))) =
          (stj.1, (stj.2.1 + 1, if tauMaskValidCodes stj.1.gd.σCodes stj.2.1 then
            rAdd (stj.1.p ^ (stj.1.e_w + 1)) stj.2.2 (nodeTargetRem (buildNodeInput stj.1.gd.toSpec stj.1.p stj.1.e_w stj.1.m
              stj.1.fRem stj.1.constPoly stj.1.basePairs (decodeTauMask stj.1.gd.toSpec.σ.length stj.2.1))) else stj.2.2))
        rw [hc_j, hm_j, hval]; rfl
      have hadd_w : (encode (stj, nodeTargetRem inp)).width ≤ 4 * W_base := by
        change (xs j).width + (encode (nodeTargetRem inp)).width + 1 ≤ 4 * W_base; omega
      have hp_add : ((encode (stj, nodeTargetRem inp)).width + 2) ^ maskAddK ≤ B :=
        (Nat.pow_le_pow_left (by omega) _).trans (hpow4 maskAddK (by dsimp only [kMax]; omega))
      have hadd1 : SpaceRuns maskAddM
          (io ((Tree.pair (xs j) (encode (nodeTargetRem inp))).bits ++ s) u)
          (io ((xs (j + 1)).bits ++ s) u)
          B (max s.length u.length + 20 * B) := by
        rw [hadd_out] at hadd0
        exact hadd0.mono hp_add (by omega)
      have h3 : (TwoZoneProg.liftR (inner := innerMachine) (restore.seq (pairTag.seq maskAddM))).Runs
          (max s.length u.length + 20 * B) L_node S0_big
          (io ((encode (nodeTargetRem inp)).bits ++ s) ((xs j).bits ++ u)) (io [] [])
          (io ((xs (j + 1)).bits ++ s) u) (io [] []) (2 * B) 0 := by
        have hseq : SpaceRuns (restore.seq (pairTag.seq maskAddM))
            (io ((encode (nodeTargetRem inp)).bits ++ s) ((xs j).bits ++ u))
            (io ((xs (j + 1)).bits ++ s) u) (2 * B) (max s.length u.length + 20 * B) :=
          (seq_space hrest (seq_space hpair hadd1)).mono
            (by omega)
            (by simp only [List.length_append, Tree.bits_length]; omega)
        have htr := TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_node) hseq
        exact htr.mono le_rfl le_rfl (by simp [width_io_two]) le_rfl le_rfl
      have hT := TwoZoneProg.seq_runs h12 (TwoZoneProg.seq_runs hcall' h3)
      have hbr := branchPairTZ_true_runs (pF := TwoZoneProg.liftR maskSkipM) hchk hT
      exact hbr.mono (by omega) (by simp) (by simp) (by omega) (by omega)
    · have hvalf : tauMaskValidCodes c.gd.σCodes j = false := Bool.eq_false_iff.mpr hval
      rw [hvalf] at hchk
      set stj := maskStepFn^[j] (c, (0, rZero c.m))
      have hskip0 : SpaceRuns maskSkipM (io ((xs j).bits ++ s) u)
          (io ((encode (stj.1, (stj.2.1 + 1, stj.2.2))).bits ++ s) u)
          (((xs j).width + 2) ^ maskSkipK)
          (max (2 * (xs j).width + s.length) u.length + 2 * ((xs j).width + 2) ^ maskSkipK) :=
        Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_maskSkipStep))
          ⟨stj, hact⟩ s u
      have hskip_out : (stj.1, (stj.2.1 + 1, stj.2.2)) = maskStepFn^[j + 1] (c, (0, rZero c.m)) := by
        rw [hstep_eq]; dsimp only [maskStepFn]
        have hv' : tauMaskValidCodes stj.1.gd.σCodes stj.2.1 = false := by rw [hc_j, hm_j]; exact hvalf
        simp only [hv', Bool.false_eq_true, ↓reduceIte]
      rw [hskip_out] at hskip0
      have hp_sk : ((xs j).width + 2) ^ maskSkipK ≤ B :=
        (Nat.pow_le_pow_left (by omega) _).trans (hpow4 maskSkipK (by dsimp only [kMax]; omega))
      have hF : (TwoZoneProg.liftR (inner := innerMachine) maskSkipM).Runs
          (max s.length u.length + 20 * B) L_node S0_big
          (io ((xs j).bits ++ s) u) (io [] [])
          (io ((xs (j + 1)).bits ++ s) u) (io [] []) B 0 := by
        have htr := TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_node)
          (hskip0.mono hp_sk
            (show max (2 * (xs j).width + s.length) u.length + 2 * ((xs j).width + 2) ^ maskSkipK ≤
              max s.length u.length + 20 * B by omega))
        exact htr.mono le_rfl le_rfl (by simp [width_io_two]) le_rfl le_rfl
      have hbr := branchPairTZ_false_runs (pT := (TwoZoneProg.liftR (duplicate.seq maskBuildM)).seq
        ((TwoZoneProg.callInnerTree (inner := innerMachine)).seq
          (TwoZoneProg.liftR (restore.seq (pairTag.seq maskAddM))))) hchk hF
      exact hbr.mono (by omega) le_rfl le_rfl (by omega) (by omega)
  have hWhile := ctrlWhileTZ_runs maskCondM _ xs (fun j => decide (j < N)) s u
    N B (max s.length u.length + 10 * B) (40 * B) 1 (max s.length u.length + 30 * B) L_node S0_big
    (fun j hj => decide_eq_true hj) (decide_eq_false (lt_irrefl N)) hCond hBody
  have hFin : (TwoZoneProg.liftR (inner := innerMachine) maskFinM).Runs S_big L_node S0_big
      (io ((xs N).bits ++ s) u) (io [] [])
      (io ((encode (maskLoopFn c)).bits ++ s) u) (io [] []) B 0 := by
    obtain ⟨hok_N, _, _, hw_N⟩ := hiter N le_rfl
    have hxwN : (xs N).width ≤ 2 * W_base := hw_N
    have h0 : SpaceRuns maskFinM (io ((xs N).bits ++ s) u)
        (io ((encode (maskLoopFn c)).bits ++ s) u)
        (((xs N).width + 2) ^ maskFinK)
        (max (2 * (xs N).width + s.length) u.length + 2 * ((xs N).width + 2) ^ maskFinK) :=
      Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_maskFinish))
        ⟨maskStepFn^[N] (c, (0, rZero c.m)), hok_N⟩ s u
    have hp : ((xs N).width + 2) ^ maskFinK ≤ B :=
      (Nat.pow_le_pow_left (by omega) _).trans (hpow4 maskFinK (by dsimp only [kMax]; omega))
    have htr := TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_node)
      (h0.mono hp (show max (2 * (xs N).width + s.length) u.length + 2 * ((xs N).width + 2) ^ maskFinK ≤ S_big by
        dsimp only [S_big]; omega))
    exact htr.mono le_rfl le_rfl (by simp [width_io_two]) le_rfl le_rfl
  have hAll := TwoZoneProg.seq_runs hInit (TwoZoneProg.seq_runs hWhile hFin)
  refine hAll.mono ?_ (by simp) (by dsimp only [S0_big, W_base]; omega) ?_ (by omega)
  · change max S_big _ ≤ max s.length u.length + (W_base + 2) ^ (2 * kMax + 10)
    dsimp only [S_big]; omega
  · have h1 : B + (N * (40 * B + B + 6) + B + 4 + B) ≤ (N + 1) * (100 * B) := by
      have : 40 * B + B + 6 ≤ 100 * B := by omega
      have hmul := Nat.mul_le_mul_left N this
      have : (N + 1) * (100 * B) = N * (100 * B) + 100 * B := by ring
      omega
    exact h1.trans (Nat.mul_le_mul_left (N + 1) hB100_le)

end MaskLoop

/-! ## Section 3: Branch Finalization (`finalizeBranchFn`) & Evaluation at `1` (`evalAtOneNeZeroFn`) -/

section FinalizeBranch

/-- Given `recSum` in column `0` and running `totalJet` in column `1` of `rs`, and `mem_work` holding
`bwTS` (`0`), `bwD0Pow` (`2`), `bwWeight` (`1`), computes
`totalJet := totalJet + (recSum ∘ t_S) * D0_pow_ε * w_ε` in column `1` of `rs`. -/
def finalizeBranchFn : Unit × MemState → Unit × MemState :=
  runMemSteps
    [ loadMemToColFn 2 (fun _ : Unit => bwTS),
      doAoS (seriesCompFn 3 0 2 11 12),
      loadMemToColFn 4 (fun _ : Unit => bwD0Pow),
      doAoS (seriesMulFn 5 3 4 15),
      loadMemToColFn 6 (fun _ : Unit => bwWeight),
      doAoS (seriesMulFn 7 5 6 15),
      doAoS (runScanFn 3 1 1 7) ]

lemma memStep_finalizeBranch : MemStep finalizeBranchFn := by
  unfold finalizeBranchFn
  refine memStep_runMemSteps _ ?_
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MemStep.load 2 (P.const _ bwTS)
  · exact MemStep.aos (aos59_seriesComp 3 0 2 11 12).vp (aos59_seriesComp 3 0 2 11 12).k59
      (realizes_seriesComp 3 0 2 11 12)
  · exact MemStep.load 4 (P.const _ bwD0Pow)
  · exact MemStep.aos (aos59_seriesMul 5 3 4 15).vp (aos59_seriesMul 5 3 4 15).k59
      (realizes_seriesMul 5 3 4 15)
  · exact MemStep.load 6 (P.const _ bwWeight)
  · exact MemStep.aos (aos59_seriesMul 7 5 6 15).vp (aos59_seriesMul 7 5 6 15).k59
      (realizes_seriesMul 7 5 6 15)
  · exact MemStep.aos (aos59_runScan 3 1 1 7).vp (aos59_runScan 3 1 1 7).k59
      (Realizes.runScan 3 1 1 7)

/-- Exact algebraic agreement of `finalizeBranchFn`: updates column `1` (`totalJet`) by adding
`(col 0 ∘ mem[bwTS]) * mem[bwD0Pow] * mem[bwWeight]`! -/
theorem finalizeBranchFn_agrees {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hMlen : 3 * (K + 1) ≤ Mlen)
    (hcap : 3 * (K + 1) ≤ ctrlMemCap st.1) :
    let st' := (finalizeBranchFn ((), st)).2
    let fLift := ctxPoly ctx.1 ctx.2
    ValidMemState ctx (K + 1) B Mlen st' ∧
    evalColSeries fLift ctx 1 K st'.2.1 =
      seriesAdd (evalColSeries fLift ctx 1 K st.2.1)
        (seriesMul
          (seriesMul
            (seriesComp (evalColSeries fLift ctx 0 K st.2.1) (memSeriesTrunc ctx K bwTS st.2.2))
            (memSeriesTrunc ctx K bwD0Pow st.2.2))
          (memSeriesTrunc ctx K bwWeight st.2.2)) := by
  set fLift := ctxPoly ctx.1 ctx.2
  -- Step 1: load bwTS → col 2
  have h1 := loadMemToColFn_spec (col := 2) (slotFn := fun _ : Unit => bwTS) (x := ()) hv
    (by unfold numSlots; omega) (by change (0 + 1) * (K + 1) ≤ Mlen; omega)
    (by change (0 + 1) * (K + 1) ≤ ctrlMemCap st.1; omega)
  rcases hp1 : loadMemToColFn 2 (fun _ : Unit => bwTS) ((), st) with ⟨u1, st1⟩
  rw [hp1] at h1; dsimp only at h1
  obtain ⟨rfl, hv1, hmem1, hcol2_1, hne1⟩ := h1
  have hcol0_1 : evalColSeries fLift ctx 0 K st1.2.1 = evalColSeries fLift ctx 0 K st.2.1 :=
    hne1 0 (by unfold numSlots; omega) (by decide)
  have hcol1_1 : evalColSeries fLift ctx 1 K st1.2.1 = evalColSeries fLift ctx 1 K st.2.1 :=
    hne1 1 (by unfold numSlots; omega) (by decide)
  have hcap1 : ctrlMemCap st1.1 = ctrlMemCap st.1 := by
    have h1' := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => bwTS) ctx (K + 1) B Mlen st hv
    have hc6 : ctrlMemCap (setIRegCap 6 (fun _ => bwTS) st.1) = ctrlMemCap st.1 := by
      unfold ctrlMemCap setIRegCap
      rw [getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)]
    have h6 : getIReg (setIRegCap 6 (fun _ => bwTS) st.1) 6 = 0 := by
      unfold setIRegCap bwTS
      rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega)]
      simp
    have hc_ld := (loadSeriesAtFn_spec (col := 2) (off := 0) h1' (by unfold numSlots; omega)
      (by rw [h6]; omega) (by rw [h6, hc6]; omega)).2.2.1
    have : st1.1 = (loadSeriesAtFn 2 0 (setIRegCap 6 (fun _ => bwTS) st.1, st.2.1, st.2.2)).1 := by
      simpa [loadMemToColFn] using congrArg (fun p => p.2.1) hp1.symm
    rw [this]
    unfold ctrlMemCap
    rw [hc_ld 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
      hc_ld 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
      hc_ld 4 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide)]
    exact hc6
  -- Step 2: seriesCompFn 3 0 2 11 12
  rcases hp2 : seriesCompFn 3 0 2 11 12 (st1.1, st1.2.1) with ⟨c2, rs2⟩
  have h2_ag := seriesCompFn_agrees (dst := 3) (f := 0) (g := 2) (tmp := 11) (mulScratch := 12)
    hv1.1 (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega)
    (by unfold numSlots; omega) (by unfold numSlots; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hp2] at h2_ag
  have hv2 : ValidMemState ctx (K + 1) B Mlen (c2, rs2, st1.2.2) := by
    have := MemValidPres.ofAoS (aos59_seriesComp 3 0 2 11 12).vp (aos59_seriesComp 3 0 2 11 12).k59
      ctx (K + 1) B Mlen st1 hv1
    simpa [liftAoS, hp2] using this
  have hcap2 : ctrlMemCap c2 = ctrlMemCap st.1 := by
    have h59 := (aos59_seriesComp 3 0 2 11 12).k59 ctx (K + 1) B st1.1 st1.2.1 hv1.1
    rw [hp2] at h59
    have h4 : getIReg c2 4 = getIReg st1.1 4 :=
      h2_ag.2.2.1 4 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide)
    unfold ctrlMemCap at hcap1 ⊢
    rw [h59.1, h59.2, h4]; exact hcap1
  have hcol1_2 : evalColSeries fLift ctx 1 K rs2 = evalColSeries fLift ctx 1 K st.2.1 := by
    rw [← hcol1_1]; funext ⟨j, hj⟩
    simp only [evalColSeries]
    rw [h2_ag.2.1 1 (by unfold numSlots; omega) (by decide) (by decide) (by decide) j hj]
  have hcol3_2 : evalColSeries fLift ctx 3 K rs2 =
      seriesComp (evalColSeries fLift ctx 0 K st.2.1) (memSeriesTrunc ctx K bwTS st.2.2) := by
    rw [h2_ag.1, hcol0_1, hcol2_1]
  -- Step 3: load bwD0Pow → col 4
  have h3 := loadMemToColFn_spec (col := 4) (slotFn := fun _ : Unit => bwD0Pow) (x := ()) hv2
    (by unfold numSlots; omega) (by change (2 + 1) * (K + 1) ≤ Mlen; omega)
    (by rw [hcap2]; change (2 + 1) * (K + 1) ≤ ctrlMemCap st.1; omega)
  rcases hp3 : loadMemToColFn 4 (fun _ : Unit => bwD0Pow) ((), (c2, rs2, st1.2.2)) with ⟨u3, st3⟩
  rw [hp3] at h3; dsimp only at h3
  obtain ⟨rfl, hv3, hmem3, hcol4_3, hne3⟩ := h3
  have hcap3 : ctrlMemCap st3.1 = ctrlMemCap st.1 := by
    have h3' := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => bwD0Pow) ctx (K + 1) B Mlen (c2, rs2, st1.2.2) hv2
    have hc6 : ctrlMemCap (setIRegCap 6 (fun _ => bwD0Pow) c2) = ctrlMemCap c2 := by
      unfold ctrlMemCap setIRegCap
      rw [getIReg_set_ne hv2.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hv2.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hv2.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)]
    have h6 : getIReg (setIRegCap 6 (fun _ => bwD0Pow) c2) 6 = 2 := by
      unfold setIRegCap bwD0Pow
      rw [getIReg_set_eq hv2.1.1.2.2.2.1 (by unfold numIRegs; omega)]
      have hcap_ge : 2 ≤ ctrlMemCap c2 := by rw [hcap2]; omega
      exact Nat.min_eq_left hcap_ge
    have hc_ld := (loadSeriesAtFn_spec (col := 4) (off := 0) h3' (by unfold numSlots; omega)
      (by rw [h6]; omega) (by rw [h6, hc6, hcap2]; omega)).2.2.1
    have : st3.1 = (loadSeriesAtFn 4 0 (setIRegCap 6 (fun _ => bwD0Pow) c2, rs2, st1.2.2)).1 := by
      simpa [loadMemToColFn] using congrArg (fun p => p.2.1) hp3.symm
    rw [this]
    unfold ctrlMemCap
    rw [hc_ld 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
      hc_ld 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
      hc_ld 4 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide)]
    exact hc6.trans hcap2
  have hcol1_3 : evalColSeries fLift ctx 1 K st3.2.1 = evalColSeries fLift ctx 1 K st.2.1 := by
    rw [hne3 1 (by unfold numSlots; omega) (by decide), hcol1_2]
  have hcol3_3 : evalColSeries fLift ctx 3 K st3.2.1 =
      seriesComp (evalColSeries fLift ctx 0 K st.2.1) (memSeriesTrunc ctx K bwTS st.2.2) := by
    rw [hne3 3 (by unfold numSlots; omega) (by decide), hcol3_2]
  rw [hmem1] at hcol4_3
  -- Step 4: seriesMulFn 5 3 4 15
  rcases hp4 : seriesMulFn 5 3 4 15 (st3.1, st3.2.1) with ⟨c4, rs4⟩
  have h4_ag := seriesMulFn_agrees (dst := 5) (a := 3) (b := 4) (scratch := 15) hv3.1
    (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hp4] at h4_ag
  have hv4 : ValidMemState ctx (K + 1) B Mlen (c4, rs4, st3.2.2) := by
    have := MemValidPres.ofAoS (aos59_seriesMul 5 3 4 15).vp (aos59_seriesMul 5 3 4 15).k59
      ctx (K + 1) B Mlen st3 hv3
    simpa [liftAoS, hp4] using this
  have hcap4 : ctrlMemCap c4 = ctrlMemCap st.1 := by
    have h59 := (aos59_seriesMul 5 3 4 15).k59 ctx (K + 1) B st3.1 st3.2.1 hv3.1
    rw [hp4] at h59
    have h4l : getIReg c4 4 = getIReg st3.1 4 := by
      have h := seriesMulFn_getIReg_ne (dst := 5) (a := 3) (b := 4) (scratch := 15) hv3.1 (k := 4)
        (by unfold numIRegs; omega) (by decide) (by decide)
      rwa [hp4] at h
    unfold ctrlMemCap at hcap3 ⊢
    rw [h59.1, h59.2, h4l]; exact hcap3
  have hcol1_4 : evalColSeries fLift ctx 1 K rs4 = evalColSeries fLift ctx 1 K st.2.1 := by
    rw [← hcol1_3]; funext ⟨j, hj⟩
    simp only [evalColSeries]
    rw [h4_ag.2 1 (by unfold numSlots; omega) (by decide) (by decide) j hj]
  have hcol5_4 : evalColSeries fLift ctx 5 K rs4 =
      seriesMul (seriesComp (evalColSeries fLift ctx 0 K st.2.1) (memSeriesTrunc ctx K bwTS st.2.2))
        (memSeriesTrunc ctx K bwD0Pow st.2.2) := by
    rw [h4_ag.1, hcol3_3, hcol4_3]
  -- Step 5: load bwWeight → col 6
  have h5 := loadMemToColFn_spec (col := 6) (slotFn := fun _ : Unit => bwWeight) (x := ()) hv4
    (by unfold numSlots; omega) (by change (1 + 1) * (K + 1) ≤ Mlen; omega)
    (by rw [hcap4]; change (1 + 1) * (K + 1) ≤ ctrlMemCap st.1; omega)
  rcases hp5 : loadMemToColFn 6 (fun _ : Unit => bwWeight) ((), (c4, rs4, st3.2.2)) with ⟨u5, st5⟩
  rw [hp5] at h5; dsimp only at h5
  obtain ⟨rfl, hv5, hmem5, hcol6_5, hne5⟩ := h5
  rw [hmem3, hmem1] at hcol6_5
  have hcol1_5 : evalColSeries fLift ctx 1 K st5.2.1 = evalColSeries fLift ctx 1 K st.2.1 := by
    rw [hne5 1 (by unfold numSlots; omega) (by decide), hcol1_4]
  have hcol5_5 : evalColSeries fLift ctx 5 K st5.2.1 =
      seriesMul (seriesComp (evalColSeries fLift ctx 0 K st.2.1) (memSeriesTrunc ctx K bwTS st.2.2))
        (memSeriesTrunc ctx K bwD0Pow st.2.2) := by
    rw [hne5 5 (by unfold numSlots; omega) (by decide), hcol5_4]
  -- Step 6: seriesMulFn 7 5 6 15
  rcases hp6 : seriesMulFn 7 5 6 15 (st5.1, st5.2.1) with ⟨c6, rs6⟩
  have h6_ag := seriesMulFn_agrees (dst := 7) (a := 5) (b := 6) (scratch := 15) hv5.1
    (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hp6] at h6_ag
  have hv6 : ValidMemState ctx (K + 1) B Mlen (c6, rs6, st5.2.2) := by
    have := MemValidPres.ofAoS (aos59_seriesMul 7 5 6 15).vp (aos59_seriesMul 7 5 6 15).k59
      ctx (K + 1) B Mlen st5 hv5
    simpa [liftAoS, hp6] using this
  have hcol1_6 : evalColSeries fLift ctx 1 K rs6 = evalColSeries fLift ctx 1 K st.2.1 := by
    rw [← hcol1_5]; funext ⟨j, hj⟩
    simp only [evalColSeries]
    rw [h6_ag.2 1 (by unfold numSlots; omega) (by decide) (by decide) j hj]
  have hcol7_6 : evalColSeries fLift ctx 7 K rs6 =
      seriesMul
        (seriesMul (seriesComp (evalColSeries fLift ctx 0 K st.2.1) (memSeriesTrunc ctx K bwTS st.2.2))
          (memSeriesTrunc ctx K bwD0Pow st.2.2))
        (memSeriesTrunc ctx K bwWeight st.2.2) := by
    rw [h6_ag.1, hcol5_5, hcol6_5]
  -- Step 7: runScanFn 3 1 1 7 (col 1 += col 7)
  rcases hp7 : runScanFn 3 1 1 7 (c6, rs6) with ⟨c7, rs7⟩
  have hv7 : ValidMemState ctx (K + 1) B Mlen (c7, rs7, st5.2.2) := by
    have := MemValidPres.ofAoS (aos59_runScan 3 1 1 7).vp (aos59_runScan 3 1 1 7).k59
      ctx (K + 1) B Mlen (c6, rs6, st5.2.2) hv6
    simpa [liftAoS, hp7] using this
  have hcol1_7 : evalColSeries fLift ctx 1 K rs7 =
      seriesAdd (evalColSeries fLift ctx 1 K rs6) (evalColSeries fLift ctx 7 K rs6) := by
    have h := evalColSeries_runScan_add hv6.1 (a := 1) (b := 1) (c := 7) (by unfold numSlots; omega)
    rw [hp7] at h; exact h
  have hfin_eq : (finalizeBranchFn ((), st)).2 = (c7, rs7, st5.2.2) := by
    unfold finalizeBranchFn
    simp only [runMemSteps_cons, runMemSteps_nil, doAoS, liftAoS, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
  rw [hfin_eq]
  refine ⟨hv7, ?_⟩
  rw [hcol1_7, hcol1_6, hcol7_6]

/-- For a valid canonical `RingElem` over `ctx = (p, fRem)` with `0 < p` and `fRem.length = m`,
`evalElem (ctxPoly p fRem) a = 0 ↔ a.any (· ≠ 0) = false`! -/
theorem evalElem_eq_zero_iff_any_ne_zero {p : ℕ} [Fact p.Prime] {fRem a : RingElem}
    (hv : ValidElem (p, fRem) a) :
    evalElem (ctxPoly p fRem) a = 0 ↔ a.any (fun c => decide (c ≠ 0)) = false := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  set f := ctxPoly p fRem
  have hmon : f.Monic := ctxPoly_monic p fRem
  have hdeg : f.natDegree = fRem.length := ctxPoly_natDegree fRem
  have hpoly_deg : (evalPoly p a).degree < f.degree := by
    by_cases h0 : evalPoly p a = 0
    · rw [h0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _ |> fun h => lt_of_lt_of_le h (by rw [Polynomial.degree_eq_natDegree hmon.ne_zero]; exact le_rfl)
    · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hmon.ne_zero]
      have hlt : (evalPoly p a).natDegree < fRem.length := by
        rw [← hv.1]
        refine Polynomial.natDegree_lt_iff_degree_lt h0 |>.mpr ?_
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro n hn
        rw [coeff_evalPoly, dif_neg (by omega)]
      exact_mod_cast (by rw [hdeg]; exact hlt)
  have hmod : AdjoinRoot.modByMonicHom hmon (evalElem f a) = evalPoly p a := by
    unfold evalElem
    rw [AdjoinRoot.modByMonicHom_mk]
    exact Polynomial.modByMonic_eq_self_iff hmon |>.mpr hpoly_deg
  constructor
  · intro he0
    have hp0 : evalPoly p a = 0 := by rw [← hmod, he0, map_zero]
    rw [List.any_eq_false]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hcoeff : (evalPoly p a).coeff i = 0 := by rw [hp0, Polynomial.coeff_zero]
    rw [coeff_evalPoly, dif_pos hi] at hcoeff
    have hlt : a[i] < p := hv.2 a[i] (List.getElem_mem hi)
    have hval : ((a[i] : ZMod p).val) = a[i] := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have ha0 : a[i] = 0 := by rw [← hval, hcoeff, ZMod.val_zero]
    simp [ha0]
  · intro hany
    rw [List.any_eq_false] at hany
    have hall0 : ∀ c ∈ a, c = 0 := fun c hc => by
      have := hany c hc; simpa using this
    have hp0 : evalPoly p a = 0 := by
      ext k
      rw [Polynomial.coeff_zero, coeff_evalPoly]
      split_ifs with hk
      · rw [hall0 a[k] (List.getElem_mem hk), Nat.cast_zero]
      · rfl
    unfold evalElem; rw [hp0, map_zero]

/-- Evaluate column `1` of `rs` at `1` (`hornerEvalFn 1 2 3` with `sreg 2 := rOne`) and return
`decide (evalAtOne ≠ 0)`! -/
def evalAtOneNeZeroFn (st : Ctrl × List Row) : Bool :=
  let c1 := ArrayScanVM.oneSRegFn 2 st.1
  let st' := hornerEvalFn 1 2 3 (c1, st.2)
  (getSReg st'.1 3).any (fun x => decide (x ≠ 0))

theorem evalAtOneNeZeroFn_agrees {p K B : ℕ} [Fact p.Prime] {fRem : RingElem}
    {c : Ctrl} {rs : List Row}
    (hv : ValidState (p, fRem) (K + 1) B c rs) (hm : 0 < fRem.length) :
    evalAtOneNeZeroFn (c, rs) =
      decide (hornerEval (evalColSeries (ctxPoly p fRem) (p, fRem) 1 K rs) 1 ≠ 0) := by
  have hv1 : ValidState (p, fRem) (K + 1) B (ArrayScanVM.oneSRegFn 2 c) rs :=
    ArrayScanVM.validPres_oneSReg 2 (p, fRem) (K + 1) B c rs hv
  rcases hst' : hornerEvalFn 1 2 3 (ArrayScanVM.oneSRegFn 2 c, rs) with ⟨c', rs'⟩
  have hvp' : ValidState (p, fRem) (K + 1) B c' rs' := by
    have := validPres_hornerEval 1 2 3 (p, fRem) (K + 1) B (ArrayScanVM.oneSRegFn 2 c) rs hv1
    rwa [hst'] at this
  have hag := (hornerEvalFn_agrees (src := 1) (lamReg := 2) (outReg := 3) hv1
    (by unfold numSRegs; omega) (by unfold numSRegs; omega) (by decide)).1
  rw [hst'] at hag
  have h1_one : evalElem (ctxPoly p fRem) (getSReg (ArrayScanVM.oneSRegFn 2 c) 2) = 1 := by
    have h2l : 2 < c.2.2.length := by rw [hv.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
    rw [ArrayScanVM.oneSRegFn, getSReg_setSReg_same h2l, hv.1.1, modSafe_eq hv.1.2.1.1]
    exact evalElem_rOne (ctxPoly p fRem) hm
  rw [h1_one] at hag
  have hval_v : ValidElem (p, fRem) (getSReg c' 3) := getSReg_valid hvp'.1 3
  have hiff := evalElem_eq_zero_iff_any_ne_zero hval_v
  unfold evalAtOneNeZeroFn
  dsimp only
  rw [hst']
  rw [← hag]
  cases h : (getSReg c' 3).any (fun x => decide (x ≠ 0))
  · have h0 : evalElem (ctxPoly p fRem) (getSReg c' 3) = 0 := hiff.mpr h
    simp [h0]
  · have hne : evalElem (ctxPoly p fRem) (getSReg c' 3) ≠ 0 := by
      intro hz; have := hiff.mp hz; rw [h] at this; exact Bool.noConfusion this
    simp [hne]

/-- Space-bounded `StackVM.Machine` realizing `evalAtOneNeZeroFn` in `O((L+1) * poly(D_unit))` steps
and `O(arrayWidthBound + max s u + poly(D_unit))` space! -/
theorem evalAtOneNeZeroFn_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ (ctx : RingCtx) (L B : ℕ) (c : Ctrl) (rs : List Row) (s u : Word),
        ValidState ctx L B c rs →
        SpaceRuns M
          (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
          (io ((encode (evalAtOneNeZeroFn (c, rs))).bits ++ s) u)
          (C * (L + 1) * (D_unit ctx B + 2) ^ k)
          (arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B + 2) ^ k) := by
  have hhorner : Realizes (hornerEvalFn 1 2 3 ∘ (fun st => (ArrayScanVM.oneSRegFn 2 st.1, st.2))) 1 :=
    Realizes.compR (realizes_hornerEval 1 2 3) (ArrayScanVM.realizes_oneSReg 2)
      (ArrayScanVM.validPres_oneSReg 2) (by omega) le_rfl
  obtain ⟨M_h, C_h, k_h, hMh⟩ := hhorner
  have hP_bool : P (fun c : Ctrl => encode c) (fun c => (getSReg c 3).any (fun x => decide (x ≠ 0))) := by
    have hsr : P (fun c : Ctrl => encode c) (fun c => getSReg c 3) := P_getSReg (P.input _) 3
    have hmap : P (fun c : Ctrl => encode c) (fun c => (getSReg c 3).map (fun x => !(decide (x = 0)))) :=
      hsr.map (fun {_ _ _} _ x _ hx => (hx.eq (P.const _ 0)).bnot)
    have hfold := hmap.foldl_of_step (P.const _ false) (f := fun _ a b => a || b)
      (fun {_ _ _} _ _ _ _ ha hb => ha.bor hb)
      ⟨1, fun c _ _ => by
        have hf : (encode false).width = 1 := rfl
        have ht : (encode true).width = 2 := rfl
        cases List.foldl (fun a b => a || b) false _
        · simp only [pow_one, hf]; omega
        · simp only [pow_one, ht]; omega⟩
    refine hfold.congr fun c => ?_
    suffices ∀ l : List Bool, l.foldl (fun a b => a || b) false = l.any id by
      simpa [List.any_map] using this ((getSReg c 3).map fun x => !(decide (x = 0)))
    intro l
    induction l with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldl_cons, Bool.false_or, List.any_cons, id_eq]
      cases b
      · exact ih
      · clear ih
        induction bs with
        | nil => rfl
        | cons _ _ ih2 => simpa [List.foldl_cons] using ih2
  obtain ⟨M_b, k_b, hMb⟩ := P_spaceRuns_tight hP_bool
  let kMax := max k_h k_b
  refine ⟨M_h.seq (M_b.seq (stash.seq (discardArrayMachine.seq restore))),
    C_h + 50, kMax + 4, fun ctx L B c rs s u hv => ?_⟩
  rcases hst' : (hornerEvalFn 1 2 3 ∘ (fun st => (ArrayScanVM.oneSRegFn 2 st.1, st.2))) (c, rs) with ⟨c', rs'⟩
  have hv' : ValidState ctx L B c' rs' := by
    have := (validPres_hornerEval 1 2 3).compR (ArrayScanVM.validPres_oneSReg 2) ctx L B c rs hv
    rwa [hst'] at this
  set ans : Bool := evalAtOneNeZeroFn (c, rs)
  have hans_eq : (getSReg c' 3).any (fun x => decide (x ≠ 0)) = ans := by
    dsimp only [ans, evalAtOneNeZeroFn]
    have : hornerEvalFn 1 2 3 (ArrayScanVM.oneSRegFn 2 c, rs) = (c', rs') := hst'
    rw [this]
  have h1 := hMh ctx L B c rs s u hv
  rw [hst'] at h1
  have h2 := hMb c' (arrayBits (rs'.map encode) ++ s) u
  rw [hans_eq] at h2
  have h3 := stash_space (encode ans) (arrayBits (rs'.map encode) ++ s) u
  have h4 := discardArray_space (rs'.map encode) s ((encode ans).bits ++ u) (rowWidthBound ctx)
    (fun t ht => by
      rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht
      exact width_encode_row_le (hv'.2.2 r hr))
  have h5 := restore_space (encode ans) s u
  have hseq := seq_space h1 (seq_space h2 (seq_space h3 (seq_space h4 h5)))
  have hD_pos : 1 ≤ D_unit ctx B + 2 := by omega
  have hcw : (encode c').width ≤ D_unit ctx B := (width_encode_ctrl_le hv'.1).trans (by unfold D_unit; omega)
  have hrw : rowWidthBound ctx ≤ D_unit ctx B := by unfold D_unit; omega
  have hlen_rs' : (rs'.map encode).length = L := by rw [List.length_map, hv'.2.1]
  have harray_w : (arrayBits (rs'.map encode)).length ≤ arrayWidthBound ctx L := by
    have h := arrayBits_length_le (rs'.map encode) (rowWidthBound ctx) (fun t ht => by
      rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht
      exact width_encode_row_le (hv'.2.2 r hr))
    rw [hlen_rs'] at h; exact h
  have hans_w : (encode ans).width ≤ 2 := by cases ans <;> decide
  have hDk_h : D_unit ctx B ^ k_h ≤ (D_unit ctx B + 2) ^ (kMax + 4) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right hD_pos (by dsimp only [kMax]; omega))
  have hDk_b : ((encode c').width + 2) ^ k_b ≤ (D_unit ctx B + 2) ^ (kMax + 4) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right hD_pos (by dsimp only [kMax]; omega))
  have hD1 : D_unit ctx B + 2 ≤ (D_unit ctx B + 2) ^ (kMax + 4) :=
    Nat.le_self_pow (by omega) _
  have hD_ge1 : 1 ≤ (D_unit ctx B + 2) ^ (kMax + 4) := Nat.one_le_pow _ _ hD_pos
  have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
  refine hseq.mono ?_ ?_
  · dsimp only
    rw [hlen_rs']
    have ha : C_h * (L + 1) ^ 1 * D_unit ctx B ^ k_h ≤ C_h * (L + 1) * (D_unit ctx B + 2) ^ (kMax + 4) := by
      rw [pow_one]; exact Nat.mul_le_mul_left _ hDk_h
    have hb : ((encode c').width + 2) ^ k_b ≤ (L + 1) * (D_unit ctx B + 2) ^ (kMax + 4) :=
      hDk_b.trans (Nat.le_mul_of_pos_left _ hL1)
    have hc : L * (6 * rowWidthBound ctx + 5) + 2 ≤ 10 * (L + 1) * (D_unit ctx B + 2) ^ (kMax + 4) := by
      have h1' : 6 * rowWidthBound ctx + 5 ≤ 6 * (D_unit ctx B + 2) := by omega
      have h2' : L * (6 * rowWidthBound ctx + 5) ≤ (L + 1) * (6 * (D_unit ctx B + 2) ^ (kMax + 4)) :=
        Nat.mul_le_mul (Nat.le_succ L) (h1'.trans (Nat.mul_le_mul_left 6 hD1))
      have h3' : 2 ≤ (L + 1) * (4 * (D_unit ctx B + 2) ^ (kMax + 4)) := by
        have := Nat.mul_le_mul hL1 (Nat.mul_le_mul_left 4 hD_ge1); omega
      have h4' : 10 * (L + 1) * (D_unit ctx B + 2) ^ (kMax + 4) =
          (L + 1) * (6 * (D_unit ctx B + 2) ^ (kMax + 4)) + (L + 1) * (4 * (D_unit ctx B + 2) ^ (kMax + 4)) := by ring
      omega
    have he : 6 * (encode ans).width + 3 + (6 * (encode ans).width + 3) ≤ 39 * (L + 1) * (D_unit ctx B + 2) ^ (kMax + 4) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 39 hL1) hD_ge1; omega
    have htot : (C_h + 50) * (L + 1) * (D_unit ctx B + 2) ^ (kMax + 4) =
        C_h * (L + 1) * (D_unit ctx B + 2) ^ (kMax + 4) +
        (L + 1) * (D_unit ctx B + 2) ^ (kMax + 4) +
        10 * (L + 1) * (D_unit ctx B + 2) ^ (kMax + 4) +
        39 * (L + 1) * (D_unit ctx B + 2) ^ (kMax + 4) := by ring
    omega
  · dsimp only
    rw [hlen_rs']
    simp only [List.length_append, Tree.bits_length]
    have h4w : L * (2 * rowWidthBound ctx + 1) + 1 = arrayWidthBound ctx L := rfl
    rw [h4w]
    have hsplit : (C_h + 50) * (D_unit ctx B + 2) ^ (kMax + 4) =
        C_h * (D_unit ctx B + 2) ^ (kMax + 4) + 50 * (D_unit ctx B + 2) ^ (kMax + 4) := by ring
    have hCh : C_h * D_unit ctx B ^ k_h ≤ C_h * (D_unit ctx B + 2) ^ (kMax + 4) :=
      Nat.mul_le_mul_left _ hDk_h
    have h40 : 2 * ((encode c').width + 2) ^ k_b + 2 * (encode c').width + 12 * rowWidthBound ctx + 40 ≤
        50 * (D_unit ctx B + 2) ^ (kMax + 4) := by omega
    omega

end FinalizeBranch

end Sqrt12.OuterQueryHelpers
