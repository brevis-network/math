import Sqrt12.OuterFieldBridge
import Sqrt12.DenomMemoVM
import Sqrt12.ChartLiftVM
import ECSolve.FamilyBitsInput
import Mathlib.Tactic

/-!
# Outer VM Combinator Kit & Branch Scalar Preparation (`OuterVMKit`)

Provides the modular `StackVM` / `TwoZoneDSL` infrastructure shared by `OuterBranchVM`,
`OuterNodeEvalVM`, `OuterQueryVM`, and `OuterMachine`:

1. **Linear-Time/Space Array Allocation & Deallocation (`allocArrayMachine`, `discardArrayMachine`):**
   - `allocArrayMachine`: transforms `io ((encode (L, elem)).bits ++ s) u` into
     `io (arrayBits (List.replicate L elem) ++ s) u` in `O((L + 1) * (L.size + elem.width + 2)^k)` time
     and `O(L * (2 * elem.width + 1) + max s.length u.length + (L.size + elem.width + 2)^k)` space.
   - `discardArrayMachine`: transforms `io (arrayBits ts ++ s) u` into `io s u` in
     `O(ts.length * D)` time and `O(ts.length * D + max s.length u.length)` space.
2. **Unified `(smallCtrl, MemState)` Combinators (`smallMemStore`, `withSmall_PT`, `withSmall_AoS`,
   `withSmall_Mem`, `withSmall_ctrlWhile`, `withSmall_ctrlIf`):**
   - Composes `BinaryPT.P` transitions on `(smallCtrl, ctrl)`, `ArrayScanVM` operations on `(ctrl, rs)`,
     and `DenomMemoMem` / `DenomMemoVM` operations on `(ctrl, rs, mem)` without ever copying `rs` or `mem`.
3. **Initial `Ctrl` / `Row` Constructors (`mkInitCtrl`, `mkZeroRow`):**
   - Certified `BinaryPT.P` builders satisfying `ValidCtrl`, `ValidRow`, `ValidState`, and `ValidMemState`.
4. **Branch Scalar Preparation (`BranchScalarInput`, `P_branchScalarInput`, `branchScalarInput_agrees`):**
   - Computes all branch-level finite-field scalars over `ctx = (p, fRemOfPres V.presentation)`
     for `(D : BigInput, εIdx : ℕ)` in `BinaryPT.P` on `X_big`, with width `≤ overhead C n`
     and exact agreement with `OuterFieldBridge.bigSphereFamily` and `bigSphereBases`.
-/

namespace Sqrt12.OuterVMKit

open Finset BigOperators Polynomial
open ECSolve ECSolve.Primary ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open ECIdentity ECIdentity.Rate
open SqrtTwelveRate
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.ArrayScanVM
open Sqrt12.DenomMemoVM
open Sqrt12.ChartSeedLinear Sqrt12.CurveSetupPT Sqrt12.BranchPrepPT Sqrt12.CurveNetBridge
open Sqrt12.ExplicitDenom
open Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterPrepPT Sqrt12.OuterGroupPT
open Sqrt12.OuterNodeBuildPT Sqrt12.OuterFieldBridge
open scoped ECSolve.Columns.Bits

/-! ## Section 1: Linear-Time/Space Array Allocation & Deallocation -/

section ArrayAllocDiscard

/-- Machine that discards `arrayBits ts` from `main` in linear time and linear space. -/
def discardArrayMachine : StackVM.Machine :=
  iterLoop discard

lemma arrayBits_length_le (ts : List Tree) (D : ℕ) (hD : ∀ t ∈ ts, t.width ≤ D) :
    (arrayBits ts).length ≤ ts.length * (2 * D + 1) + 1 := by
  induction ts with
  | nil => simp [arrayBits]
  | cons t ts ih =>
    simp only [arrayBits, List.length_cons, List.length_append, Tree.bits_length]
    have ht : t.width ≤ D := hD t List.mem_cons_self
    have hts : (arrayBits ts).length ≤ ts.length * (2 * D + 1) + 1 :=
      ih fun x hx => hD x (List.mem_cons_of_mem _ hx)
    have hmul : (ts.length + 1) * (2 * D + 1) = ts.length * (2 * D + 1) + (2 * D + 1) := by ring
    omega

theorem discardArray_space (ts : List Tree) (s u : Word) (D : ℕ) (hD : ∀ t ∈ ts, t.width ≤ D) :
    SpaceRuns discardArrayMachine
      (io (arrayBits ts ++ s) u)
      (io s u)
      (ts.length * (6 * D + 5) + 2)
      (max (ts.length * (2 * D + 1) + 1 + s.length) u.length + 12 * D + 8) := by
  let W : ℕ := max (ts.length * (2 * D + 1) + 1 + s.length) u.length + 12 * D + 7
  let b : ℕ → Bool := fun k => decide (k < ts.length)
  let w : ℕ → Word := fun k =>
    if h : k < ts.length then ts[k].bits ++ (arrayBits (ts.drop (k + 1)) ++ s) else s
  have hbw : ∀ k ≤ ts.length, b k :: w k = arrayBits (ts.drop k) ++ s := fun k hk => by
    by_cases hlt : k < ts.length
    · have hdrop : ts.drop k = ts[k] :: ts.drop (k + 1) := List.drop_eq_getElem_cons hlt
      simp only [b, w, hlt, decide_true, ↓reduceDIte, hdrop, arrayBits_cons, List.cons_append, List.append_assoc]
    · have heq : k = ts.length := by omega
      subst heq
      simp only [b, w, lt_irrefl, decide_false, ↓reduceDIte, List.drop_length, arrayBits_nil, List.singleton_append]
  have hloop : SpaceRuns (iterLoop discard)
      (io (b 0 :: w 0) u) (io (w ts.length) u)
      (ts.length * ((6 * D + 3) + 2) + 2) (W + 1) := by
    refine iterLoop_space discard b w (fun _ => u) ts.length (6 * D + 3) W ?_ ?_ ?_ ?_
    · intro k hk; simp [b, hk]
    · intro k hk
      have htk : ts[k].width ≤ D := hD _ (List.getElem_mem hk)
      have hrem_le : (arrayBits (ts.drop (k + 1))).length ≤ (ts.length - (k + 1)) * (2 * D + 1) + 1 := by
        have h1 := arrayBits_length_le (ts.drop (k + 1)) D (fun x hx => hD x (List.mem_of_mem_drop hx))
        simpa [List.length_drop] using h1
      have hdisc := discard_space ts[k] (arrayBits (ts.drop (k + 1)) ++ s) u
      have hwk : w k = ts[k].bits ++ (arrayBits (ts.drop (k + 1)) ++ s) := by simp [w, hk]
      have hbw1 : b (k + 1) :: w (k + 1) = arrayBits (ts.drop (k + 1)) ++ s := hbw (k + 1) hk
      rw [hwk, hbw1]
      refine hdisc.mono (by omega) ?_
      have hlen_sub : (ts.length - (k + 1)) * (2 * D + 1) + (2 * D + 1) ≤ ts.length * (2 * D + 1) := by
        have h1 : (ts.length - (k + 1) + 1) * (2 * D + 1) ≤ ts.length * (2 * D + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (ts.length - (k + 1) + 1) * (2 * D + 1) =
            (ts.length - (k + 1)) * (2 * D + 1) + (2 * D + 1) := by ring
        omega
      rw [List.length_append]; dsimp only [W]; omega
    · simp [b]
    · simp only [w, lt_irrefl, ↓reduceDIte, width_io_two]; dsimp only [W]; omega
  have hst0 : b 0 :: w 0 = arrayBits ts ++ s := by simpa using hbw 0 (Nat.zero_le _)
  have hstN : w ts.length = s := by simp [w]
  rw [hst0, hstN] at hloop
  exact hloop.mono le_rfl (by dsimp only [W]; omega)

private theorem P_decNat : P (fun k : ℕ => encode k) (fun k => k - 1) :=
  (P.input _).nsub (P.const _ 1)

private theorem P_allocCond : P (fun p : ℕ × Tree => encode p) (fun p => (decide (0 < p.1), p)) :=
  ((P.const _ 0).nlt (P.input _).fst).pair (P.input _)

private noncomputable def decNatM : StackVM.Machine :=
  Classical.choose (P_spaceRuns_tight (X := fun k : ℕ => encode k) (f := fun k => k - 1) P_decNat)

private noncomputable def decNatK : ℕ :=
  Classical.choose (Classical.choose_spec
    (P_spaceRuns_tight (X := fun k : ℕ => encode k) (f := fun k => k - 1) P_decNat))

private theorem decNatM_space (k : ℕ) (s u : Word) :
    SpaceRuns decNatM
      (io ((encode k).bits ++ s) u)
      (io ((encode (k - 1)).bits ++ s) u)
      (((encode k).width + 2) ^ decNatK)
      (max (2 * (encode k).width + s.length) u.length + 2 * ((encode k).width + 2) ^ decNatK) :=
  Classical.choose_spec (Classical.choose_spec
    (P_spaceRuns_tight (X := fun k : ℕ => encode k) (f := fun k => k - 1) P_decNat)) k s u

private noncomputable def allocCondM : StackVM.Machine :=
  Classical.choose (P_spaceRuns_tight (X := fun p : ℕ × Tree => encode p)
    (f := fun p => (decide (0 < p.1), p)) P_allocCond)

private noncomputable def allocCondK : ℕ :=
  Classical.choose (Classical.choose_spec (P_spaceRuns_tight (X := fun p : ℕ × Tree => encode p)
    (f := fun p => (decide (0 < p.1), p)) P_allocCond))

private theorem allocCondM_space (p : ℕ × Tree) (s u : Word) :
    SpaceRuns allocCondM
      (io ((encode p).bits ++ s) u)
      (io ((encode (decide (0 < p.1), p)).bits ++ s) u)
      (((encode p).width + 2) ^ allocCondK)
      (max (2 * (encode p).width + s.length) u.length + 2 * ((encode p).width + 2) ^ allocCondK) :=
  Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight (X := fun p : ℕ × Tree => encode p)
    (f := fun p => (decide (0 < p.1), p)) P_allocCond)) p s u

/-- Machine that transforms `io ((encode (L, elem)).bits ++ s) u` into
`io (arrayBits (List.replicate L elem) ++ s) u` in linear time in `L` and linear space in `L * elem.width`! -/
noncomputable def allocArrayMachine : StackVM.Machine :=
  let initAcc : StackVM.Machine := stash.seq ((pushMainBit false).seq restore)
  let body : StackVM.Machine :=
    unpairTag.seq (decNatM.seq (stash.seq (duplicate.seq
      ((pushMainBit true).seq (restore.seq (restore.seq pairTag))))))
  initAcc.seq ((ctrlWhile allocCondM body).seq discard)

theorem allocArray_space :
    ∃ C k : ℕ,
      ∀ (L : ℕ) (elem : Tree) (s u : Word),
        SpaceRuns allocArrayMachine
          (io ((encode (L, elem)).bits ++ s) u)
          (io (arrayBits (List.replicate L elem) ++ s) u)
          (C * (L + 1) * (L.size + elem.width + 2) ^ k)
          (L * (2 * elem.width + 1) + 1 + max s.length u.length + C * (L.size + elem.width + 2) ^ k) := by
  let kMax : ℕ := max decNatK (max allocCondK 1)
  refine ⟨100 * 4 ^ kMax, kMax + 1, fun L elem s u => ?_⟩
  let D : ℕ := L.size + elem.width + 2
  have hD2 : 2 ≤ D := by dsimp only [D]; omega
  have h4k : 1 ≤ 4 ^ kMax := Nat.one_le_pow _ _ (by decide)
  have hDpow : D ≤ D ^ (kMax + 1) := Nat.le_self_pow (by omega) D
  have hpow_le : ∀ a ≤ kMax, ∀ w ≤ D + 3, (w + 2) ^ a ≤ 4 ^ kMax * D ^ (kMax + 1) := by
    intro a ha w hw
    have hw_le : w + 2 ≤ 4 * D := by dsimp only [D]; omega
    calc (w + 2) ^ a
        ≤ (4 * D) ^ a := Nat.pow_le_pow_left hw_le a
      _ = 4 ^ a * D ^ a := mul_pow 4 D a
      _ ≤ 4 ^ kMax * D ^ (kMax + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha)
            (Nat.pow_le_pow_right (by omega) (by omega))
  let B0 : ℕ := 4 ^ kMax * D ^ (kMax + 1)
  have hD_le_B0 : D ≤ B0 := by
    have : 1 * D ≤ 4 ^ kMax * D ^ (kMax + 1) := Nat.mul_le_mul h4k hDpow
    simpa using this
  let W_big : ℕ := L * (2 * elem.width + 1) + 1 + max s.length u.length + 50 * B0
  -- Width bounds for any `(k, elem)` with `k ≤ L`:
  have hw_nat : ∀ k ≤ L, (encode k).width ≤ L.size + 1 := fun k hk => by
    rw [width_encode_nat]; exact Nat.succ_le_succ (Nat.size_le_size hk)
  have hw_pair : ∀ k ≤ L, (encode (k, elem)).width ≤ D := fun k hk => by
    have h1 := hw_nat k hk
    change (encode k).width + elem.width + 1 ≤ L.size + elem.width + 2
    omega
  -- Step 1: `initAcc` (`stash; pushMainBit false; restore`)
  have hInit : SpaceRuns (stash.seq ((pushMainBit false).seq restore))
      (io ((encode (L, elem)).bits ++ s) u)
      (io ((encode (L, elem)).bits ++ (arrayBits (List.replicate 0 elem) ++ s)) u)
      (12 * D + 7) W_big := by
    have hpL := hw_pair L le_rfl
    have h1 := stash_space (encode (L, elem)) s u
    have h2 := pushMainBit_space false s ((encode (L, elem)).bits ++ u)
    have h3 := restore_space (encode (L, elem)) (false :: s) u
    have hseq := seq_space h1 (seq_space h2 h3)
    simpa only [List.replicate_zero, arrayBits_nil, List.singleton_append] using
      hseq.mono (by omega) (by
        simp only [width_io_two, List.length_cons, List.length_append, Tree.bits_length]
        dsimp only [W_big]; omega)
  -- Step 2: `ctrlWhile allocCondM body`
  let body : StackVM.Machine :=
    unpairTag.seq (decNatM.seq (stash.seq (duplicate.seq
      ((pushMainBit true).seq (restore.seq (restore.seq pairTag))))))
  let cs : ℕ → ℕ × Tree := fun j => (L - j, elem)
  let rests : ℕ → Word := fun j => arrayBits (List.replicate j elem) ++ s
  have hrest_len : ∀ j ≤ L, (rests j).length ≤ L * (2 * elem.width + 1) + 1 + s.length := fun j hj => by
    dsimp only [rests]
    rw [List.length_append]
    have h1 := arrayBits_length_le (List.replicate j elem) elem.width (fun _ ht => by
      rw [List.mem_replicate] at ht; rw [ht.2])
    rw [List.length_replicate] at h1
    have h2 : j * (2 * elem.width + 1) ≤ L * (2 * elem.width + 1) := Nat.mul_le_mul_right _ hj
    omega
  have hCond_runs : ∀ j ≤ L,
      SpaceRuns allocCondM
        (io ((encode (cs j)).bits ++ rests j) u)
        (io ((encode (decide (0 < (cs j).1), cs j)).bits ++ rests j) u)
        B0 W_big := fun j hj => by
    have h1 := allocCondM_space (cs j) (rests j) u
    have hp : (encode (cs j)).width ≤ D := hw_pair (L - j) (Nat.sub_le L j)
    have hpow := hpow_le allocCondK ((le_max_left _ _).trans (le_max_right _ _)) (encode (cs j)).width (by omega)
    have hrl := hrest_len j hj
    refine h1.mono hpow ?_
    dsimp only [W_big]; omega
  have hBody_runs : ∀ j < L,
      SpaceRuns body
        (io ((encode (cs j)).bits ++ rests j) u)
        (io ((encode (cs (j + 1))).bits ++ rests (j + 1)) u)
        (30 * B0) W_big := fun j hj => by
    have hsub : L - j - 1 = L - (j + 1) := by omega
    have hnk1 : (encode (L - j)).width ≤ L.size + 1 := hw_nat (L - j) (Nat.sub_le L j)
    have hnk2 : (encode (L - (j + 1))).width ≤ L.size + 1 := hw_nat (L - (j + 1)) (Nat.sub_le L (j + 1))
    have hdec_pow : ((encode (L - j)).width + 2) ^ decNatK ≤ B0 :=
      hpow_le decNatK (le_max_left _ _) (encode (L - j)).width (by dsimp only [D]; omega)
    have hrl := hrest_len j hj.le
    have hrl1 := hrest_len (j + 1) hj
    have hs1 : SpaceRuns unpairTag (io ((encode (cs j)).bits ++ rests j) u)
        (io ((encode (L - j)).bits ++ (elem.bits ++ rests j)) u) 1 W_big :=
      (unpairTag_space (encode (L - j)) elem (rests j) u).mono le_rfl (by
        dsimp only [W_big, D] at hD_le_B0 ⊢; omega)
    have hs2 : SpaceRuns decNatM (io ((encode (L - j)).bits ++ (elem.bits ++ rests j)) u)
        (io ((encode (L - (j + 1))).bits ++ (elem.bits ++ rests j)) u) B0 W_big := by
      have h : SpaceRuns decNatM (io ((encode (L - j)).bits ++ (elem.bits ++ rests j)) u)
          (io ((encode (L - j - 1)).bits ++ (elem.bits ++ rests j)) u) B0 W_big :=
        (decNatM_space (L - j) (elem.bits ++ rests j) u).mono hdec_pow (by
          simp only [List.length_append, Tree.bits_length]; dsimp only [W_big, D] at hD_le_B0 ⊢; omega)
      rwa [hsub] at h
    have hs3 : SpaceRuns stash (io ((encode (L - (j + 1))).bits ++ (elem.bits ++ rests j)) u)
        (io (elem.bits ++ rests j) ((encode (L - (j + 1))).bits ++ u)) (6 * (encode (L - (j + 1))).width + 3) W_big :=
      (stash_space (encode (L - (j + 1))) (elem.bits ++ rests j) u).mono le_rfl (by
        simp only [List.length_append, Tree.bits_length]; dsimp only [W_big, D] at hD_le_B0 ⊢; omega)
    have hs4 : SpaceRuns duplicate (io (elem.bits ++ rests j) ((encode (L - (j + 1))).bits ++ u))
        (io (elem.bits ++ rests j) (elem.bits ++ ((encode (L - (j + 1))).bits ++ u))) (6 * elem.width + 3) W_big :=
      (duplicate_space elem (rests j) ((encode (L - (j + 1))).bits ++ u)).mono le_rfl (by
        simp only [List.length_append, Tree.bits_length]; dsimp only [W_big, D] at hD_le_B0 ⊢; omega)
    have hs5 : SpaceRuns (pushMainBit true)
        (io (elem.bits ++ rests j) (elem.bits ++ ((encode (L - (j + 1))).bits ++ u)))
        (io (true :: (elem.bits ++ rests j)) (elem.bits ++ ((encode (L - (j + 1))).bits ++ u))) 1 W_big :=
      (pushMainBit_space true (elem.bits ++ rests j)
        (elem.bits ++ ((encode (L - (j + 1))).bits ++ u))).mono le_rfl (by
        simp only [width_io_two, List.length_cons, List.length_append, Tree.bits_length]
        dsimp only [W_big, D] at hD_le_B0 ⊢; omega)
    have hs6 : SpaceRuns restore
        (io (true :: (elem.bits ++ rests j)) (elem.bits ++ ((encode (L - (j + 1))).bits ++ u)))
        (io (elem.bits ++ (true :: (elem.bits ++ rests j))) ((encode (L - (j + 1))).bits ++ u))
        (6 * elem.width + 3) W_big :=
      (restore_space elem (true :: (elem.bits ++ rests j))
        ((encode (L - (j + 1))).bits ++ u)).mono le_rfl (by
        simp only [List.length_cons, List.length_append, Tree.bits_length]
        dsimp only [W_big, D] at hD_le_B0 ⊢; omega)
    have hs7 : SpaceRuns restore
        (io (elem.bits ++ (true :: (elem.bits ++ rests j))) ((encode (L - (j + 1))).bits ++ u))
        (io ((encode (L - (j + 1))).bits ++ (elem.bits ++ (true :: (elem.bits ++ rests j)))) u)
        (6 * (encode (L - (j + 1))).width + 3) W_big :=
      (restore_space (encode (L - (j + 1)))
        (elem.bits ++ (true :: (elem.bits ++ rests j))) u).mono le_rfl (by
        simp only [List.length_cons, List.length_append, Tree.bits_length]
        dsimp only [W_big, D] at hD_le_B0 ⊢; omega)
    have hs8 : SpaceRuns pairTag
        (io ((encode (L - (j + 1))).bits ++ (elem.bits ++ (true :: (elem.bits ++ rests j)))) u)
        (io ((encode (cs (j + 1))).bits ++ (true :: (elem.bits ++ rests j))) u) 1 W_big :=
      (pairTag_space (encode (L - (j + 1))) elem (true :: (elem.bits ++ rests j)) u).mono le_rfl (by
        simp only [List.length_cons, List.length_append, Tree.bits_length]
        dsimp only [W_big, D] at hD_le_B0 ⊢; omega)
    have hseq := seq_space hs1 (seq_space hs2 (seq_space hs3 (seq_space hs4
      (seq_space hs5 (seq_space hs6 (seq_space hs7 hs8))))))
    have heq_next : true :: (elem.bits ++ rests j) = rests (j + 1) := by
      simp [rests, List.replicate_succ, List.append_assoc]
    rw [heq_next] at hseq
    refine hseq.mono (by dsimp only [D] at hD_le_B0 ⊢; omega) (by simp)
  have hWhile := ctrlWhile_space allocCondM body (fun p => decide (0 < p.1)) cs rests u
    L B0 (30 * B0) W_big
    (fun j hj => by simp [cs]; omega)
    (by simp [cs])
    hCond_runs hBody_runs
  have hcs0 : cs 0 = (L, elem) := by simp [cs]
  have hcsL : cs L = (0, elem) := by simp [cs]
  rw [hcs0, hcsL] at hWhile
  -- Step 3: `discard` `(0, elem)`
  have hDisc := discard_space (encode (0, elem)) (rests L) u
  have hAll := seq_space hInit (seq_space hWhile hDisc)
  have hrlL := hrest_len L le_rfl
  have hp0 := hw_pair 0 (Nat.zero_le L)
  have hB0_pos : 1 ≤ B0 := by dsimp only [B0]; exact Nat.mul_pos h4k (Nat.one_le_pow _ _ (by omega))
  refine hAll.mono ?_ ?_
  · have hmul : (100 * 4 ^ kMax) * (L + 1) * D ^ (kMax + 1) = 100 * (L + 1) * B0 := by
      dsimp only [B0]; ring
    rw [hmul]
    have h31 : 30 * B0 + B0 + 6 = 31 * B0 + 6 := by ring
    rw [h31]
    have hlin : (L + 1) * (31 * B0 + 6) + 18 * D + 20 ≤ 100 * (L + 1) * B0 := by
      have h1 : 31 * B0 + 6 ≤ 50 * B0 := by omega
      have h2 : 18 * D + 20 ≤ 50 * B0 := by omega
      have h3 : (L + 1) * (31 * B0 + 6) ≤ (L + 1) * (50 * B0) := Nat.mul_le_mul_left _ h1
      have h4 : 50 * B0 ≤ (L + 1) * (50 * B0) := Nat.le_mul_of_pos_left _ (Nat.succ_pos L)
      have h5 : (L + 1) * (50 * B0) + (L + 1) * (50 * B0) = 100 * (L + 1) * B0 := by ring
      omega
    have hmulL : L * (31 * B0 + 6) + B0 + 4 ≤ (L + 1) * (31 * B0 + 6) := by
      have : (L + 1) * (31 * B0 + 6) = L * (31 * B0 + 6) + 31 * B0 + 6 := by ring
      omega
    omega
  · have hmul : (100 * 4 ^ kMax) * D ^ (kMax + 1) = 100 * B0 := by dsimp only [B0]; ring
    rw [hmul]
    dsimp only [W_big]; omega

end ArrayAllocDiscard

/-! ## Section 2: Unified `(smallCtrl, MemState)` StackVM Combinators -/

section WithSmallCombinators

/-- Unified `StackVM.Store` layout pairing small scalar/control data `x : α` with a `MemState = (c, rs, mem)`. -/
def smallMemStore {α : Type} [Pack α] (x : α) (st : MemState) (s u : Word) : Store :=
  io ((encode (x, st.1)).bits ++ (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s))) u

/-- Wrap any `StackVM.Machine` `M` operating on `(encode c).bits ++ tail` so it runs under `smallCtrl`. -/
def underSmall (M : StackVM.Machine) : StackVM.Machine :=
  unpairTag.seq (stash.seq (M.seq (restore.seq pairTag)))

/-- Lift a `BinaryPT.P` transition `f : α × Ctrl → α × Ctrl` directly onto `smallMemStore`! -/
theorem withSmall_PT {α : Type} [Pack α] {f : α × Ctrl → α × Ctrl}
    (hf : P (fun p : α × Ctrl => encode p) f) :
    ∃ M : StackVM.Machine, ∃ k : ℕ,
      ∀ (x : α) (st : MemState) (s u : Word),
        let res := f (x, st.1)
        let tail := arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s)
        SpaceRuns M
          (smallMemStore x st s u)
          (smallMemStore res.1 (res.2, st.2.1, st.2.2) s u)
          (((encode (x, st.1)).width + 2) ^ k)
          (max (2 * (encode (x, st.1)).width + tail.length) u.length +
            2 * ((encode (x, st.1)).width + 2) ^ k) := by
  obtain ⟨M, k, hM⟩ := P_spaceRuns_tight (X := fun p : α × Ctrl => encode p) (f := f) hf
  exact ⟨M, k, fun x st s u => hM (x, st.1) (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s)) u⟩

/-- Lift ANY `StackVM.Machine` running on `(c, rs, mem)` (with arbitrary suffix `s` and aux `u`)
to `smallMemStore` via `underSmall M`! -/
theorem underSmall_space {α : Type} [Pack α] {M : StackVM.Machine}
    {x : α} {st st' : MemState} {s u : Word} {T W : ℕ}
    (hM : SpaceRuns M
      (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s)))
          ((encode x).bits ++ u))
      (io ((encode st'.1).bits ++ (arrayBits (st'.2.1.map encode) ++ (arrayBits (st'.2.2.map encode) ++ s)))
          ((encode x).bits ++ u))
      T W) :
    SpaceRuns (underSmall M)
      (smallMemStore x st s u)
      (smallMemStore x st' s u)
      (T + 12 * (encode x).width + 8)
      (max W
        (max (2 * (encode x).width + max (2 * (encode st.1).width +
              (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s)).length)
              (2 * (encode st'.1).width +
              (arrayBits (st'.2.1.map encode) ++ (arrayBits (st'.2.2.map encode) ++ s)).length) + 2)
          (2 * (encode x).width + u.length) + 12 * (encode x).width + 6)) := by
  let tail := arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s)
  let tail' := arrayBits (st'.2.1.map encode) ++ (arrayBits (st'.2.2.map encode) ++ s)
  let W_tot := max W
    (max (2 * (encode x).width + max (2 * (encode st.1).width + tail.length)
          (2 * (encode st'.1).width + tail'.length) + 2)
      (2 * (encode x).width + u.length) + 12 * (encode x).width + 6)
  have h1 : SpaceRuns unpairTag (smallMemStore x st s u)
      (io ((encode x).bits ++ ((encode st.1).bits ++ tail)) u) 1 W_tot :=
    (unpairTag_space (encode x) (encode st.1) tail u).mono le_rfl (by dsimp only [W_tot]; omega)
  have h2 : SpaceRuns stash (io ((encode x).bits ++ ((encode st.1).bits ++ tail)) u)
      (io ((encode st.1).bits ++ tail) ((encode x).bits ++ u)) (6 * (encode x).width + 3) W_tot :=
    (stash_space (encode x) ((encode st.1).bits ++ tail) u).mono le_rfl (by
      simp only [List.length_append, Tree.bits_length]; dsimp only [W_tot]; omega)
  have h3 : SpaceRuns M (io ((encode st.1).bits ++ tail) ((encode x).bits ++ u))
      (io ((encode st'.1).bits ++ tail') ((encode x).bits ++ u)) T W_tot :=
    hM.mono le_rfl (by dsimp only [W_tot]; omega)
  have h4 : SpaceRuns restore (io ((encode st'.1).bits ++ tail') ((encode x).bits ++ u))
      (io ((encode x).bits ++ ((encode st'.1).bits ++ tail')) u) (6 * (encode x).width + 3) W_tot :=
    (restore_space (encode x) ((encode st'.1).bits ++ tail') u).mono le_rfl (by
      simp only [List.length_append, Tree.bits_length]; dsimp only [W_tot]; omega)
  have h5 : SpaceRuns pairTag (io ((encode x).bits ++ ((encode st'.1).bits ++ tail')) u)
      (smallMemStore x st' s u) 1 W_tot :=
    (pairTag_space (encode x) (encode st'.1) tail' u).mono le_rfl (by dsimp only [W_tot]; omega)
  have hseq := seq_space h1 (seq_space h2 (seq_space h3 (seq_space h4 h5)))
  exact hseq.mono (by omega) (by simp [W_tot, tail, tail'])

/-- Lift any `ArrayScanVM.Realizes F deg` directly onto `smallMemStore`! -/
theorem withSmall_AoS {α : Type} [Pack α] {F : Ctrl × List Row → Ctrl × List Row} {deg : ℕ}
    (hF : Realizes F deg) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ (ctx : RingCtx) (L B : ℕ) (x : α) (st : MemState) (s u : Word),
        ValidState ctx L B st.1 st.2.1 →
        let r' := F (st.1, st.2.1)
        SpaceRuns M
          (smallMemStore x st s u)
          (smallMemStore x (r'.1, r'.2, st.2.2) s u)
          (C * (L + 1) ^ deg * (D_unit ctx B) ^ k + 12 * (encode x).width + 8)
          (arrayWidthBound ctx L + (arrayBits (st.2.2.map encode) ++ s).length +
            u.length + 16 * (encode x).width + 4 * ctrlWidthBound ctx B +
            C * (D_unit ctx B) ^ k + 20) := by
  obtain ⟨M, C, k, hM⟩ := hF
  refine ⟨underSmall M, C, k, fun ctx L B x st s u hv => ?_⟩
  have hrun := hM ctx L B st.1 st.2.1 (arrayBits (st.2.2.map encode) ++ s) ((encode x).bits ++ u) hv
  have hres := underSmall_space (x := x) (st := st)
    (st' := ((F (st.1, st.2.1)).1, (F (st.1, st.2.1)).2, st.2.2)) hrun
  refine hres.mono le_rfl ?_
  have hw_c : (encode st.1).width ≤ ctrlWidthBound ctx B := width_encode_ctrl_le hv.1
  have hw_rs : (arrayBits (st.2.1.map encode)).length ≤ arrayWidthBound ctx L := by
    have h1 := arrayBits_length_le (st.2.1.map encode) (rowWidthBound ctx) (fun t ht => by
      rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hv.2.2 r hr))
    rw [List.length_map, hv.2.1] at h1
    exact h1
  have hend : (encode (F (st.1, st.2.1)).1).bits.length +
      (arrayBits ((F (st.1, st.2.1)).2.map encode) ++ (arrayBits (st.2.2.map encode) ++ s)).length ≤
      arrayWidthBound ctx L + max (arrayBits (st.2.2.map encode) ++ s).length
        ((encode x).bits ++ u).length + C * (D_unit ctx B) ^ k := by
    have hw := spaceRuns_width_end hrun
    rw [width_io_two] at hw
    have h1 := (le_max_left _ _).trans hw
    simpa only [List.length_append] using h1
  simp only [List.length_append, Tree.bits_length] at hend ⊢
  omega

/-- Lift any `DenomMemoMem.MemRealizes G dM dL` directly onto `smallMemStore`! -/
theorem withSmall_Mem {α : Type} [Pack α] {G : MemState → MemState} {dM dL : ℕ}
    (hG : MemRealizes G dM dL) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ (ctx : RingCtx) (L B Mlen : ℕ) (x : α) (st : MemState) (s u : Word),
        ValidMemState ctx L B Mlen st →
        SpaceRuns M
          (smallMemStore x st s u)
          (smallMemStore x (G st) s u)
          (C * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * (D_unit ctx B) ^ k + 12 * (encode x).width + 8)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length +
            u.length + 16 * (encode x).width + 4 * ctrlWidthBound ctx B +
            C * (D_unit ctx B) ^ k + 20) := by
  obtain ⟨M, C, k, hM⟩ := hG
  refine ⟨underSmall M, C, k, fun ctx L B Mlen x st s u hv => ?_⟩
  have hrun := hM ctx L B Mlen st s ((encode x).bits ++ u) hv
  have hres := underSmall_space (x := x) (st := st) (st' := G st) hrun
  refine hres.mono le_rfl ?_
  have hw_c : (encode st.1).width ≤ ctrlWidthBound ctx B := width_encode_ctrl_le hv.1.1
  have hw_rs : (arrayBits (st.2.1.map encode)).length ≤ arrayWidthBound ctx L := by
    have h1 := arrayBits_length_le (st.2.1.map encode) (rowWidthBound ctx) (fun t ht => by
      rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hv.1.2.2 r hr))
    rw [List.length_map, hv.1.2.1] at h1; exact h1
  have hw_mem : (arrayBits (st.2.2.map encode)).length ≤ memWidthBound ctx Mlen := by
    have h1 := arrayBits_length_le (st.2.2.map encode) (elemWidthBound ctx) (fun t ht => by
      rw [List.mem_map] at ht; obtain ⟨e, he, rfl⟩ := ht; exact width_encode_ringElem_le (hv.2.2.1 e he))
    rw [List.length_map, hv.2.1] at h1; exact h1
  have hend : (encode (G st).1).bits.length +
      (arrayBits ((G st).2.1.map encode) ++ (arrayBits ((G st).2.2.map encode) ++ s)).length ≤
      arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length ((encode x).bits ++ u).length +
        C * (D_unit ctx B) ^ k := by
    have hw := spaceRuns_width_end hrun
    rw [width_io_two] at hw
    have h1 := (le_max_left _ _).trans hw
    simpa only [List.length_append] using h1
  simp only [List.length_append, Tree.bits_length] at hend ⊢
  omega

end WithSmallCombinators

/-! ## Section 3: Initial `Ctrl` / `Row` / `Mem` Constructors -/

section InitMem

/-- Canonical zero `Row` (length `numSlots = 24`) for ring context `ctx`. -/
def mkZeroRow (ctx : RingCtx) : Row :=
  List.replicate numSlots (rZero ctx.2.length)

/-- Canonical initial `Ctrl` with `ireg 4 = L`, `ireg 5 = pReg`, `ireg 9 = p3Reg`, all other regs zero. -/
def mkInitCtrl (ctx : RingCtx) (L pReg p3Reg : ℕ) : Ctrl :=
  (ctx,
    ([0, 0, 0, 0, L, pReg, 0, 0, 0, p3Reg],
     List.replicate numSRegs (rZero ctx.2.length)))

theorem validElem_rZero {ctx : RingCtx} (hc : ValidRingCtx ctx) :
    ValidElem ctx (rZero ctx.2.length) := by
  refine ⟨by simp [rZero], fun x hx => ?_⟩
  simp only [rZero, List.mem_replicate] at hx
  rw [hx.2]; exact hc.1

theorem validRow_mkZeroRow {ctx : RingCtx} (hc : ValidRingCtx ctx) :
    ValidRow ctx (mkZeroRow ctx) := by
  refine ⟨by simp [mkZeroRow], fun e he => ?_⟩
  simp only [mkZeroRow, List.mem_replicate] at he
  rw [he.2]; exact validElem_rZero hc

theorem validCtrl_mkInitCtrl {ctx : RingCtx} {L pReg p3Reg B : ℕ}
    (hc : ValidRingCtx ctx) (hL : L ≤ B) (hp : pReg ≤ B) (hp3 : p3Reg ≤ B) :
    ValidCtrl ctx L B (mkInitCtrl ctx L pReg p3Reg) := by
  refine ⟨rfl, hc, hL, by simp [mkInitCtrl, numIRegs], ?_, by simp [mkInitCtrl],
    by simp [mkInitCtrl, numSRegs], ?_⟩
  · intro x hx
    simp only [mkInitCtrl, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro e he
    simp only [mkInitCtrl, List.mem_replicate] at he
    rw [he.2]; exact validElem_rZero hc

theorem validMemState_mkInit {ctx : RingCtx} {L pReg p3Reg B Mlen : ℕ}
    (hc : ValidRingCtx ctx) (hL : L ≤ B) (hp : pReg ≤ B) (hp3 : p3Reg ≤ B)
    (hcap : seriesMemLen pReg L p3Reg ≤ B) :
    ValidMemState ctx L B Mlen
      (mkInitCtrl ctx L pReg p3Reg,
       List.replicate L (mkZeroRow ctx),
       List.replicate Mlen (rZero ctx.2.length)) := by
  refine ⟨⟨validCtrl_mkInitCtrl hc hL hp hp3, List.length_replicate, fun r hr => ?_⟩,
    List.length_replicate, fun e he => ?_, by simpa [mkInitCtrl, getIReg] using hcap⟩
  · rw [List.mem_replicate] at hr; rw [hr.2]; exact validRow_mkZeroRow hc
  · rw [List.mem_replicate] at he; rw [he.2]; exact validElem_rZero hc

theorem P_rZero {I : Type} {X : I → Tree} {m : I → ℕ} (hm : P X m) (hsm : Small X m) :
    P X (fun i => rZero (m i)) :=
  P_replicate hm hsm (P.const X 0)

theorem P_mkZeroRow {I : Type} {X : I → Tree} {ctx : I → RingCtx}
    (hctx : P X ctx) (hsm : Small X (fun i => (ctx i).2.length)) :
    P X (fun i => mkZeroRow (ctx i)) :=
  P_replicate (P.const X numSlots) (Small.const X numSlots) (P_rZero hctx.snd.length hsm)

theorem P_mkInitCtrl {I : Type} {X : I → Tree} {ctx : I → RingCtx} {L pReg p3Reg : I → ℕ}
    (hctx : P X ctx) (hsm : Small X (fun i => (ctx i).2.length))
    (hL : P X L) (hp : P X pReg) (hp3 : P X p3Reg) :
    P X (fun i => mkInitCtrl (ctx i) (L i) (pReg i) (p3Reg i)) := by
  have hz := P.const X 0
  have hir : P X (fun i => [0, 0, 0, 0, L i, pReg i, 0, 0, 0, p3Reg i]) :=
    hz.cons (hz.cons (hz.cons (hz.cons (hL.cons (hp.cons (hz.cons (hz.cons (hz.cons (hp3.cons (P.const X []))))))))))
  have hsr : P X (fun i => List.replicate numSRegs (rZero (ctx i).2.length)) :=
    P_replicate (P.const X numSRegs) (Small.const X numSRegs) (P_rZero hctx.snd.length hsm)
  exact hctx.pair (hir.pair hsr)

end InitMem

/-! ## Section 4: Branch Scalar Preparation (`BranchScalarInput`) -/

section BranchScalars

/-- All branch-level finite-field scalars (over `ctx = (p, fRemOfPres V.presentation)`)
for one `(D : BigInput, εIdx : ℕ)`, computed in `BinaryPT.P` on `X_big`! -/
structure BranchScalarInput where
  p : ℕ
  m : ℕ
  s : ℕ
  K_deg : ℕ
  e₀ : ℕ
  fRem : RingElem
  aDst : RingElem
  rDst : RingElem
  sDst : RingElem
  a0 : RingElem
  r0 : RingElem
  s0 : RingElem
  z0 : RingElem
  z0Inv : RingElem
  detInv : RingElem
  nodalX0 : RingElem
  epsBits : List Bool
  xDst : List RingElem
  yDst : List RingElem
  x0 : List RingElem
  zBr : List RingElem
  zBrInv : List RingElem
  inv1Sub : List RingElem
  inv1Add : List RingElem
  ordT : List RingElem
  ordF : List RingElem
  ordU0T : List RingElem
  ordU0F : List RingElem
  bx : List RingElem
  byMat : List (List RingElem)
  nzGrid : List (List (Bool × Bool))

instance : Pack BranchScalarInput where
  encode b :=
    encode (((b.p, (b.m, (b.s, (b.K_deg, b.e₀)))),
             (b.fRem, (b.aDst, (b.rDst, (b.sDst, (b.a0, (b.r0, b.s0))))))),
            ((b.z0, (b.z0Inv, (b.detInv, (b.nodalX0, b.epsBits)))),
             ((b.xDst, (b.yDst, (b.x0, (b.zBr, (b.zBrInv, (b.inv1Sub, b.inv1Add)))))),
              ((b.ordT, (b.ordF, (b.ordU0T, (b.ordU0F, b.bx)))),
               (b.byMat, b.nzGrid)))))

/-- Concrete branch bit vector decoded from `εIdx : ℕ` (`0 ≤ εIdx < 2^s`). -/
def decodeEpsBits (s εIdx : ℕ) : List Bool :=
  (List.range s).map fun i => decide ((εIdx / 2 ^ i) % 2 = 1)

/-- Concrete branch function `Fin s → Bool` decoded from `εIdx : ℕ`. -/
def decodeEpsFn (s εIdx : ℕ) : Fin s → Bool :=
  fun i => decide ((εIdx / 2 ^ i.val) % 2 = 1)

theorem decodeEpsBits_length (s εIdx : ℕ) : (decodeEpsBits s εIdx).length = s := by
  simp [decodeEpsBits]

theorem decodeEpsBits_getD (s εIdx : ℕ) (i : Fin s) :
    (decodeEpsBits s εIdx).getD i.val false = decodeEpsFn s εIdx i := by
  unfold decodeEpsBits decodeEpsFn
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]

theorem P_decodeEpsBits {I : Type} {X : I → Tree} {s εIdx : I → ℕ}
    (hs : P X s) (hsm : Small X s) (hε : P X εIdx) :
    P X (fun i => decodeEpsBits (s i) (εIdx i)) := by
  refine (hs.range hsm).map fun {J Y τ} hτ idx hidx hidxP => ?_
  have hidx_sm : Small Y idx := (hsm.pull hτ).mono fun j => (List.mem_range.mp (hidx j)).le
  have hpow := (P.const Y 2).npow hidxP hidx_sm
  exact (((hε.pull hτ).ndiv hpow).nmod (P.const Y 2)).eq (P.const Y 1)

/-- Canonical `BranchScalarInput` for `(D : BigInput, εIdx : ℕ)`. -/
noncomputable def mkBranchScalarInput (D : BigInput) (εIdx : ℕ) : BranchScalarInput :=
  let V := (Primary.projected D.val.val).1
  let B_pres := V.presentation
  let n := ECIdentity.Rate.bits D.val.val.q
  let a := aComp n; let d := dComp n; let g := gComp n; let B := BComp n; let Y := YComp n
  let s := sphereCols a d g
  let C := bigChartInput D
  let o : Fin s := ⟨0, sphereCols_pos a d g⟩
  let z := sphereSeedsLinear B_pres C.a C.r C.s s
  let z0K := z o
  let a0K := Chart.a₀ z0K
  let r0K := Chart.r₀ z0K
  let s0K := Chart.s₀ z0K
  let nx0K := ECIdentity.NodalDet.nodalX z0K
  let epsFn := decodeEpsFn s εIdx
  let tCol := sphereShiftedCol C a d g B Y
  let ent (i : Fin s) := Columns.entry C.evalW Chart.Input.first C.a (tCol i)
  let xK (i : Fin s) : V.K := if i = o then 0 else (ent i).x
  let yK (i : Fin s) : V.K := if i = o then 0 else (ent i).y
  let x0K (i : Fin s) : V.K := ECIdentity.NodalDet.nodalX (z i) - nx0K
  let zBrK (i : Fin s) : V.K := if i = o then z0K else if epsFn i then z i else (z i)⁻¹
  let oT (i : Fin s) : V.K := if i = o then 1 else Family.nodalOrd z0K (z i)
  let oF (i : Fin s) : V.K := if i = o then 0 else Family.nodalOrd z0K (z i)⁻¹
  let L0 (i : Fin s) : V.K := r0K * x0K i + a0K
  let e2r := elemToRingElem B_pres
  { p := B_pres.p
    m := B_pres.degree
    s := s
    K_deg := outerKDeg n
    e₀ := outerE0 n
    fRem := fRemOfPres B_pres
    aDst := e2r C.a
    rDst := e2r C.r
    sDst := e2r C.s
    a0 := e2r a0K
    r0 := e2r r0K
    s0 := e2r s0K
    z0 := e2r z0K
    z0Inv := e2r z0K⁻¹
    detInv := e2r (ChartLiftVM.chartJacDet z0K)⁻¹
    nodalX0 := e2r nx0K
    epsBits := decodeEpsBits s εIdx
    xDst := List.ofFn fun i => e2r (xK i)
    yDst := List.ofFn fun i => e2r (yK i)
    x0 := List.ofFn fun i => e2r (x0K i)
    zBr := List.ofFn fun i => e2r (zBrK i)
    zBrInv := List.ofFn fun i => e2r (zBrK i)⁻¹
    inv1Sub := List.ofFn fun i => e2r (1 - zBrK i)⁻¹
    inv1Add := List.ofFn fun i => e2r (1 + zBrK i)⁻¹
    ordT := List.ofFn fun i => e2r (oT i)
    ordF := List.ofFn fun i => e2r (oF i)
    ordU0T := List.ofFn fun i => e2r (2 * oT i + L0 i)⁻¹
    ordU0F := List.ofFn fun i => e2r (2 * oF i + L0 i)⁻¹
    bx := List.ofFn fun i => e2r (C.evalW (tCol i))
    byMat := List.ofFn fun i => List.ofFn fun j =>
      e2r (if i < j then C.evalW (tCol i + tCol j) else 1)
    nzGrid := sphereNzGrid C a d g B Y }

/-- `BinaryPT.P` computability of `mkBranchScalarInput D εIdx` from `X_big D` and `εIdx`! -/
theorem P_mkBranchScalarInput {I : Type} {X : I → Tree} {D : I → BigInput} {εIdx : I → ℕ}
    (hD : TraceCRT.BinaryPT.Sub X_big X D) (hε : P X εIdx) :
    P X (fun i => mkBranchScalarInput (D i) (εIdx i)) := by
  have hV := (P_X_pad_projected.pull sub_X_big).fst.pull hD
  have hF := InputBits.presentation hV
  have hf := InputBits.field hF
  have hW := InputBits.curve hV
  have hP := InputBits.base hV
  have hQ := InputBits.target hV
  have hm_ann := (P_X_pad_projected.pull sub_X_big).snd.pull hD
  have hp := InputBits.prime hF
  have hdeg := InputBits.degree hF
  have hn := (P_X_pad_bits.pull sub_X_big).pull hD
  have hn_sm := (small_X_pad_bits.pull sub_X_big).pull hD
  have ha := (P_X_pad_a.pull sub_X_big).pull hD
  have hd := (P_X_pad_d.pull sub_X_big).pull hD
  have hg := (P_X_pad_g.pull sub_X_big).pull hD
  have hB := (P_X_pad_B.pull sub_X_big).pull hD
  have hY := (P_X_pad_Y.pull sub_X_big).pull hD
  have hs := (P_X_pad_s.pull sub_X_big).pull hD
  have hs_sm := (small_X_pad_s.pull sub_X_big).pull hD
  have h3_sm := (small_X_pad_3pow.pull sub_X_big).pull hD
  have hu := Normalize.Bits.select_program hf hW hP hQ hm_ann
  have hQ' := Normalize.Bits.selected_point hf hW hP hQ hu
  have hC : P X (fun i => Columns.Bits.source (bigChartInput (D i))) :=
    Normalize.Bits.input_program hf hW hP hQ' fun i =>
      ((smallOrderAndLog_none (D i).val.property (D i).property).2.1.route
        (Primary.projected (D i).val.val).2 (Primary.projected (D i).val.val).1.Q).ready
  have hCa : P X (fun i => (bigChartInput (D i)).a) := hC.fst
  have hCr : P X (fun i => (bigChartInput (D i)).r) := hC.snd.fst
  have hCs : P X (fun i => (bigChartInput (D i)).s) := hC.snd.snd.fst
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
  have hKdeg : P X (fun i => outerKDeg (ECIdentity.Rate.bits (D i).val.val.q)) := by
    have hdd : P X (fun i => denomDegree (sphereCols (aComp (ECIdentity.Rate.bits (D i).val.val.q))
        (dComp (ECIdentity.Rate.bits (D i).val.val.q)) (gComp (ECIdentity.Rate.bits (D i).val.val.q)))) := by
      have h3m := (P.const X 3).npow (hs.nsub (P.const X 1)) (hs_sm.sub _)
      have h16 := (P.const X 16).npow (((P.const X 4).nmul hs).nadd (P.const X 7))
        (((Small.const X 4).mul hs_sm).add (Small.const X 7))
      exact (((P.const X 2).nmul h16).nmul ((P.const X 13).nmul h3m)).congr fun i => by
        unfold ExplicitDenom.denomDegree ECSolve.Height.cap; rfl
    have hY2p1 := (hY.nmul hY).nadd (P.const X 1)
    exact (P_nmax hY2p1 ((hdd.nadd (P.const X 1)).nmul he0_P)).congr fun i => by
      unfold outerKDeg; simp [sq]
  have hfRem := P_fRemOfPres hF
  have hz_at : ∀ {J : Type} {Y' : J → Tree} {τ : J → I} (hτ : TraceCRT.BinaryPT.Sub X Y' τ)
      {idx : ∀ j, Fin (sphereCols (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
        (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
        (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)))}
      (hidx : P Y' (fun j => (idx j).val)),
      P Y' (fun j => sphereSeedsLinear (Primary.projected (D (τ j)).val.val).1.presentation
        (bigChartInput (D (τ j))).a (bigChartInput (D (τ j))).r (bigChartInput (D (τ j))).s
        (sphereCols (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
          (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
          (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))) (idx j)) :=
    fun hτ _ hidx => sphereSeedsLinear_P hF hCa hCr hCs hs hs_sm hτ hidx
  have hz0 : P X (fun i => sphereSeedsLinear (Primary.projected (D i).val.val).1.presentation
      (bigChartInput (D i)).a (bigChartInput (D i)).r (bigChartInput (D i)).s
      (sphereCols (aComp (ECIdentity.Rate.bits (D i).val.val.q))
        (dComp (ECIdentity.Rate.bits (D i).val.val.q))
        (gComp (ECIdentity.Rate.bits (D i).val.val.q)))
      ⟨0, sphereCols_pos _ _ _⟩) :=
    hz_at (P.input X) (P.const X 0)
  have ha0 := Family.Bits.anchorA hf hz0
  have hr0 := Family.Bits.anchorR hf hz0
  have hs0 := Family.Bits.anchorS hf hz0
  have hnx0 := Family.Bits.abscissa hf hz0
  have hz0Inv := hf.inv hz0
  have hdetInv : P X (fun i => (ChartLiftVM.chartJacDet (sphereSeedsLinear
      (Primary.projected (D i).val.val).1.presentation
      (bigChartInput (D i)).a (bigChartInput (D i)).r (bigChartInput (D i)).s
      (sphereCols (aComp (ECIdentity.Rate.bits (D i).val.val.q))
        (dComp (ECIdentity.Rate.bits (D i).val.val.q))
        (gComp (ECIdentity.Rate.bits (D i).val.val.q))) ⟨0, sphereCols_pos _ _ _⟩))⁻¹) := by
    have hdet : P X (fun i => ChartLiftVM.chartJacDet (sphereSeedsLinear
        (Primary.projected (D i).val.val).1.presentation
        (bigChartInput (D i)).a (bigChartInput (D i)).r (bigChartInput (D i)).s
        (sphereCols (aComp (ECIdentity.Rate.bits (D i).val.val.q))
          (dComp (ECIdentity.Rate.bits (D i).val.val.q))
          (gComp (ECIdentity.Rate.bits (D i).val.val.q))) ⟨0, sphereCols_pos _ _ _⟩)) := by
      have hu5 := hf.pow hz0 (P.const X 5)
      have hup1 := hf.pow (hf.add hz0 hf.one) (P.const X 3)
      have hquad := hf.add (hf.add (hf.pow hz0 (P.const X 2)) hz0) hf.one
      have h1mu := hf.pow (hf.sub hf.one hz0) (P.const X 12)
      exact (hf.mul (hf.mul (hf.mul hu5 hup1) hquad) h1mu).congr fun i => rfl
    exact hf.inv hdet
  have heps := P_decodeEpsBits hs hs_sm hε
  -- Per-column `P` helper for any `idx : Fin s`!
  have hcol_P : ∀ {J : Type} {Y' : J → Tree} {τ : J → I} (hτ : TraceCRT.BinaryPT.Sub X Y' τ)
      {idx : ∀ j, Fin (sphereCols (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
        (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
        (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)))}
      (hidx : P Y' (fun j => (idx j).val)),
      let Vj j := (Primary.projected (D (τ j)).val.val).1
      let Cj j := bigChartInput (D (τ j))
      let nj j := ECIdentity.Rate.bits (D (τ j)).val.val.q
      let sj j := sphereCols (aComp (nj j)) (dComp (nj j)) (gComp (nj j))
      let oj j : Fin (sj j) := ⟨0, sphereCols_pos _ _ _⟩
      let zj j := sphereSeedsLinear (Vj j).presentation (Cj j).a (Cj j).r (Cj j).s (sj j)
      let tColj j := sphereShiftedCol (Cj j) (aComp (nj j)) (dComp (nj j)) (gComp (nj j)) (BComp (nj j)) (YComp (nj j))
      let entj j := Columns.entry (Cj j).evalW Chart.Input.first (Cj j).a (tColj j (idx j))
      let xKj j : (Vj j).K := if idx j = oj j then 0 else (entj j).x
      let yKj j : (Vj j).K := if idx j = oj j then 0 else (entj j).y
      let x0Kj j : (Vj j).K := ECIdentity.NodalDet.nodalX (zj j (idx j)) - ECIdentity.NodalDet.nodalX (zj j (oj j))
      let zBrKj j : (Vj j).K := if idx j = oj j then zj j (oj j) else
        if decodeEpsFn (sj j) (εIdx (τ j)) (idx j) then zj j (idx j) else (zj j (idx j))⁻¹
      let oTj j : (Vj j).K := if idx j = oj j then 1 else Family.nodalOrd (zj j (oj j)) (zj j (idx j))
      let oFj j : (Vj j).K := if idx j = oj j then 0 else Family.nodalOrd (zj j (oj j)) (zj j (idx j))⁻¹
      let L0j j : (Vj j).K := Chart.r₀ (zj j (oj j)) * x0Kj j + Chart.a₀ (zj j (oj j))
      P Y' xKj ∧ P Y' yKj ∧ P Y' x0Kj ∧ P Y' zBrKj ∧
      P Y' (fun j => (zBrKj j)⁻¹) ∧ P Y' (fun j => (1 - zBrKj j)⁻¹) ∧ P Y' (fun j => (1 + zBrKj j)⁻¹) ∧
      P Y' oTj ∧ P Y' oFj ∧
      P Y' (fun j => (2 * oTj j + L0j j)⁻¹) ∧ P Y' (fun j => (2 * oFj j + L0j j)⁻¹) ∧
      P Y' (fun j => (Cj j).evalW (tColj j (idx j))) := by
    intro J Y' τ hτ idx hidx
    have hf' := hf.pull hτ
    have hent := sphereEntries_P hf hC ha hd hg hB hY hs_sm hτ hidx
    have hw_ent : P Y' (fun j => (Columns.entry (bigChartInput (D (τ j))).evalW Chart.Input.first
        (bigChartInput (D (τ j))).a (sphereShiftedCol (bigChartInput (D (τ j)))
          (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
          (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
          (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
          (BComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
          (YComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (idx j))).w) :=
      P.of_raw hent.raw.left
    have hx_ent : P Y' (fun j => (Columns.entry (bigChartInput (D (τ j))).evalW Chart.Input.first
        (bigChartInput (D (τ j))).a (sphereShiftedCol (bigChartInput (D (τ j)))
          (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
          (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
          (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
          (BComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
          (YComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (idx j))).x) :=
      P.of_raw hent.raw.right.left
    have hy_ent : P Y' (fun j => (Columns.entry (bigChartInput (D (τ j))).evalW Chart.Input.first
        (bigChartInput (D (τ j))).a (sphereShiftedCol (bigChartInput (D (τ j)))
          (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
          (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
          (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
          (BComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
          (YComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (idx j))).y) :=
      P.of_raw hent.raw.right.right
    have his0 : P Y' (fun j => decide ((idx j).val = 0)) := hidx.eq (P.const Y' 0)
    have hzi := hz_at hτ hidx
    have hz0' := hz0.pull hτ
    have hidx_sm : Small Y' (fun j => (idx j).val) :=
      (hs_sm.pull hτ).mono fun j => (idx j).isLt.le
    have heps_i : P Y' (fun j => decodeEpsFn (sphereCols (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
        (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
        (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))) (εIdx (τ j)) (idx j)) :=
      (((hε.pull hτ).ndiv ((P.const Y' 2).npow hidx hidx_sm)).nmod (P.const Y' 2)).eq (P.const Y' 1)
    have hxK : P Y' (fun j => if idx j = ⟨0, sphereCols_pos _ _ _⟩ then (0 : (Primary.projected (D (τ j)).val.val).1.K) else
        (Columns.entry (bigChartInput (D (τ j))).evalW Chart.Input.first (bigChartInput (D (τ j))).a
          (sphereShiftedCol (bigChartInput (D (τ j))) (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
            (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
            (BComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (YComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (idx j))).x) :=
      (his0.ite hf'.zero hx_ent).congr fun j => by
        by_cases h0 : (idx j).val = 0
        · have : idx j = ⟨0, sphereCols_pos _ _ _⟩ := Fin.ext h0; simp [this]
        · have : idx j ≠ ⟨0, sphereCols_pos _ _ _⟩ := fun h => h0 (congrArg Fin.val h)
          rw [if_neg (by simp [h0]), if_neg this]
    have hyK : P Y' (fun j => if idx j = ⟨0, sphereCols_pos _ _ _⟩ then (0 : (Primary.projected (D (τ j)).val.val).1.K) else
        (Columns.entry (bigChartInput (D (τ j))).evalW Chart.Input.first (bigChartInput (D (τ j))).a
          (sphereShiftedCol (bigChartInput (D (τ j))) (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
            (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
            (BComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (YComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (idx j))).y) :=
      (his0.ite hf'.zero hy_ent).congr fun j => by
        by_cases h0 : (idx j).val = 0
        · have : idx j = ⟨0, sphereCols_pos _ _ _⟩ := Fin.ext h0; simp [this]
        · have : idx j ≠ ⟨0, sphereCols_pos _ _ _⟩ := fun h => h0 (congrArg Fin.val h)
          rw [if_neg (by simp [h0]), if_neg this]
    have hx0K := hf'.sub (Family.Bits.abscissa hf' hzi) (hnx0.pull hτ)
    have hzBrK : P Y' (fun j => if idx j = ⟨0, sphereCols_pos _ _ _⟩ then
        sphereSeedsLinear (Primary.projected (D (τ j)).val.val).1.presentation (bigChartInput (D (τ j))).a
          (bigChartInput (D (τ j))).r (bigChartInput (D (τ j))).s
          (sphereCols (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
            (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)))
          ⟨0, sphereCols_pos _ _ _⟩
        else if decodeEpsFn (sphereCols (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
            (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)))
            (εIdx (τ j)) (idx j)
        then sphereSeedsLinear (Primary.projected (D (τ j)).val.val).1.presentation (bigChartInput (D (τ j))).a
          (bigChartInput (D (τ j))).r (bigChartInput (D (τ j))).s
          (sphereCols (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
            (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))) (idx j)
        else (sphereSeedsLinear (Primary.projected (D (τ j)).val.val).1.presentation (bigChartInput (D (τ j))).a
          (bigChartInput (D (τ j))).r (bigChartInput (D (τ j))).s
          (sphereCols (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
            (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))) (idx j))⁻¹) :=
      (his0.ite hz0' (heps_i.ite hzi (hf'.inv hzi))).congr fun j => by
        by_cases h0 : (idx j).val = 0
        · have : idx j = ⟨0, sphereCols_pos _ _ _⟩ := Fin.ext h0; simp [this]
        · have : idx j ≠ ⟨0, sphereCols_pos _ _ _⟩ := fun h => h0 (congrArg Fin.val h)
          rw [if_neg (by simp [h0]), if_neg this]; simp [decodeEpsFn]
    have hoT : P Y' (fun j => if idx j = ⟨0, sphereCols_pos _ _ _⟩ then (1 : (Primary.projected (D (τ j)).val.val).1.K) else
        Family.nodalOrd (sphereSeedsLinear (Primary.projected (D (τ j)).val.val).1.presentation (bigChartInput (D (τ j))).a
          (bigChartInput (D (τ j))).r (bigChartInput (D (τ j))).s
          (sphereCols (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
            (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)))
          ⟨0, sphereCols_pos _ _ _⟩)
          (sphereSeedsLinear (Primary.projected (D (τ j)).val.val).1.presentation (bigChartInput (D (τ j))).a
            (bigChartInput (D (τ j))).r (bigChartInput (D (τ j))).s
            (sphereCols (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
              (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))) (idx j))) :=
      (his0.ite hf'.one (Family.Bits.start_ordinate hf' hz0' hzi)).congr fun j => by
        by_cases h0 : (idx j).val = 0
        · have : idx j = ⟨0, sphereCols_pos _ _ _⟩ := Fin.ext h0; simp [this]
        · have : idx j ≠ ⟨0, sphereCols_pos _ _ _⟩ := fun h => h0 (congrArg Fin.val h)
          rw [if_neg (by simp [h0]), if_neg this]
    have hoF : P Y' (fun j => if idx j = ⟨0, sphereCols_pos _ _ _⟩ then (0 : (Primary.projected (D (τ j)).val.val).1.K) else
        Family.nodalOrd (sphereSeedsLinear (Primary.projected (D (τ j)).val.val).1.presentation (bigChartInput (D (τ j))).a
          (bigChartInput (D (τ j))).r (bigChartInput (D (τ j))).s
          (sphereCols (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
            (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)))
          ⟨0, sphereCols_pos _ _ _⟩)
          (sphereSeedsLinear (Primary.projected (D (τ j)).val.val).1.presentation (bigChartInput (D (τ j))).a
            (bigChartInput (D (τ j))).r (bigChartInput (D (τ j))).s
            (sphereCols (aComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))
              (dComp (ECIdentity.Rate.bits (D (τ j)).val.val.q)) (gComp (ECIdentity.Rate.bits (D (τ j)).val.val.q))) (idx j))⁻¹) :=
      (his0.ite hf'.zero (Family.Bits.start_ordinate hf' hz0' (hf'.inv hzi))).congr fun j => by
        by_cases h0 : (idx j).val = 0
        · have : idx j = ⟨0, sphereCols_pos _ _ _⟩ := Fin.ext h0; simp [this]
        · have : idx j ≠ ⟨0, sphereCols_pos _ _ _⟩ := fun h => h0 (congrArg Fin.val h)
          rw [if_neg (by simp [h0]), if_neg this]
    have hL0 := hf'.add (hf'.mul (hr0.pull hτ) hx0K) (ha0.pull hτ)
    have h2oT : P Y' (fun j => 2 * (if idx j = ⟨0, sphereCols_pos _ _ _⟩ then (1 : (Primary.projected (D (τ j)).val.val).1.K) else
        Family.nodalOrd _ _)) := (hf'.add hoT hoT).congr fun j => by ring
    have h2oF : P Y' (fun j => 2 * (if idx j = ⟨0, sphereCols_pos _ _ _⟩ then (0 : (Primary.projected (D (τ j)).val.val).1.K) else
        Family.nodalOrd _ _)) := (hf'.add hoF hoF).congr fun j => by ring
    refine ⟨hxK, hyK, hx0K, hzBrK, hf'.inv hzBrK, hf'.inv (hf'.sub hf'.one hzBrK),
      hf'.inv (hf'.add hf'.one hzBrK), hoT, hoF,
      hf'.inv (hf'.add h2oT hL0), hf'.inv (hf'.add h2oF hL0), hw_ent⟩
  have hxDst : P X (fun i => (mkBranchScalarInput (D i) (εIdx i)).xDst) :=
    P.ofFn hs hs_sm fun hτ _ hidx => P_elemToRingElem (hcol_P hτ hidx).1
  have hyDst : P X (fun i => (mkBranchScalarInput (D i) (εIdx i)).yDst) :=
    P.ofFn hs hs_sm fun hτ _ hidx => P_elemToRingElem (hcol_P hτ hidx).2.1
  have hx0L : P X (fun i => (mkBranchScalarInput (D i) (εIdx i)).x0) :=
    P.ofFn hs hs_sm fun hτ _ hidx => P_elemToRingElem (hcol_P hτ hidx).2.2.1
  have hzBrL : P X (fun i => (mkBranchScalarInput (D i) (εIdx i)).zBr) :=
    P.ofFn hs hs_sm fun hτ _ hidx => P_elemToRingElem (hcol_P hτ hidx).2.2.2.1
  have hzBrInvL : P X (fun i => (mkBranchScalarInput (D i) (εIdx i)).zBrInv) :=
    P.ofFn hs hs_sm fun hτ _ hidx => P_elemToRingElem (hcol_P hτ hidx).2.2.2.2.1
  have hinv1Sub : P X (fun i => (mkBranchScalarInput (D i) (εIdx i)).inv1Sub) :=
    P.ofFn hs hs_sm fun hτ _ hidx => P_elemToRingElem (hcol_P hτ hidx).2.2.2.2.2.1
  have hinv1Add : P X (fun i => (mkBranchScalarInput (D i) (εIdx i)).inv1Add) :=
    P.ofFn hs hs_sm fun hτ _ hidx => P_elemToRingElem (hcol_P hτ hidx).2.2.2.2.2.2.1
  have hordT : P X (fun i => (mkBranchScalarInput (D i) (εIdx i)).ordT) :=
    P.ofFn hs hs_sm fun hτ _ hidx => P_elemToRingElem (hcol_P hτ hidx).2.2.2.2.2.2.2.1
  have hordF : P X (fun i => (mkBranchScalarInput (D i) (εIdx i)).ordF) :=
    P.ofFn hs hs_sm fun hτ _ hidx => P_elemToRingElem (hcol_P hτ hidx).2.2.2.2.2.2.2.2.1
  have hordU0T : P X (fun i => (mkBranchScalarInput (D i) (εIdx i)).ordU0T) :=
    P.ofFn hs hs_sm fun hτ _ hidx => P_elemToRingElem (hcol_P hτ hidx).2.2.2.2.2.2.2.2.2.1
  have hordU0F : P X (fun i => (mkBranchScalarInput (D i) (εIdx i)).ordU0F) :=
    P.ofFn hs hs_sm fun hτ _ hidx => P_elemToRingElem (hcol_P hτ hidx).2.2.2.2.2.2.2.2.2.2.1
  have hbx : P X (fun i => (mkBranchScalarInput (D i) (εIdx i)).bx) :=
    P.ofFn hs hs_sm fun hτ _ hidx => P_elemToRingElem (hcol_P hτ hidx).2.2.2.2.2.2.2.2.2.2.2
  have hbyMat : P X (fun i => (mkBranchScalarInput (D i) (εIdx i)).byMat) :=
    P.ofFn hs hs_sm fun {J Y' τ} hτ i hi =>
      P.ofFn (hs.pull hτ) (hs_sm.pull hτ) fun {L Z σ} hσ j hj => by
        have hcomp := hτ.trans hσ
        have hpair := spherePairUnit_P hf hC ha hd hg hB hY hs_sm hcomp (hi.pull hσ) hj
        have hlt : P Z (fun u => decide ((i (σ u)).val < (j u).val)) := (hi.pull hσ).nlt hj
        have hval : P Z (fun u => if i (σ u) < j u then
            (bigChartInput (D (τ (σ u)))).evalW
              (sphereShiftedCol (bigChartInput (D (τ (σ u))))
                (aComp (ECIdentity.Rate.bits (D (τ (σ u))).val.val.q))
                (dComp (ECIdentity.Rate.bits (D (τ (σ u))).val.val.q))
                (gComp (ECIdentity.Rate.bits (D (τ (σ u))).val.val.q))
                (BComp (ECIdentity.Rate.bits (D (τ (σ u))).val.val.q))
                (YComp (ECIdentity.Rate.bits (D (τ (σ u))).val.val.q)) (i (σ u)) +
               sphereShiftedCol (bigChartInput (D (τ (σ u))))
                (aComp (ECIdentity.Rate.bits (D (τ (σ u))).val.val.q))
                (dComp (ECIdentity.Rate.bits (D (τ (σ u))).val.val.q))
                (gComp (ECIdentity.Rate.bits (D (τ (σ u))).val.val.q))
                (BComp (ECIdentity.Rate.bits (D (τ (σ u))).val.val.q))
                (YComp (ECIdentity.Rate.bits (D (τ (σ u))).val.val.q)) (j u)) else 1) :=
          (hlt.ite hpair (hf.pull hcomp).one).congr fun u => by
            by_cases h : (i (σ u)).val < (j u).val
            · have : i (σ u) < j u := h; simp [h, this]
            · have : ¬ i (σ u) < j u := h; simp [h, this]
        exact P_elemToRingElem hval
  have hnz := sphereNzGrid_P hf hC ha hd hg hB hY hs_sm h3_sm
  -- Assemble the packed tuple matching `Pack BranchScalarInput`:
  have h1 := hp.pair (hdeg.pair (hs.pair (hKdeg.pair he0_P)))
  have h2 := hfRem.pair ((P_elemToRingElem hCa).pair ((P_elemToRingElem hCr).pair
    ((P_elemToRingElem hCs).pair ((P_elemToRingElem ha0).pair
      ((P_elemToRingElem hr0).pair (P_elemToRingElem hs0))))))
  have h3 := (P_elemToRingElem hz0).pair ((P_elemToRingElem hz0Inv).pair
    ((P_elemToRingElem hdetInv).pair ((P_elemToRingElem hnx0).pair heps)))
  have h4 := hxDst.pair (hyDst.pair (hx0L.pair (hzBrL.pair (hzBrInvL.pair (hinv1Sub.pair hinv1Add)))))
  have h5 := hordT.pair (hordF.pair (hordU0T.pair (hordU0F.pair hbx)))
  have h6 := hbyMat.pair hnz
  have hp : ∀ {f g : I → Tree}, P X f → P X g → P X (fun i => Tree.pair (f i) (g i)) :=
    fun hf hg => P.of_raw (hf.pair hg).raw
  exact P.of_raw (hp (hp (P.of_raw h1.raw) (P.of_raw h2.raw))
    (hp (P.of_raw h3.raw) (hp (P.of_raw h4.raw) (hp (P.of_raw h5.raw) (P.of_raw h6.raw))))).raw

/-- Validity & exact `RingCtx` agreement of `mkBranchScalarInput D εIdx` with `bigSphereFamily`
and `bigSphereBases`! -/
theorem mkBranchScalarInput_valid (D : BigInput) (εIdx : ℕ) :
    let b := mkBranchScalarInput D εIdx
    let V := (Primary.projected D.val.val).1
    let ctx : RingCtx := (b.p, b.fRem)
    ValidRingCtx ctx ∧
    0 < b.fRem.length ∧
    b.s = sphereCols (aComp (ECIdentity.Rate.bits D.val.val.q))
      (dComp (ECIdentity.Rate.bits D.val.val.q))
      (gComp (ECIdentity.Rate.bits D.val.val.q)) ∧
    0 < b.s ∧
    b.p = V.presentation.p ∧
    b.fRem = fRemOfPres V.presentation ∧
    ValidElem ctx b.aDst ∧ ValidElem ctx b.rDst ∧ ValidElem ctx b.sDst ∧
    ValidElem ctx b.a0 ∧ ValidElem ctx b.r0 ∧ ValidElem ctx b.s0 ∧
    ValidElem ctx b.z0 ∧ ValidElem ctx b.z0Inv ∧ ValidElem ctx b.detInv ∧ ValidElem ctx b.nodalX0 ∧
    (∀ e ∈ b.xDst, ValidElem ctx e) ∧ (∀ e ∈ b.yDst, ValidElem ctx e) ∧
    (∀ e ∈ b.x0, ValidElem ctx e) ∧ (∀ e ∈ b.zBr, ValidElem ctx e) ∧
    (∀ e ∈ b.zBrInv, ValidElem ctx e) ∧ (∀ e ∈ b.inv1Sub, ValidElem ctx e) ∧
    (∀ e ∈ b.inv1Add, ValidElem ctx e) ∧ (∀ e ∈ b.ordT, ValidElem ctx e) ∧
    (∀ e ∈ b.ordF, ValidElem ctx e) ∧ (∀ e ∈ b.ordU0T, ValidElem ctx e) ∧
    (∀ e ∈ b.ordU0F, ValidElem ctx e) ∧ (∀ e ∈ b.bx, ValidElem ctx e) ∧
    (∀ row ∈ b.byMat, ∀ e ∈ row, ValidElem ctx e) := by
  intro b V ctx
  have hve : ∀ x : V.K, ValidElem ctx (elemToRingElem V.presentation x) := fun x =>
    ⟨by rw [elemToRingElem_length, show ctx.2.length = V.presentation.degree from fRemOfPres_length V.presentation],
     elemToRingElem_lt V.presentation x⟩
  have hctx : ValidRingCtx ctx := ⟨V.presentation.prime_p.pos, fRemOfPres_lt V.presentation⟩
  have hfl : 0 < b.fRem.length := by
    rw [show b.fRem = fRemOfPres V.presentation from rfl, fRemOfPres_length]
    exact V.presentation.degree_pos
  refine ⟨hctx, hfl, rfl, sphereCols_pos _ _ _, rfl, rfl,
    hve _, hve _, hve _, hve _, hve _, hve _, hve _, hve _, hve _, hve _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try (intro e he; simp only [b, mkBranchScalarInput, List.mem_ofFn] at he; obtain ⟨_, rfl⟩ := he; exact hve _)
  intro row hrow e he
  simp only [b, mkBranchScalarInput, List.mem_ofFn] at hrow
  obtain ⟨_, rfl⟩ := hrow
  simp only [List.mem_ofFn] at he
  obtain ⟨_, rfl⟩ := he
  exact hve _

/-- Uniform `overhead C n` bit-tree width bound for `mkBranchScalarInput D εIdx` whenever `εIdx < 2^s`! -/
theorem mkBranchScalarInput_width_le_overhead :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (D : BigInput) (εIdx : ℕ),
        εIdx < 2 ^ (sphereCols (aComp (ECIdentity.Rate.bits D.val.val.q))
          (dComp (ECIdentity.Rate.bits D.val.val.q))
          (gComp (ECIdentity.Rate.bits D.val.val.q))) →
        ((encode (mkBranchScalarInput D εIdx)).width : ℝ) ≤
          overhead C (ECIdentity.Rate.bits D.val.val.q) := by
  let I : Type := { p : BigInput × ℕ //
    p.2 < 2 ^ sphereCols (aComp (ECIdentity.Rate.bits p.1.val.val.q))
      (dComp (ECIdentity.Rate.bits p.1.val.val.q))
      (gComp (ECIdentity.Rate.bits p.1.val.val.q)) }
  let X_i : I → Tree := fun i => encode (X_big i.val.1, i.val.2)
  have hsub : TraceCRT.BinaryPT.Sub X_big X_i (fun i => i.val.1) :=
    P.of_raw (P.input X_i).raw.left
  have hε : P X_i (fun i => i.val.2) := P.of_raw (P.input X_i).raw.right
  have hP := P_mkBranchScalarInput hsub hε
  obtain ⟨_, k, hk_run⟩ := hP
  refine ⟨10 * (k : ℝ) + 40, by positivity, fun D εIdx hε_lt => ?_⟩
  let i : I := ⟨(D, εIdx), hε_lt⟩
  have hrun := (hk_run i).out
  have hw_out : (encode (mkBranchScalarInput D εIdx)).width ≤ ((X_i i).width + 2) ^ k := hrun
  have hn900 : 900 ≤ ECIdentity.Rate.bits D.val.val.q := (outerQ0_spec D.val.property).2.1
  have hn4 : 4 ≤ ECIdentity.Rate.bits D.val.val.q := by omega
  have hn1 : 1 < ECIdentity.Rate.bits D.val.val.q := by omega
  set n := ECIdentity.Rate.bits D.val.val.q
  have hXbig : ((X_big D).width : ℝ) ≤ overhead 5 n := X_pad_width_le_overhead D.val
  have hε_w : ((encode εIdx).width : ℝ) ≤ overhead 5 n := by
    have h1 : (encode εIdx).width = εIdx.size + 1 := width_encode_nat εIdx
    have h2 : εIdx.size ≤ sphereCols (aComp n) (dComp n) (gComp n) :=
      Nat.size_le.mpr hε_lt
    have hs_eq : sphereCols (aComp n) (dComp n) (gComp n) =
        sphereCols (SqrtTwelveRate.a n) (SqrtTwelveRate.d n) (SqrtTwelveRate.g n) := by
      rw [aComp_eq, dComp_eq hn1, gComp_eq hn1]
    have hs_le : (sphereCols (SqrtTwelveRate.a n) (SqrtTwelveRate.d n) (SqrtTwelveRate.g n) : ℝ) ≤
        14 * √(n : ℝ) + 5 := sphereCols_le_overhead hn4
    have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
    have h15' : (15 : ℝ) ≤ overhead 3 n := by
      have : (15 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
      exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have h15sq : 15 * √(n : ℝ) ≤ overhead 5 n := by
      calc 15 * √(n : ℝ) ≤ overhead 3 n * overhead 2 n :=
            mul_le_mul h15' (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le
        _ = overhead 5 n := by rw [overhead_mul]; norm_num
    rw [h1]; push_cast
    have : (εIdx.size : ℝ) ≤ (sphereCols (SqrtTwelveRate.a n) (SqrtTwelveRate.d n) (SqrtTwelveRate.g n) : ℝ) := by
      exact_mod_cast (hs_eq ▸ h2)
    linarith
  have hXi_w : ((X_i i).width + 2 : ℝ) ≤ overhead 10 n := by
    have hpair : (X_i i).width = (X_big D).width + (encode εIdx).width + 1 := rfl
    have h4 : (4 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn4 (by decide)
    have h3 : (3 : ℝ) ≤ overhead 5 n := by linarith
    rw [hpair]; push_cast
    calc ((X_big D).width : ℝ) + ((encode εIdx).width : ℝ) + 1 + 2
        ≤ 3 * overhead 5 n := by linarith
      _ ≤ overhead 5 n * overhead 5 n := mul_le_mul_of_nonneg_right h3 (overhead_pos _ _).le
      _ = overhead 10 n := by rw [overhead_mul]; norm_num
  have hpow : (((X_i i).width + 2 : ℕ) : ℝ) ^ k ≤ overhead (10 * (k : ℝ)) n := by
    push_cast
    calc (((X_i i).width : ℝ) + 2) ^ k
        ≤ (overhead 10 n) ^ k := pow_le_pow_left₀ (by positivity) hXi_w k
      _ = overhead (10 * (k : ℝ)) n := overhead_pow 10 n k
  have hcast : ((encode (mkBranchScalarInput D εIdx)).width : ℝ) ≤ (((X_i i).width + 2 : ℕ) : ℝ) ^ k := by
    exact_mod_cast hw_out
  exact (hcast.trans hpow).trans (overhead_mono (by linarith))

end BranchScalars

end Sqrt12.OuterVMKit

#print axioms Sqrt12.OuterVMKit.discardArray_space
#print axioms Sqrt12.OuterVMKit.allocArray_space
#print axioms Sqrt12.OuterVMKit.withSmall_PT
#print axioms Sqrt12.OuterVMKit.withSmall_AoS
#print axioms Sqrt12.OuterVMKit.withSmall_Mem
#print axioms Sqrt12.OuterVMKit.P_mkBranchScalarInput
#print axioms Sqrt12.OuterVMKit.mkBranchScalarInput_valid
#print axioms Sqrt12.OuterVMKit.mkBranchScalarInput_width_le_overhead

