import Sqrt12.CurveSetupPT
import ECSolve.ColumnsBitsTable
import ECSolve.ColumnsBitsGreedy
import ECSolve.ColumnsBitsLadder
import Mathlib.Tactic

/-!
# Branch Preparation & Column Setup in `BinaryPT.P` (`BranchPrepPT`)

Proves `BinaryPT.P` computability for all sphere column setup operations needed by
`OuterMachine`:
1. **`rawCol_P`**: computes `rawCol B Y (e1Cols a d g) d i` in `BinaryPT.P` (with `Small X s`).
2. **`sphereTrials_P`**: computes `sphereTrials C a d g B Y i k` (`Entry K`) in `BinaryPT.P`.
3. **`sphereShifts_P`**: computes `sphereShifts C a d g B Y` (`Fin s → ℕ`) and its list
   representation `sphereShiftsList` in `BinaryPT.P`.
4. **`sphereColumnData_P`**: computes shifted columns `t_i`, entries `(W(t_i), x(t_i), y(t_i))`,
   single units `W(t_i)`, pair units `W(t_i + t_j)`, and destination `nz` oracle
   `sphereNz C t_col v = decide (C.evalW (Pullback.matrix t_col v) ≠ 0)` in `BinaryPT.P`!
5. **`sphereNz_iff`**: proves `sphereNz C t_col v = true ↔ (buildSphereFamily ...).F.W v ≠ 0`!
6. **`denomCommonK_P`**: computes `D₀.1 = denomCommonMemo (familyRingData T) 0 (List.finRange s) nz`
   over `K` in `BinaryPT.P` when `Small X (fun i => 3 ^ (s i))`!
-/

namespace Sqrt12.BranchPrepPT

open Finset ECSolve ECSolve.Primary ECSolve.TraceCRT.BinaryPT
open ECSolve.Columns.Bits
open ECIdentity ECIdentity.Search
open ECIdentity.Uniqueness (axis)
open Sqrt12.ExplicitDenom Sqrt12.CurveNetBridge Sqrt12.CurveNetBridgePT
open Sqrt12.CurveSetupPT

/-! ## Section 1: `BinaryPT.P` for `rawCol`, `sphereTrials`, and `sphereShifts` -/

section SetupPT

private lemma first_apply_zero : Chart.Input.first 0 = 1 := by
  simp [Chart.Input.first, ECIdentity.Uniqueness.axis]

private lemma first_apply_one : Chart.Input.first 1 = 0 := by
  simp [Chart.Input.first, ECIdentity.Uniqueness.axis]

private lemma second_apply_zero : Chart.Input.second 0 = 0 := by
  simp [Chart.Input.second, ECIdentity.Uniqueness.axis]

private lemma second_apply_one : Chart.Input.second 1 = 1 := by
  simp [Chart.Input.second, ECIdentity.Uniqueness.axis]

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  [∀ i, DecidableEq (K i)]

theorem rawCol_P {a d g B Y : I → ℕ}
    (ha : P X a) (hd : P X d) (hg : P X g) (hB : P X B) (hY : P X Y)
    (hsm : Small X (fun i => sphereCols (a i) (d i) (g i))) :
    PF X (fun i (idx : Fin (sphereCols (a i) (d i) (g i))) =>
      rawCol (B i) (Y i) (e1Cols (a i) (d i) (g i)) (d i) idx) := by
  intro J Y' σ hσ idx hidx
  have hM1 : P Y' (fun j => e1Cols (a (σ j)) (d (σ j)) (g (σ j))) :=
    (((hg.pull hσ).nmul (hd.pull hσ)).nadd ((P.const Y' 2).nmul (ha.pull hσ))).nadd (P.const Y' 5)
  have hM1_sm : Small Y' (fun j => e1Cols (a (σ j)) (d (σ j)) (g (σ j))) :=
    (hsm.pull hσ).mono fun j => by unfold sphereCols; omega
  have hval := hidx.finVal
  have hval_sm : Small Y' (fun j => (idx j).val) :=
    (hsm.pull hσ).mono fun j => (idx j).isLt.le
  have hcond := hval.nlt hM1
  have hBpow : P Y' (fun j => ((B (σ j) : ℤ) ^ (idx j).val)) :=
    (hB.pull hσ).intCast.ipow hval hval_sm
  have hsub : P Y' (fun j => (idx j).val - e1Cols (a (σ j)) (d (σ j)) (g (σ j))) :=
    hval.nsub hM1
  have hsub_sm : Small Y' (fun j => (idx j).val - e1Cols (a (σ j)) (d (σ j)) (g (σ j))) :=
    hval_sm.sub _
  have hYpow : P Y' (fun j => ((Y (σ j) : ℤ) ^ ((idx j).val - e1Cols (a (σ j)) (d (σ j)) (g (σ j))))) :=
    (hY.pull hσ).intCast.ipow hsub hsub_sm
  -- `Pack Two` encodes `v : Fin 2 → ℤ` as `(v 1, v 0)`!
  -- `c • first` has `(0, c)`; `c • second` has `(c, 0)`!
  have hfirst : P Y' (fun j => ((((B (σ j) : ℤ) ^ (idx j).val) • Chart.Input.first : Two))) :=
    ((P.const Y' (0 : ℤ)).pair hBpow).of_encode fun j => by
      change encode (0, (B (σ j) : ℤ) ^ (idx j).val) =
        encode ((((B (σ j) : ℤ) ^ (idx j).val) • Chart.Input.first) 1,
                (((B (σ j) : ℤ) ^ (idx j).val) • Chart.Input.first) 0)
      simp [first_apply_zero, first_apply_one]
  have hsecond : P Y' (fun j =>
      ((((Y (σ j) : ℤ) ^ ((idx j).val - e1Cols (a (σ j)) (d (σ j)) (g (σ j)))) • Chart.Input.second : Two))) :=
    (hYpow.pair (P.const Y' (0 : ℤ))).of_encode fun j => by
      change encode ((Y (σ j) : ℤ) ^ ((idx j).val - e1Cols (a (σ j)) (d (σ j)) (g (σ j))), 0) =
        encode ((((Y (σ j) : ℤ) ^ ((idx j).val - e1Cols (a (σ j)) (d (σ j)) (g (σ j)))) • Chart.Input.second) 1,
                (((Y (σ j) : ℤ) ^ ((idx j).val - e1Cols (a (σ j)) (d (σ j)) (g (σ j)))) • Chart.Input.second) 0)
      simp [second_apply_zero, second_apply_one]
  exact (hcond.ite hfirst hsecond).congr fun j => by
    unfold rawCol; rfl

omit [∀ i, DecidableEq (K i)] in
theorem sphereColEntry_P {C : ∀ i, Chart.Input (K i)}
    (hK : PField X K) (hC : P X (fun i => source (C i)))
    {v : I → Two} {k : I → ℕ} (hv : P X v) (hk : P X k) :
    P X (fun i => sphereColEntry (C i) (v i) (k i)) := by
  have he : P X (fun _ => (Chart.Input.first : Two)) :=
    ((P.const X (0 : ℤ)).pair (P.const X (1 : ℤ))).of_encode fun _ => by
      change encode (0, (1 : ℤ)) = encode (Chart.Input.first 1, Chart.Input.first 0)
      simp [first_apply_zero, first_apply_one]
  have ha : P X (fun i => (C i).a) := hC.fst
  have hv_add : P X (fun i => (v i + k i • Chart.Input.first : Two)) := by
    have hv1 : P X (fun i => v i 1) := hv.fst
    have hv0 : P X (fun i => v i 0) := hv.snd
    exact (hv1.pair (hv0.iadd hk.intCast)).of_encode fun i => by
      change encode (v i 1, v i 0 + (k i : ℤ)) =
        encode ((v i + k i • Chart.Input.first) 1, (v i + k i • Chart.Input.first) 0)
      simp [first_apply_zero, first_apply_one]
  exact ECSolve.Columns.Bits.entry hK (fun {_ _ _} h {_} hw => evalW (hK.pull h) (hC.pull h) hw)
    he ha hv_add

omit [∀ i, DecidableEq (K i)] in
theorem sphereTrials_P {C : ∀ i, Chart.Input (K i)} {a d g B Y : I → ℕ}
    (hK : PField X K) (hC : P X (fun i => source (C i)))
    (ha : P X a) (hd : P X d) (hg : P X g) (hB : P X B) (hY : P X Y)
    (hsm : Small X (fun i => sphereCols (a i) (d i) (g i))) :
    PF₂ X (fun i => sphereTrials (C i) (a i) (d i) (g i) (B i) (Y i)) := by
  intro J Y' σ hσ idx k hidx hk
  exact sphereColEntry_P (hK.pull hσ) (hC.pull hσ)
    (rawCol_P ha hd hg hB hY hsm hσ hidx) hk.finVal

theorem offAnchorCols_P {s : I → ℕ} (hs : P X s) (hsm : Small X s) :
    P X (fun i => offAnchorCols (s i)) := by
  unfold offAnchorCols
  exact (hs.finRange hsm).filter fun {_ _ _} _ {_} _ hi =>
    test_not (hi.finVal.eq (P.const _ 0))

/-- Generic `Columns.offset` on `Fin s` in `BinaryPT.P`. -/
theorem finOffset_P {s : I → ℕ}
    {alist : ∀ i, List (Fin (s i) × Columns.Trial (s i))} {j : ∀ i, Fin (s i)}
    (hs : P X s) (ha : P X alist) (hj : P X j) :
    P X (fun i => Columns.offset (alist i) (j i)) := by
  have htr_bd : Bounded X (fun i => Columns.Trial (s i)) :=
    ECSolve.Columns.Bits.trial_bound hs
  refine (ha.foldr_bounded (f := fun i p x => if j i = p.1 then p.2 else x)
    (trialZero X s) ?_ htr_bd).congr fun _ => offset_fold _ _
  intro J Y' σ hσ p x hp hx
  exact ((hj.pull hσ).eq hp.fst).ite hp.snd hx

/-- `Columns.select` on `Fin s` in `BinaryPT.P` (same loop structure as `ColumnsBitsGreedy.select`)! -/
theorem finSelect_P {s : I → ℕ}
    {rows : ∀ i, Fin (s i) → Columns.Trial (s i) → Columns.Entry (K i)}
    {r : ∀ i, Fin (s i)} {xs : ∀ i, List (Fin (s i))}
    (hK : PField X K) (hs : P X s) (hsm : Small X s)
    (hrows : PF₂ X rows) (hr : P X r) (hxs : P X xs) :
    P X (fun i => Columns.select (rows i) (r i) (xs i)) := by
  let st (i : I) (j : ℕ) :=
    Columns.select (rows i) (r i) ((xs i).drop ((xs i).length - j))
  have hfin_bd : Bounded X (fun i => Fin (s i)) := by
    obtain ⟨k, hk⟩ := hs.width
    exact ⟨k, fun i a => (Nat.succ_le_succ (Nat.size_le_size a.isLt.le)).trans (hk i)⟩
  refine (hxs.length.loop (A := fun i _ => List (Fin (s i) × Columns.Trial (s i)))
    hxs.length_small st ?_ ?_ ?_).congr ?_
  · obtain ⟨k, hk⟩ := (hfin_bd.prod (trial_bound hs)).list hxs.length_small
    refine ⟨k, fun i j _ => hk i ⟨st i j, ?_⟩⟩
    unfold st
    rw [select_length, List.length_drop]
    exact Nat.sub_le _ _
  · refine (P.nil (A := fun i => Fin (s i) × Columns.Trial (s i))).congr fun i => ?_
    simp [st, Columns.select]
  · intro J Y' σ hσ j hj hp hv
    let n (t : J) := (xs (σ t)).length - (j t + 1)
    have hn : P Y' n := (hxs.pull hσ).length.nsub hp.succ
    have hl (t : J) : n t < (xs (σ t)).length := by have := hj t; dsimp only [n]; omega
    have hhead : P Y' (fun t => (xs (σ t))[n t]'(hl t)) := (hxs.pull hσ).getElem hn hl
    have htail : P Y' (fun t => (xs (σ t)).drop (n t + 1)) := (hxs.pull hσ).drop hn.succ
    have hold' : P Y' (fun t =>
        ((r (σ t)) :: (xs (σ t)).drop (n t + 1)).map fun j' =>
          (rows (σ t) j' (Columns.offset (st (σ t) (j t)) j')).x) := by
      refine ((hr.pull hσ).cons htail).map fun {L Z τ} g q _ hq => ?_
      have hoff := finOffset_P (hs.pull (hσ.trans g)) (hv.pull g) hq
      have hent : P Z (fun u =>
          let e := rows (σ (τ u)) (q u) (Columns.offset (st (σ (τ u)) (j (τ u))) (q u))
          (e.w, e.x, e.y)) :=
        hrows (hσ.trans g) hq hoff
      exact hent.snd.fst
    have hpick : P Y' (fun t =>
        Columns.pick (rows (σ t) ((xs (σ t))[n t]'(hl t)))
          (((r (σ t)) :: (xs (σ t)).drop (n t + 1)).map fun j' =>
            (rows (σ t) j' (Columns.offset (st (σ t) (j t)) j')).x)) :=
      pick (hK.pull hσ) (hs.pull hσ) (hsm.pull hσ)
        (fun {_ _ _} g {_} hk => hrows (hσ.trans g) (hhead.pull g) hk) hold'
    exact (hhead.pair hpick).cons hv |>.congr fun t => by
      have hdrop : (xs (σ t)).drop (n t) =
          (xs (σ t))[n t]'(hl t) :: (xs (σ t)).drop (n t + 1) :=
        List.drop_eq_getElem_cons (hl t)
      have hsub : (xs (σ t)).length - j t = n t + 1 := by
        have := hj t; dsimp only [n]; omega
      unfold st
      rw [hdrop, Columns.select, hsub]
      rfl
  · intro i
    simp [st]

/-- `sphereShifts C a d g B Y : Fin s → ℕ` is in `BinaryPT.P`! -/
theorem sphereShifts_P {C : ∀ i, Chart.Input (K i)} {a d g B Y : I → ℕ}
    (hK : PField X K) (hC : P X (fun i => source (C i)))
    (ha : P X a) (hd : P X d) (hg : P X g) (hB : P X B) (hY : P X Y)
    (hsm : Small X (fun i => sphereCols (a i) (d i) (g i))) :
    PF X (fun i => sphereShifts (C i) (a i) (d i) (g i) (B i) (Y i)) := by
  have hs : P X (fun i => sphereCols (a i) (d i) (g i)) :=
    ((((hg.nmul hd).nadd ((P.const X 2).nmul ha)).nadd (P.const X 5)).nadd hd)
  have hrows : PF₂ X (fun i => sphereTrials (C i) (a i) (d i) (g i) (B i) (Y i)) :=
    fun {_ _ _} hσ {_ _} hidx hk => sphereTrials_P hK hC ha hd hg hB hY hsm hσ hidx hk
  have ho : P X (fun i => (⟨0, sphereCols_pos (a i) (d i) (g i)⟩ : Fin (sphereCols (a i) (d i) (g i)))) :=
    (P.const X 0).finMk (fun i => sphereCols_pos (a i) (d i) (g i))
  have hxs := offAnchorCols_P hs hsm
  have hsel := finSelect_P (rows := fun i => sphereTrials (C i) (a i) (d i) (g i) (B i) (Y i))
    hK hs hsm (fun {_ _ _} hσ {_ _} hidx hk => hrows hσ hidx hk) ho hxs
  intro J Y' σ hσ idx hidx
  have hoff := finOffset_P (hs.pull hσ) (hsel.pull hσ) hidx
  exact hoff.finVal

/-! ## Section 2: Shifted Columns, Normalization Units, & Short-Vector `nz` Oracle in `BinaryPT.P` -/

/-- Shifted column vector `t_col i = rawCol i + sh i • first` (`Fin 2 → ℤ`). -/
def sphereShiftedCol {K : Type*} [Field K] [DecidableEq K] (C : Chart.Input K)
    (a d g B Y : ℕ) (i : Fin (sphereCols a d g)) : Two :=
  ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) ⟨0, sphereCols_pos a d g⟩
    (sphereShifts C a d g B Y) i

theorem sphereShiftedCol_P {C : ∀ i, Chart.Input (K i)} {a d g B Y : I → ℕ}
    (hK : PField X K) (hC : P X (fun i => source (C i)))
    (ha : P X a) (hd : P X d) (hg : P X g) (hB : P X B) (hY : P X Y)
    (hsm : Small X (fun i => sphereCols (a i) (d i) (g i))) :
    PF X (fun i => sphereShiftedCol (C i) (a i) (d i) (g i) (B i) (Y i)) := by
  intro J Y' σ hσ idx hidx
  have hraw := rawCol_P ha hd hg hB hY hsm hσ hidx
  have hsh := sphereShifts_P hK hC ha hd hg hB hY hsm hσ hidx
  have hv1 : P Y' (fun j => rawCol (B (σ j)) (Y (σ j)) (e1Cols (a (σ j)) (d (σ j)) (g (σ j))) (d (σ j)) (idx j) 1) :=
    hraw.fst
  have hv0 : P Y' (fun j => rawCol (B (σ j)) (Y (σ j)) (e1Cols (a (σ j)) (d (σ j)) (g (σ j))) (d (σ j)) (idx j) 0) :=
    hraw.snd
  exact (hv1.pair (hv0.iadd hsh.intCast)).of_encode fun j => by
    have hraw0 : rawCol (B (σ j)) (Y (σ j)) (e1Cols (a (σ j)) (d (σ j)) (g (σ j))) (d (σ j))
        ⟨0, sphereCols_pos (a (σ j)) (d (σ j)) (g (σ j))⟩ = Chart.Input.first := by
      simp [rawCol, e1Cols_pos]
    change encode (rawCol _ _ _ _ (idx j) 1, rawCol _ _ _ _ (idx j) 0 + (sphereShifts _ _ _ _ _ _ (idx j) : ℤ)) =
      encode (sphereShiftedCol _ _ _ _ _ _ (idx j) 1, sphereShiftedCol _ _ _ _ _ _ (idx j) 0)
    unfold sphereShiftedCol ECIdentity.Digits.shift
    rw [hraw0]
    simp [first_apply_zero, first_apply_one]

/-- Destination nonvanishing test `sphereNz C a d g B Y v`:
evaluates `decide (C.evalW (Pullback.matrix t_col v) ≠ 0)`. -/
def sphereNz {K : Type*} [Field K] [DecidableEq K] (C : Chart.Input K)
    (a d g B Y : ℕ) (v : Fin (sphereCols a d g) → ℤ) : Bool :=
  decide (C.evalW (Pullback.matrix (sphereShiftedCol C a d g B Y) v) ≠ 0)

theorem sphereNz_iff {B_pres : Presentation}
    (C : Chart.Input B_pres.K) {z₂ : Fin 2 → B_pres.K} (hz₂ : Chart.Seeds z₂ 0)
    (h : C.curve.Δ ≠ 0) (hl : Long C.P)
    (a d g B Y : ℕ) (hord : 12 * sphereCols a d g + 6 < addOrderOf C.P)
    (hq : 2 * sphereCols a d g + 4 ≤ B_pres.q) (v : Fin (sphereCols a d g) → ℤ) :
    sphereNz C a d g B Y v = true ↔
      (buildSphereFamily C hz₂ h hl a d g B Y hord hq).F.W v ≠ 0 := by
  unfold sphereNz buildSphereFamily
  dsimp only
  rw [decide_eq_true_eq, C.evalW_eq hz₂]
  exact not_congr (Columns.zero_iff (C.frame hz₂) _ _ v).symm

/-- Evaluates `Pullback.matrix (sphereShiftedCol ...) (List.getD vList i 0)` as a pair `(y, x) : ℤ × ℤ`
in `BinaryPT.P` (when `Small X s`), so `sphereNz` on any packed list vector `vList : List ℤ` is `BinaryPT.P`! -/
def evalMatrixList {K : Type*} [Field K] [DecidableEq K] (C : Chart.Input K)
    (a d g B Y : ℕ) (vList : List ℤ) : Two :=
  let s := sphereCols a d g
  (List.finRange s).foldl (fun acc i =>
    acc + (vList.getD i.val 0) • sphereShiftedCol C a d g B Y i) 0

theorem evalMatrixList_eq {K : Type*} [Field K] [DecidableEq K] (C : Chart.Input K)
    (a d g B Y : ℕ) (v : Fin (sphereCols a d g) → ℤ) :
    evalMatrixList C a d g B Y (List.ofFn v) =
      Pullback.matrix (sphereShiftedCol C a d g B Y) v := by
  unfold evalMatrixList
  have hfold : ∀ (l : List (Fin (sphereCols a d g))) (init : Two),
      l.foldl (fun acc i => acc + ((List.ofFn v).getD i.val 0) • sphereShiftedCol C a d g B Y i) init =
      init + (l.map fun i => v i • sphereShiftedCol C a d g B Y i).sum := by
    intro l init
    induction l generalizing init with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      have hget : (List.ofFn v).getD a.val 0 = v a := by
        simp [List.getD_eq_getElem?_getD, a.isLt]
      rw [hget]; abel
  rw [hfold, zero_add]
  change (List.map (fun i => v i • sphereShiftedCol C a d g B Y i) (List.finRange _)).sum =
    ∑ i : Fin (sphereCols a d g), v i • sphereShiftedCol C a d g B Y i
  rw [← Fin.sum_univ_def]

/-- Sum of a `List ℤ` in `BinaryPT.P`. -/
private theorem listIntSum_P {xs : I → List ℤ} (hxs : P X xs) :
    P X (fun i => (xs i).sum) := by
  have hfold_eq : ∀ (l : List ℤ) (acc : ℤ), l.foldl (· + ·) acc = acc + l.sum := by
    intro l acc
    induction l generalizing acc with
    | nil => simp
    | cons a rest ih => simp [ih, add_assoc]
  have hnatAbs_le : ∀ (l : List ℤ), l.sum.natAbs ≤ l.length * 2 ^ (encode l).width := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.sum_cons, List.length_cons]
      have ha : a.natAbs ≤ 2 ^ (encode (a :: rest)).width := by
        have h1 : a.natAbs < 2 ^ a.natAbs.size := Nat.lt_size_self a.natAbs
        have h2 : a.natAbs.size ≤ (encode a).width := by
          rw [width_encode_int]; omega
        have h3 : (encode a).width ≤ (encode (a :: rest)).width := by
          rw [width_encode_cons]; omega
        exact (Nat.le_of_lt h1).trans (Nat.pow_le_pow_right (by decide) (h2.trans h3))
      have hrest_w : (encode rest).width ≤ (encode (a :: rest)).width := by
        rw [width_encode_cons]; omega
      have hrest : rest.sum.natAbs ≤ rest.length * 2 ^ (encode (a :: rest)).width :=
        ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hrest_w))
      calc (a + rest.sum).natAbs
          ≤ a.natAbs + rest.sum.natAbs := Int.natAbs_add_le _ _
        _ ≤ 2 ^ (encode (a :: rest)).width + rest.length * 2 ^ (encode (a :: rest)).width := by omega
        _ = (rest.length + 1) * 2 ^ (encode (a :: rest)).width := by ring
  refine (hxs.foldl_of_step (z := fun _ => (0 : ℤ)) (f := fun _ a b => a + b)
    (P.const X (0 : ℤ))
    (fun _ _ _ _ hb ha => hb.iadd ha) ?_).congr fun i => by
      rw [hfold_eq, zero_add]
  obtain ⟨k, hk⟩ := hxs.width
  refine ⟨k + 3, fun i j _ => ?_⟩
  rw [hfold_eq, zero_add]
  set sub := (xs i).take j
  have hsub_w : (encode sub).width ≤ (encode (xs i)).width := by
    have htake : ∀ (l : List ℤ) (n : ℕ), (encode (l.take n)).width ≤ (encode l).width := by
      intro l n
      induction l generalizing n with
      | nil => simp
      | cons a r ih =>
        cases n with
        | zero =>
          simp only [List.take_zero]
          have : (encode ([] : List ℤ)).width = 1 := rfl
          rw [this, width_encode_cons]; omega
        | succ n' =>
          simp only [List.take_succ_cons, width_encode_cons]
          have := ih n'; omega
    exact htake (xs i) j
  have hlen : sub.length ≤ (encode sub).width := length_le_width_encode sub
  have habs : sub.sum.natAbs ≤ 2 ^ (2 * (encode (xs i)).width) := by
    calc sub.sum.natAbs
        ≤ sub.length * 2 ^ (encode sub).width := hnatAbs_le sub
      _ ≤ 2 ^ (encode sub).width * 2 ^ (encode sub).width :=
          Nat.mul_le_mul_right _ (hlen.trans (Nat.le_of_lt (Nat.lt_two_pow_self)))
      _ = 2 ^ (2 * (encode sub).width) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ (2 * (encode (xs i)).width) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsize : sub.sum.natAbs.size ≤ 2 * (encode (xs i)).width + 1 := by
    by_cases h0 : sub.sum.natAbs = 0
    · simp [h0]
    · exact Nat.size_le.mpr (habs.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hwi : (encode sub.sum).width ≤ 2 * (encode (xs i)).width + 6 := by
    rw [width_encode_int]
    have hbool : (decide (sub.sum < 0)).toNat ≤ 1 := by
      cases decide (sub.sum < 0) <;> decide
    omega
  have hxi : (encode (xs i)).width ≤ ((X i).width + 2) ^ k := hk i
  have hbase : 2 ≤ (X i).width + 2 := by omega
  have hpow : ((X i).width + 2) ^ (k + 3) = ((X i).width + 2) ^ k * ((X i).width + 2) ^ 3 := by
    rw [pow_add]
  have h8 : 8 ≤ ((X i).width + 2) ^ 3 := by
    have : 2 ^ 3 ≤ ((X i).width + 2) ^ 3 := Nat.pow_le_pow_left hbase 3
    omega
  have h1 : 1 ≤ ((X i).width + 2) ^ k := Nat.one_le_pow _ _ (by omega)
  calc (encode sub.sum).width
      ≤ 2 * (encode (xs i)).width + 6 := hwi
    _ ≤ 2 * ((X i).width + 2) ^ k + 6 * ((X i).width + 2) ^ k := by omega
    _ = ((X i).width + 2) ^ k * 8 := by ring
    _ ≤ ((X i).width + 2) ^ k * ((X i).width + 2) ^ 3 := Nat.mul_le_mul_left _ h8
    _ = ((X i).width + 2) ^ (k + 3) := hpow.symm

theorem evalMatrixList_P {C : ∀ i, Chart.Input (K i)} {a d g B Y : I → ℕ}
    {vList : I → List ℤ}
    (hK : PField X K) (hC : P X (fun i => source (C i)))
    (ha : P X a) (hd : P X d) (hg : P X g) (hB : P X B) (hY : P X Y)
    (hsm : Small X (fun i => sphereCols (a i) (d i) (g i)))
    (hv : P X vList) :
    P X (fun i => evalMatrixList (C i) (a i) (d i) (g i) (B i) (Y i) (vList i)) := by
  have hs : P X (fun i => sphereCols (a i) (d i) (g i)) :=
    ((((hg.nmul hd).nadd ((P.const X 2).nmul ha)).nadd (P.const X 5)).nadd hd)
  have hfin := hs.finRange hsm
  -- Compute the `List Two` of summands `vList[i] • t_col i`, then sum its two coordinates!
  have hterms : P X (fun i =>
      (List.finRange (sphereCols (a i) (d i) (g i))).map fun idx =>
        (vList i).getD idx.val 0 • sphereShiftedCol (C i) (a i) (d i) (g i) (B i) (Y i) idx) := by
    refine hfin.map fun {J Y' τ} hτ idx _ hidx => ?_
    have hc := (hv.pull hτ).listGetD hidx.finVal (P.const Y' (0 : ℤ))
    have hcol := sphereShiftedCol_P hK hC ha hd hg hB hY hsm hτ hidx
    exact ((hc.imul hcol.fst).pair (hc.imul hcol.snd)).of_encode fun j => by
      change encode ((vList (τ j)).getD (idx j).val 0 * sphereShiftedCol _ _ _ _ _ _ (idx j) 1,
                     (vList (τ j)).getD (idx j).val 0 * sphereShiftedCol _ _ _ _ _ _ (idx j) 0) =
        encode (((vList (τ j)).getD (idx j).val 0 • sphereShiftedCol _ _ _ _ _ _ (idx j)) 1,
                ((vList (τ j)).getD (idx j).val 0 • sphereShiftedCol _ _ _ _ _ _ (idx j)) 0)
      simp
  have hsum1 : P X (fun i =>
      ((List.finRange (sphereCols (a i) (d i) (g i))).map fun idx =>
        ((vList i).getD idx.val 0 • sphereShiftedCol (C i) (a i) (d i) (g i) (B i) (Y i) idx) 1).sum) := by
    have h1 := hterms.map (f := fun _ (p : Two) => p 1) fun {_ _ _} _ {_} _ hp => hp.fst
    exact (listIntSum_P h1).congr fun i => by simp [List.map_map, Function.comp_def]
  have hsum0 : P X (fun i =>
      ((List.finRange (sphereCols (a i) (d i) (g i))).map fun idx =>
        ((vList i).getD idx.val 0 • sphereShiftedCol (C i) (a i) (d i) (g i) (B i) (Y i) idx) 0).sum) := by
    have h0 := hterms.map (f := fun _ (p : Two) => p 0) fun {_ _ _} _ {_} _ hp => hp.snd
    exact (listIntSum_P h0).congr fun i => by simp [List.map_map, Function.comp_def]
  exact (hsum1.pair hsum0).of_encode fun i => by
    have hfold_coord : ∀ (k : Fin 2) (l : List (Fin (sphereCols (a i) (d i) (g i)))) (init : Two),
        (l.foldl (fun acc idx => acc + (vList i).getD idx.val 0 •
          sphereShiftedCol (C i) (a i) (d i) (g i) (B i) (Y i) idx) init) k =
        init k + (l.map fun idx =>
          ((vList i).getD idx.val 0 • sphereShiftedCol (C i) (a i) (d i) (g i) (B i) (Y i) idx) k).sum := by
      intro k l init
      induction l generalizing init with
      | nil => simp
      | cons x xs ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Pi.add_apply]
        ring
    unfold evalMatrixList
    change encode (_, _) =
      encode (((List.finRange _).foldl (fun (acc : Two) idx => acc + (vList i).getD idx.val 0 •
        sphereShiftedCol (C i) (a i) (d i) (g i) (B i) (Y i) idx) (0 : Two)) 1,
              ((List.finRange _).foldl (fun (acc : Two) idx => acc + (vList i).getD idx.val 0 •
        sphereShiftedCol (C i) (a i) (d i) (g i) (B i) (Y i) idx) (0 : Two)) 0)
    rw [hfold_coord 1, hfold_coord 0]
    simp

/-- `sphereNz` evaluated on any list-encoded vector `vList : List ℤ` is in `BinaryPT.P`! -/
theorem sphereNzList_P {C : ∀ i, Chart.Input (K i)} {a d g B Y : I → ℕ}
    {vList : I → List ℤ}
    (hK : PField X K) (hC : P X (fun i => source (C i)))
    (ha : P X a) (hd : P X d) (hg : P X g) (hB : P X B) (hY : P X Y)
    (hsm : Small X (fun i => sphereCols (a i) (d i) (g i)))
    (hv : P X vList) :
    P X (fun i => decide ((C i).evalW (evalMatrixList (C i) (a i) (d i) (g i) (B i) (Y i) (vList i)) ≠ 0)) := by
  have hm := evalMatrixList_P hK hC ha hd hg hB hY hsm hv
  have hw := evalW hK hC hm
  exact (test_not (hK.isZero hw)).congr fun i => by simp

/-- Column single units `W(t_i)` and pair units `W(t_i + t_j)` and marked `(x(t_i), y(t_i))`
are ALL in `BinaryPT.P`! -/
theorem sphereEntries_P {C : ∀ i, Chart.Input (K i)} {a d g B Y : I → ℕ}
    (hK : PField X K) (hC : P X (fun i => source (C i)))
    (ha : P X a) (hd : P X d) (hg : P X g) (hB : P X B) (hY : P X Y)
    (hsm : Small X (fun i => sphereCols (a i) (d i) (g i))) :
    PF X (fun i (idx : Fin (sphereCols (a i) (d i) (g i))) =>
      Columns.entry (C i).evalW Chart.Input.first (C i).a
        (sphereShiftedCol (C i) (a i) (d i) (g i) (B i) (Y i) idx)) := by
  intro J Y' σ hσ idx hidx
  have hcol := sphereShiftedCol_P hK hC ha hd hg hB hY hsm hσ hidx
  exact (sphereColEntry_P (hK.pull hσ) (hC.pull hσ) hcol (P.const Y' 0)).congr fun j => by
    simp [sphereColEntry]

theorem spherePairUnit_P {C : ∀ i, Chart.Input (K i)} {a d g B Y : I → ℕ}
    (hK : PField X K) (hC : P X (fun i => source (C i)))
    (ha : P X a) (hd : P X d) (hg : P X g) (hB : P X B) (hY : P X Y)
    (hsm : Small X (fun i => sphereCols (a i) (d i) (g i))) :
    PF₂ X (fun i (idx₁ idx₂ : Fin (sphereCols (a i) (d i) (g i))) =>
      (C i).evalW (sphereShiftedCol (C i) (a i) (d i) (g i) (B i) (Y i) idx₁ +
                   sphereShiftedCol (C i) (a i) (d i) (g i) (B i) (Y i) idx₂)) := by
  intro J Y' σ hσ idx₁ idx₂ h1 h2
  have hc1 := sphereShiftedCol_P hK hC ha hd hg hB hY hsm hσ h1
  have hc2 := sphereShiftedCol_P hK hC ha hd hg hB hY hsm hσ h2
  have hadd : P Y' (fun j =>
      (sphereShiftedCol (C (σ j)) (a (σ j)) (d (σ j)) (g (σ j)) (B (σ j)) (Y (σ j)) (idx₁ j) +
       sphereShiftedCol (C (σ j)) (a (σ j)) (d (σ j)) (g (σ j)) (B (σ j)) (Y (σ j)) (idx₂ j) : Two)) :=
    ((hc1.fst.iadd hc2.fst).pair (hc1.snd.iadd hc2.snd)).of_encode fun j => by
      change encode (_ + _, _ + _) =
        encode ((sphereShiftedCol (C (σ j)) (a (σ j)) (d (σ j)) (g (σ j)) (B (σ j)) (Y (σ j)) (idx₁ j) +
                 sphereShiftedCol (C (σ j)) (a (σ j)) (d (σ j)) (g (σ j)) (B (σ j)) (Y (σ j)) (idx₂ j) : Two) 1,
                (sphereShiftedCol (C (σ j)) (a (σ j)) (d (σ j)) (g (σ j)) (B (σ j)) (Y (σ j)) (idx₁ j) +
                 sphereShiftedCol (C (σ j)) (a (σ j)) (d (σ j)) (g (σ j)) (B (σ j)) (Y (σ j)) (idx₂ j) : Two) 0)
      simp
  exact evalW (hK.pull hσ) (hC.pull hσ) hadd

end SetupPT

end Sqrt12.BranchPrepPT

#print axioms Sqrt12.BranchPrepPT.rawCol_P
#print axioms Sqrt12.BranchPrepPT.sphereShifts_P
#print axioms Sqrt12.BranchPrepPT.sphereShiftedCol_P
#print axioms Sqrt12.BranchPrepPT.sphereNz_iff
#print axioms Sqrt12.BranchPrepPT.sphereNzList_P
#print axioms Sqrt12.BranchPrepPT.sphereEntries_P
#print axioms Sqrt12.BranchPrepPT.spherePairUnit_P
