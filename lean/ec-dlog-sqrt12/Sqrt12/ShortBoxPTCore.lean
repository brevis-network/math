import Sqrt12.ShortBoxMath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable `BinaryPT.P` Short-Box Solver & Certified Cursor (`ShortBoxPT`)

Builds on `Sqrt12.ShortBoxMath` to provide the complete executable, space-optimal
`BinaryPT.P` ShortBox solver for Section 9.1 / Lemma 9.2:

1. **Executable budgets & single-leaf evaluator (`sbEvalLeaf`):**
   Combines `DampedFilterPT.approxProdCoeff` and `DampedFilterPT.evalQuadGaussAffine`
   with `ShortBoxMath.sbQuadMat/Lin/Const`, `sbPhaseMat/Lin/Const`, and `sbSignZ`.
2. **`BinaryPT.P` complexity proofs (`P.shortBoxSchedule`, `P.sbEvalLeaf`, `P.sbCursorStep`):**
   Proves every stage of the ShortBox cursor executes in deterministic polynomial time
   (`BinaryPT.P`) with uniform state-width bounds across all iterations.
3. **Certified cursor accuracy (`sbCursor_correct`):**
   Iterating `sbCursorStep` for `sbTotalSteps spec` ticks visits every
   `(e0Mask, branchDigits, termVec, freqDigits)` tuple exactly once and produces
   `sbCursorResult spec finalCur` within complex absolute error `≤ 1 / 2 ^ spec.M_sb`
   of `shortBoxExactSum spec`.
4. **Polynomial-in-`2^(4*totalDim)` & `B₀` step-count bound (`sbTotalSteps_le`):**
   Proves `sbTotalSteps spec ≤ C_sb * (2 ^ (4 * spec.totalDim) + spec.B₀ + 2) ^ k_sb`
   via the convergent geometric product `∏_{r < ℓ} A_r^6` and `ℓ = O(log log B₀)`.
-/

namespace Sqrt12.ShortBoxPT

open Finset Complex Real Matrix
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Integral.Program
open ECIdentity.ShortWindow
open Sqrt12.PTKit Sqrt12.DampedFilter Sqrt12.ApproxPT Sqrt12.VoronoiCVPPT
open Sqrt12.GramEvalPT Sqrt12.QuadGaussPT Sqrt12.QuadraticGauss
open Sqrt12.ShellWeightPT Sqrt12.NodeTypes Sqrt12.DampedFilterPT Sqrt12.ShortBoxMath
open Sqrt12.ModularShell

lemma nat_size_le_self (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

/-! ## Section 1: Executable Budgets, `sbEvalLeaf`, and `ShortBoxCursor` -/

/-- List of all `2*depth + 2` cutoffs `m_j` for `spec`. -/
def sbCutoffsList (spec : ShortBoxSpec) : List ℕ :=
  List.ofFn (sbCutoffAt spec)

/-- List of all `2*depth + 2` damped-filter periods `L_j' = 8 * h * (m_j + 1)`. -/
def sbPeriodsList (spec : ShortBoxSpec) : List ℕ :=
  List.ofFn (DampedFilter.period spec.numConstraints (sbCutoffAt spec))

/-- Bit-size upper bound `≥ 1` on every integer entry of `sbWeightTables spec`. -/
def sbWeightBits (spec : ShortBoxSpec) : ℕ :=
  ((sbWeightTables spec).map fun tbl =>
    (tbl.map fun w => w.natAbs.size).foldl max 0).foldl max 1

/-- Bit-size upper bound on the number of branches `(e0Mask, branchDigits, termVec)`. -/
def sbLogNumBranches (spec : ShortBoxSpec) : ℕ :=
  spec.m_x + 2 * spec.depth * spec.m_x + spec.m_x * (32 * (2 + spec.finalW)).size

/-- Bit-size upper bound on the damped-filter frequency product `(sbPeriodsList spec).prod`. -/
def sbLogNumFreqs (spec : ShortBoxSpec) : ℕ :=
  ((sbPeriodsList spec).map Nat.size).sum

/-- Bit-size upper bound on the total number of `(branch, freq)` leaves. -/
def sbLogTotalSteps (spec : ShortBoxSpec) : ℕ :=
  sbLogNumBranches spec + sbLogNumFreqs spec

/-- Damping parameter `P_f` for the ShortBox damped-congruence expansion. -/
def sbPf (spec : ShortBoxSpec) : ℕ :=
  1 + spec.M_sb + sbLogNumBranches spec + sbMassBits spec + sbWeightBits spec + 4

/-- Bit-size upper bound on `‖prodCoeff‖` for a single frequency tuple. -/
def sbLogCoeffNorm (spec : ShortBoxSpec) : ℕ :=
  spec.numConstraints * (5 * sbPf spec + sbWeightBits spec)

/-- Target accuracy bit-precision for each leaf factor (`approxProdCoeff` and `evalQuadGaussAffine`). -/
def sbLeafPrec (spec : ShortBoxSpec) : ℕ :=
  spec.M_sb + sbLogTotalSteps spec + max (sbMassBits spec) (sbLogCoeffNorm spec) + 10

/-- Internal axis precision for `approxProdCoeff`. -/
def sbLeafQAxis (spec : ShortBoxSpec) : ℕ :=
  sbLeafPrec spec + spec.numConstraints * (5 * sbPf spec + sbWeightBits spec + 2) +
    spec.numConstraints.size + 4

/-- Fixed dyadic rounding precision for each leaf and the running complex accumulator. -/
def sbAccPrec (spec : ShortBoxSpec) : ℕ :=
  spec.M_sb + sbLogTotalSteps spec + 8

/-- Single-leaf evaluator for one `(e0Mask, branchDigits, termVec, freqDigits)` tuple. -/
def sbEvalLeaf (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec freqDigits : List ℕ) :
    ℚ × ℚ :=
  let cHat := approxProdCoeff (sbPf spec) (sbPeriodsList spec) (sbCutoffsList spec)
    (sbWeightTables spec) freqDigits (sbWeightBits spec) (sbLeafQAxis spec) (sbLeafPrec spec)
  let gHat := evalQuadGaussAffine
    (sbQuadMat spec (sbPf spec) e0Mask branchDigits termVec)
    (sbQuadLin spec (sbPf spec) e0Mask branchDigits termVec)
    (sbQuadConst spec (sbPf spec) e0Mask branchDigits termVec)
    (sbPhaseMat spec e0Mask branchDigits termVec freqDigits)
    (sbPhaseLin spec e0Mask branchDigits termVec freqDigits)
    (sbPhaseConst spec e0Mask branchDigits termVec freqDigits)
    (sbLeafPrec spec)
  let sgn : ℚ := (sbSignZ spec.m_x spec.depth e0Mask branchDigits : ℚ)
  dyadicRoundPair (cScale sgn (cMul cHat gHat)) (sbAccPrec spec)

/-- Flat, `Pack`-encoded state of the space-optimal ShortBox cursor. -/
structure ShortBoxCursor where
  e0Mask : ℕ
  branchDigits : List ℕ
  termVec : List ℕ
  freqDigits : List ℕ
  acc : ℚ × ℚ
  deriving DecidableEq

instance : Pack ShortBoxCursor where
  encode c := encode ((c.e0Mask, c.branchDigits), (c.termVec, (c.freqDigits, c.acc)))

/-- Initial ShortBox cursor state at index `0` with accumulator `0`. -/
def sbCursorInit (spec : ShortBoxSpec) : ShortBoxCursor :=
  { e0Mask := 0
    branchDigits := List.replicate (spec.depth * spec.m_x) 0
    termVec := List.replicate spec.m_x 0
    freqDigits := odometerZero (sbPeriodsList spec)
    acc := cZero }

/-- One tick of the ShortBox cursor: evaluates the current leaf, accumulates it with
fixed-precision dyadic rounding, and advances `(freqDigits, termVec, branchDigits, e0Mask)`.
Returns `(true, nextCur)` if more leaves remain, or `(false, finalCur)` on completion. -/
def sbCursorStep (spec : ShortBoxSpec) (cur : ShortBoxCursor) : Bool × ShortBoxCursor :=
  let leaf := sbEvalLeaf spec cur.e0Mask cur.branchDigits cur.termVec cur.freqDigits
  let acc' := dyadicRoundPair (cAdd cur.acc leaf) (sbAccPrec spec)
  let (okF, freq') := odometerNext (sbPeriodsList spec) cur.freqDigits
  if okF then
    (true, { cur with freqDigits := freq', acc := acc' })
  else
    let freq0 := odometerZero (sbPeriodsList spec)
    let (okU, u') := termVecNext spec.m_x (spec.m_x * spec.finalW ^ 2) cur.termVec
    if okU then
      (true, { cur with termVec := u', freqDigits := freq0, acc := acc' })
    else
      let u0 := List.replicate spec.m_x 0
      let (okBr, br') := odometerNext (List.replicate (spec.depth * spec.m_x) 3) cur.branchDigits
      if okBr then
        (true, { cur with branchDigits := br', termVec := u0, freqDigits := freq0, acc := acc' })
      else
        let br0 := List.replicate (spec.depth * spec.m_x) 0
        if cur.e0Mask + 1 < 2 ^ spec.m_x then
          (true, { cur with e0Mask := cur.e0Mask + 1, branchDigits := br0, termVec := u0,
                            freqDigits := freq0, acc := acc' })
        else
          (false, { cur with e0Mask := 0, branchDigits := br0, termVec := u0,
                             freqDigits := freq0, acc := acc' })

/-- Final division by `sbDenProd spec` and dyadic rounding to `M_sb + 3` bits. -/
def sbCursorResult (spec : ShortBoxSpec) (cur : ShortBoxCursor) : ℚ × ℚ :=
  dyadicRoundPair (cDivReal cur.acc (sbDenProd spec : ℚ)) (spec.M_sb + 3)

/-- Exact total number of ticks executed by `sbCursorStep` on `spec`. -/
noncomputable def sbTotalSteps (spec : ShortBoxSpec) : ℕ :=
  2 ^ spec.m_x * 3 ^ (spec.depth * spec.m_x) *
    (terminalPoints (Fin spec.m_x) ((spec.m_x * spec.finalW ^ 2 : ℕ) : ℤ)).card *
    (sbPeriodsList spec).prod

/-- Iterated execution of `sbCursorStep` starting from `(true, sbCursorInit spec)`. -/
def sbCursorRun (spec : ShortBoxSpec) : ℕ → Bool × ShortBoxCursor
  | 0 => (true, sbCursorInit spec)
  | n + 1 => sbCursorStep spec (sbCursorRun spec n).2

/-! ### Basic Structural & Budget Lemmas -/

lemma foldl_max_ge_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left a x).trans (ih (max a x))

lemma foldl_max_ge_mem {l : List ℕ} {a x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (le_max_right a x).trans (foldl_max_ge_init ys (max a x))
    · exact ih hmem

theorem sbWeightBits_ge_one (spec : ShortBoxSpec) : 1 ≤ sbWeightBits spec :=
  foldl_max_ge_init _ 1

theorem sbWeightTables_abs_le (spec : ShortBoxSpec) (j : Fin spec.numConstraints) (v : ℕ) :
    |((sbWeightTables spec).getD j.val []).getD v 0| ≤ (2 : ℤ) ^ sbWeightBits spec := by
  have hj_len : j.val < (sbWeightTables spec).length := by
    rw [sbWeightTables_length]; exact j.isLt
  have htbl_mem : (sbWeightTables spec).getD j.val [] ∈ sbWeightTables spec := by
    rw [List.getD_eq_getElem _ _ hj_len]; exact List.getElem_mem hj_len
  set tbl := (sbWeightTables spec).getD j.val []
  by_cases hv : v < tbl.length
  · have hw_mem : tbl.getD v 0 ∈ tbl := by
      rw [List.getD_eq_getElem _ _ hv]; exact List.getElem_mem hv
    have hsz1 : (tbl.getD v 0).natAbs.size ≤ (tbl.map fun w => w.natAbs.size).foldl max 0 :=
      foldl_max_ge_mem (List.mem_map.mpr ⟨_, hw_mem, rfl⟩)
    have hsz2 : (tbl.map fun w => w.natAbs.size).foldl max 0 ≤ sbWeightBits spec :=
      foldl_max_ge_mem (List.mem_map.mpr ⟨tbl, htbl_mem, rfl⟩)
    have hlt : (tbl.getD v 0).natAbs < 2 ^ sbWeightBits spec :=
      (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (hsz1.trans hsz2))
    have hcast : |tbl.getD v 0| = ((tbl.getD v 0).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    rw [hcast]
    exact_mod_cast hlt.le
  · rw [List.getD_eq_default _ _ (by omega), abs_zero]
    positivity

theorem sbCutoffsList_length (spec : ShortBoxSpec) :
    (sbCutoffsList spec).length = spec.numConstraints := by
  simp [sbCutoffsList]

theorem sbPeriodsList_length (spec : ShortBoxSpec) :
    (sbPeriodsList spec).length = spec.numConstraints := by
  simp [sbPeriodsList]

theorem sbCutoffsList_getD (spec : ShortBoxSpec) (j : Fin spec.numConstraints) :
    (sbCutoffsList spec).getD j.val 0 = sbCutoffAt spec j := by
  rw [List.getD_eq_getElem _ _ (by rw [sbCutoffsList_length]; exact j.isLt)]
  simp [sbCutoffsList]

theorem sbPeriodsList_getD (spec : ShortBoxSpec) (j : Fin spec.numConstraints) :
    (sbPeriodsList spec).getD j.val 1 = DampedFilter.period spec.numConstraints (sbCutoffAt spec) j := by
  rw [List.getD_eq_getElem _ _ (by rw [sbPeriodsList_length]; exact j.isLt)]
  simp [sbPeriodsList]

theorem sbPeriodsList_pos (spec : ShortBoxSpec) :
    ∀ r ∈ sbPeriodsList spec, 0 < r := by
  intro r hr
  simp only [sbPeriodsList, List.mem_ofFn] at hr
  obtain ⟨j, rfl⟩ := hr
  exact DampedFilter.period_pos (by unfold ShortBoxSpec.numConstraints; omega) _ j

theorem sbPeriodsList_prod_pos (spec : ShortBoxSpec) :
    0 < (sbPeriodsList spec).prod := by
  suffices ∀ l : List ℕ, (∀ r ∈ l, 0 < r) → 0 < l.prod from this _ (sbPeriodsList_pos spec)
  intro l hpos
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.prod_cons]
    exact Nat.mul_pos (hpos a List.mem_cons_self) (ih fun r hr => hpos r (List.mem_cons_of_mem _ hr))

theorem sbPeriodsList_prod_eq_fin (spec : ShortBoxSpec) :
    (sbPeriodsList spec).prod = ∏ j : Fin spec.numConstraints,
      DampedFilter.period spec.numConstraints (sbCutoffAt spec) j := by
  unfold sbPeriodsList
  rw [List.prod_ofFn]

theorem sbPeriodsList_prod_le_two_pow (spec : ShortBoxSpec) :
    (sbPeriodsList spec).prod ≤ 2 ^ sbLogNumFreqs spec := by
  unfold sbLogNumFreqs
  suffices ∀ l : List ℕ, l.prod ≤ 2 ^ (l.map Nat.size).sum from this _
  intro l
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self a).le ih

theorem card_allBranchDigits_le (k m_x : ℕ) :
    (allBranchDigits k m_x).card ≤ 3 ^ (k * m_x) := by
  unfold allBranchDigits
  exact (Finset.card_image_le).trans (by simp)

theorem card_allBranchDigits_eq (k m_x : ℕ) :
    (allBranchDigits k m_x).card = 3 ^ (k * m_x) := by
  unfold allBranchDigits
  have hpos3 : ∀ r ∈ List.replicate (k * m_x) 3, 0 < r := fun r hr => by
    rw [(List.mem_replicate.mp hr).2]; decide
  have hprod3 : (List.replicate (k * m_x) 3).prod = 3 ^ (k * m_x) := by simp
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hEq
  have ha' : a < (List.replicate (k * m_x) 3).prod := by rw [hprod3]; exact Finset.mem_range.mp ha
  have hb' : b < (List.replicate (k * m_x) 3).prod := by rw [hprod3]; exact Finset.mem_range.mp hb
  have h1 := odometerEncode_decode hpos3 ha'
  have h2 := odometerEncode_decode hpos3 hb'
  rw [← h1, ← h2, hEq]

theorem sbFinalW_pos {spec : ShortBoxSpec} (hv : spec.Valid) : 1 ≤ spec.finalW := by
  have hspec := shortBoxScheduleAux_spec (2 * spec.B₀) (shortBoxMaxDepth (2 * spec.B₀))
  change 1 ≤ (shortBoxScheduleAux (2 * spec.B₀) (shortBoxMaxDepth (2 * spec.B₀))).1
  generalize shortBoxScheduleAux (2 * spec.B₀) (shortBoxMaxDepth (2 * spec.B₀)) = aux at hspec ⊢
  rcases aux with ⟨w_end, sch⟩
  obtain ⟨hall, hnil, _⟩ := hspec
  cases sch with
  | nil =>
    have hw := hnil rfl
    have := hv.B₀_pos
    omega
  | cons p tl =>
    have hlt : (p :: tl).length - 1 < (p :: tl).length := by simp
    have hlast := hall ((p :: tl).length - 1) hlt
    have hnot : ¬ ((p :: tl).length - 1 + 1 < (p :: tl).length) := by simp
    rw [dif_neg hnot] at hlast
    rw [hlast.2.2]
    unfold shortBoxNextW
    have h1 := fifthRootCeil_ge_one ((p :: tl)[(p :: tl).length - 1]'hlt).2
    have hpow : 1 ≤ (fifthRootCeil ((p :: tl)[(p :: tl).length - 1]'hlt).2) ^ 3 :=
      Nat.one_le_pow _ _ h1
    omega

theorem card_branches_le_two_pow {spec : ShortBoxSpec} (hv : spec.Valid) :
    2 ^ spec.m_x * (allBranchDigits spec.depth spec.m_x).card *
      (terminalPoints (Fin spec.m_x) ((spec.m_x * spec.finalW ^ 2 : ℕ) : ℤ)).card ≤
      2 ^ sbLogNumBranches spec := by
  unfold sbLogNumBranches
  rw [pow_add, pow_add]
  have hbr : (allBranchDigits spec.depth spec.m_x).card ≤ 2 ^ (2 * spec.depth * spec.m_x) := by
    refine (card_allBranchDigits_le spec.depth spec.m_x).trans ?_
    rw [show 2 * spec.depth * spec.m_x = 2 * (spec.depth * spec.m_x) by ring, pow_mul 2 2]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _
  have hterm : (terminalPoints (Fin spec.m_x) ((spec.m_x * spec.finalW ^ 2 : ℕ) : ℤ)).card ≤
      2 ^ (spec.m_x * (32 * (2 + spec.finalW)).size) := by
    refine (card_terminalPoints_le spec.m_x spec.finalW (sbFinalW_pos hv)).trans ?_
    rw [mul_comm spec.m_x, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self _).le _
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hbr) hterm

theorem sbTotalSteps_pos {spec : ShortBoxSpec} : 0 < sbTotalSteps spec := by
  unfold sbTotalSteps
  have h0_mem : (fun _ : Fin spec.m_x => (0 : ℤ)) ∈
      terminalPoints (Fin spec.m_x) ((spec.m_x * spec.finalW ^ 2 : ℕ) : ℤ) :=
    mem_terminal.mpr ⟨fun _ => le_rfl, by simp; positivity⟩
  have hcard : 0 < (terminalPoints (Fin spec.m_x) ((spec.m_x * spec.finalW ^ 2 : ℕ) : ℤ)).card :=
    Finset.card_pos.mpr ⟨_, h0_mem⟩
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (pow_pos (by decide) _)) hcard)
    (sbPeriodsList_prod_pos spec)

theorem sbTotalSteps_le_two_pow {spec : ShortBoxSpec} (hv : spec.Valid) :
    sbTotalSteps spec ≤ 2 ^ sbLogTotalSteps spec := by
  unfold sbTotalSteps sbLogTotalSteps
  rw [pow_add, ← card_allBranchDigits_eq spec.depth spec.m_x]
  exact Nat.mul_le_mul (card_branches_le_two_pow hv) (sbPeriodsList_prod_le_two_pow spec)

theorem sbEvalLeaf_den_le (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec freqDigits : List ℕ) :
    (sbEvalLeaf spec e0Mask branchDigits termVec freqDigits).1.den ≤ 2 ^ (sbAccPrec spec + 1) ∧
    (sbEvalLeaf spec e0Mask branchDigits termVec freqDigits).2.den ≤ 2 ^ (sbAccPrec spec + 1) := by
  unfold sbEvalLeaf
  exact dyadicRoundPair_den_le _ (sbAccPrec spec)

/-! ## Section 2: `BinaryPT.P` Complexity Proofs -/

section ShortBoxBinaryPT

variable {I : Type} {X : I → Tree}

private theorem P.dite {p : I → Prop} [∀ i, Decidable (p i)]
    {A : I → Type} [∀ i, Pack (A i)]
    {f : ∀ i, p i → A i} {g : ∀ i, ¬ p i → A i}
    (hp : P X (fun i => decide (p i)))
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ → (h : ∀ j, p (σ j)) →
      P Y (fun j => f (σ j) (h j)))
    (hg : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ → (h : ∀ j, ¬ p (σ j)) →
      P Y (fun j => g (σ j) (h j))) :
    P X (fun i => if h : p i then f i h else g i h) := by
  refine P.branch hp ?_ ?_
  · exact (hf (Sub.restrict X _) (fun i => of_decide_eq_true i.2)).congr fun i => by
      simp [of_decide_eq_true i.2]
  · exact (hg (Sub.restrict X _) (fun i => of_decide_eq_false i.2)).congr fun i => by
      simp [of_decide_eq_false i.2]

private theorem P.dite_bool {b : I → Bool}
    {A : I → Type} [∀ i, Pack (A i)]
    {f : ∀ i, b i = true → A i} {g : ∀ i, b i = false → A i}
    (hb : P X b)
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ → (h : ∀ j, b (σ j) = true) →
      P Y (fun j => f (σ j) (h j)))
    (hg : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ → (h : ∀ j, b (σ j) = false) →
      P Y (fun j => g (σ j) (h j))) :
    P X (fun i => if h : b i = true then f i h else g i (Bool.eq_false_iff.mpr h)) := by
  refine P.branch hb ?_ ?_
  · exact (hf (Sub.restrict X _) (fun i => i.2)).congr fun i => by simp [i.2]
  · exact (hg (Sub.restrict X _) (fun i => i.2)).congr fun i => by simp [i.2]

theorem P.mkShortBoxCursor {e0 : I → ℕ} {br u fr : I → List ℕ} {acc : I → ℚ × ℚ}
    (he0 : P X e0) (hbr : P X br) (hu : P X u) (hfr : P X fr) (hacc : P X acc) :
    P X (fun i => ShortBoxCursor.mk (e0 i) (br i) (u i) (fr i) (acc i)) :=
  (he0.pair hbr).pair (hu.pair (hfr.pair hacc))

theorem P.sbc_e0Mask {c : I → ShortBoxCursor} (h : P X c) : P X (fun i => (c i).e0Mask) :=
  P.of_raw h.raw.left.left
theorem P.sbc_branchDigits {c : I → ShortBoxCursor} (h : P X c) : P X (fun i => (c i).branchDigits) :=
  P.of_raw h.raw.left.right
theorem P.sbc_termVec {c : I → ShortBoxCursor} (h : P X c) : P X (fun i => (c i).termVec) :=
  P.of_raw h.raw.right.left
theorem P.sbc_freqDigits {c : I → ShortBoxCursor} (h : P X c) : P X (fun i => (c i).freqDigits) :=
  P.of_raw h.raw.right.right.left
theorem P.sbc_acc {c : I → ShortBoxCursor} (h : P X c) : P X (fun i => (c i).acc) :=
  P.of_raw h.raw.right.right.right

/-- Helper: `List.sum` of `List ℚ` is in `BinaryPT.P` via `qsumFin`. -/
theorem P.list_qsum {l : I → List ℚ} (hl : P X l) : P X (fun i => (l i).sum) := by
  have heq : ∀ l0 : List ℚ, l0.sum = ∑ k : Fin l0.length, l0.getD k.val 0 := fun l0 => by
    induction l0 with
    | nil => simp
    | cons a tl ih =>
      rw [List.sum_cons, ih, List.length_cons, Fin.sum_univ_succ]
      simp
  refine (hl.length.qsumFin hl.length_small ?_).congr fun i => (heq (l i)).symm
  intro J Y σ hσ k hk
  exact (hl.pull hσ).listGetD hk.finVal (P.const Y (0 : ℚ))

/-- Helper: `List.sum` of `List ℕ` is in `BinaryPT.P` via `foldl_of_step`. -/
theorem P.list_nsum {l : I → List ℕ} (hl : P X l) : P X (fun i => (l i).sum) := by
  have heq : ∀ l0 : List ℕ, l0.sum = l0.foldl (· + ·) 0 := fun l0 => by
    suffices ∀ (acc : ℕ), l0.foldl (· + ·) acc = acc + l0.sum by simpa using (this 0).symm
    induction l0 with
    | nil => intro acc; simp
    | cons a tl ih => intro acc; simp [ih, add_assoc]
  refine (hl.foldl_of_step (P.const X 0) ?_ ?_).congr fun i => (heq (l i)).symm
  · intro J Y σ _ _ _ _ hacc hx
    exact hacc.nadd hx
  · obtain ⟨k, hk⟩ := hl.width
    have hsm : Small X (fun i => (l i).length) := hl.length_small
    obtain ⟨kl, hkl⟩ := hsm
    refine ⟨k + kl + 3, fun i j _ => ?_⟩
    have hsum_le : ((List.take j (l i)).foldl (· + ·) 0) ≤ (l i).length * 2 ^ (encode (l i)).width := by
      rw [← heq]
      have hsub : ∀ a ∈ List.take j (l i), a ≤ 2 ^ (encode (l i)).width := fun a ha => by
        have hmem : a ∈ l i := List.mem_of_mem_take ha
        have hw : (encode a).width ≤ (encode (l i)).width := by
          have : ∀ (ls : List ℕ), a ∈ ls → (encode a).width ≤ (encode ls).width := by
            intro ls; induction ls with
            | nil => intro h; cases h
            | cons x xs ih =>
              intro h; rcases List.mem_cons.mp h with rfl | ht
              · change (encode a).width ≤ (encode a).width + (encode xs).width + 1; omega
              · have := ih ht; change _ ≤ (encode x).width + (encode xs).width + 1; omega
          exact this (l i) hmem
        rw [width_encode_nat] at hw
        exact (Nat.lt_size_self a).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hlen : (List.take j (l i)).length ≤ (l i).length := by simp
      have hbd : ∀ ls : List ℕ, (∀ a ∈ ls, a ≤ 2 ^ (encode (l i)).width) →
          ls.sum ≤ ls.length * 2 ^ (encode (l i)).width := by
        intro ls; induction ls with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hall
          simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
          have h1 := hall x List.mem_cons_self
          have h2 := ih fun y hy => hall y (List.mem_cons_of_mem _ hy)
          omega
      exact (hbd _ hsub).trans (Nat.mul_le_mul_right _ hlen)
    have hsz : ((List.take j (l i)).foldl (· + ·) 0).size ≤ (l i).length.size + (encode (l i)).width + 1 := by
      apply Nat.size_le.mpr
      have h1 : (l i).length < 2 ^ (l i).length.size := Nat.lt_size_self _
      calc (List.take j (l i)).foldl (· + ·) 0
          ≤ (l i).length * 2 ^ (encode (l i)).width := hsum_le
        _ < 2 ^ (l i).length.size * 2 ^ (encode (l i)).width :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        _ = 2 ^ ((l i).length.size + (encode (l i)).width) := (pow_add _ _ _).symm
        _ ≤ 2 ^ ((l i).length.size + (encode (l i)).width + 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
    rw [width_encode_nat]
    have hl_le : (l i).length.size ≤ (l i).length := nat_size_le_self _
    have hwi : (encode (l i)).width ≤ ((X i).width + 2) ^ k := hk i
    have hli : (l i).length ≤ ((X i).width + 2) ^ kl := hkl i
    have hpow1 : 1 ≤ ((X i).width + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    have hpow2 : 1 ≤ ((X i).width + 2) ^ kl := Nat.one_le_pow _ _ (by omega)
    have hpow3 : 8 ≤ ((X i).width + 2) ^ 3 :=
      (show 8 = 2 ^ 3 by norm_num).le.trans (Nat.pow_le_pow_left (by omega) 3)
    have hsum2 : (l i).length + (encode (l i)).width + 2 ≤
        4 * (((X i).width + 2) ^ k * ((X i).width + 2) ^ kl) := by
      have ha : (l i).length ≤ ((X i).width + 2) ^ k * ((X i).width + 2) ^ kl :=
        hli.trans (Nat.le_mul_of_pos_left _ hpow1)
      have hb : (encode (l i)).width ≤ ((X i).width + 2) ^ k * ((X i).width + 2) ^ kl :=
        hwi.trans (Nat.le_mul_of_pos_right _ hpow2)
      have hc : 1 ≤ ((X i).width + 2) ^ k * ((X i).width + 2) ^ kl := Nat.mul_pos hpow1 hpow2
      omega
    calc ((List.take j (l i)).foldl (· + ·) 0).size + 1
        ≤ (l i).length + (encode (l i)).width + 2 := by omega
      _ ≤ 8 * (((X i).width + 2) ^ k * ((X i).width + 2) ^ kl) := by omega
      _ ≤ ((X i).width + 2) ^ 3 * (((X i).width + 2) ^ k * ((X i).width + 2) ^ kl) :=
          Nat.mul_le_mul_right _ hpow3
      _ = ((X i).width + 2) ^ (k + kl + 3) := by rw [pow_add, pow_add]; ring

/-- Helper: `List.foldl max init l` on `List ℕ` is in `BinaryPT.P`. -/
theorem P.list_nmax {l : I → List ℕ} {init : I → ℕ} (hl : P X l) (hinit : P X init) :
    P X (fun i => (l i).foldl max (init i)) := by
  refine hl.foldl_of_step hinit ?_ ?_
  · intro J Y _ _ _ _ _ hacc hx
    exact ((hacc.nle hx).ite hx hacc).congr fun _ => by simp [max_def]
  · obtain ⟨kl, hkl⟩ := hl.width
    obtain ⟨ki, hki⟩ := hinit.width
    refine ⟨kl + ki + 2, fun i j _ => ?_⟩
    have hle_max : ∀ (ls : List ℕ) (a : ℕ),
        (encode (ls.foldl max a)).width ≤ max (encode a).width (encode ls).width := by
      intro ls
      induction ls with
      | nil => intro a; simp
      | cons x xs ih =>
        intro a
        simp only [List.foldl_cons]
        have h1 := ih (max a x)
        have hmax : (encode (max a x)).width ≤ max (encode a).width (encode x).width := by
          rw [width_encode_nat, width_encode_nat, width_encode_nat]
          by_cases hax : a ≤ x
          · rw [max_eq_right hax]; exact le_max_right _ _
          · rw [max_eq_left (by omega)]; exact le_max_left _ _
        have hx_le : (encode x).width ≤ (encode (x :: xs)).width := by
          change (encode x).width ≤ (encode x).width + (encode xs).width + 1; omega
        have hxs_le : (encode xs).width ≤ (encode (x :: xs)).width := by
          change (encode xs).width ≤ (encode x).width + (encode xs).width + 1; omega
        omega
    have htake_w : ∀ (ls : List ℕ) (n : ℕ), (encode (ls.take n)).width ≤ (encode ls).width := by
      intro ls; induction ls with
      | nil => intro n; simp
      | cons x xs ih =>
        intro n; cases n with
        | zero => change 1 ≤ (encode x).width + (encode xs).width + 1; omega
        | succ n =>
          simp only [List.take_succ_cons]
          have := ih n
          change (encode x).width + (encode (xs.take n)).width + 1 ≤
            (encode x).width + (encode xs).width + 1
          omega
    have h1 := (hle_max (List.take j (l i)) (init i)).trans
      (max_le_max_left _ (htake_w (l i) j))
    have hpow1 : 1 ≤ ((X i).width + 2) ^ kl := Nat.one_le_pow _ _ (by omega)
    have hpow2 : 1 ≤ ((X i).width + 2) ^ ki := Nat.one_le_pow _ _ (by omega)
    have hwi : (encode (init i)).width ≤ ((X i).width + 2) ^ kl * ((X i).width + 2) ^ ki :=
      (hki i).trans (Nat.le_mul_of_pos_left _ hpow1)
    have hwl : (encode (l i)).width ≤ ((X i).width + 2) ^ kl * ((X i).width + 2) ^ ki :=
      (hkl i).trans (Nat.le_mul_of_pos_right _ hpow2)
    have h2 : ((X i).width + 2) ^ kl * ((X i).width + 2) ^ ki ≤ ((X i).width + 2) ^ (kl + ki + 2) := by
      rw [pow_add, pow_add]
      exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    exact h1.trans ((max_le hwi hwl).trans h2)

/-- `shortBoxScheduleAux` and `shortBoxSchedule` / `shortBoxFinalW` are in `BinaryPT.P`. -/
theorem P.shortBoxScheduleAux {W₀ : I → ℕ} (hW : P X W₀) :
    P X (fun i => shortBoxScheduleAux (W₀ i) (shortBoxMaxDepth (W₀ i))) := by
  have hsteps : P X (fun i => shortBoxMaxDepth (W₀ i)) := by
    unfold shortBoxMaxDepth
    exact (P.const X 6).nadd ((P.const X 4).nmul (hW.size.succ.size))
  have hsSteps : Small X (fun i => shortBoxMaxDepth (W₀ i)) := by
    unfold shortBoxMaxDepth
    exact (Small.const X 6).add ((Small.const X 4).mul (hW.bitSize.succ.mono fun _ => nat_size_le_self _))
  have hinit : P X (fun i => (W₀ i, ([] : List (ℕ × ℕ)))) := hW.pair (P.const X [])
  refine hsteps.loop hsSteps (fun i k => NodeTypes.shortBoxScheduleAux (W₀ i) k) ?_ hinit ?_
  · obtain ⟨kw, hkw⟩ := hW.width
    obtain ⟨ks, hks⟩ := hsSteps
    refine ⟨kw + ks + 4, fun i k hk => ?_⟩
    set res := NodeTypes.shortBoxScheduleAux (W₀ i) k
    have hw_le : res.1 ≤ W₀ i := by
      have h1 : res.1 = shortBoxW (W₀ i) k := shortBoxScheduleAux_fst (W₀ i) k
      rw [h1]
      -- `shortBoxW` is nonincreasing:
      suffices ∀ m, shortBoxW (W₀ i) m ≤ W₀ i from this k
      intro m; induction m with
      | zero => exact le_rfl
      | succ m ih =>
        dsimp only [shortBoxW]
        split_ifs with hgt
        · exact (shortBoxNextW_lt_of_gt hgt).le.trans ih
        · exact ih
    have hspec := shortBoxScheduleAux_spec (W₀ i) k
    have hlen : res.2.length ≤ k := by
      suffices ∀ m, (NodeTypes.shortBoxScheduleAux (W₀ i) m).2.length ≤ m from this k
      intro m; induction m with
      | zero => rfl
      | succ m ih => dsimp only [NodeTypes.shortBoxScheduleAux]; split_ifs <;> simp <;> omega
    have hmem_w : ∀ p ∈ res.2, (encode p).width ≤ 2 * (encode (W₀ i)).width + 5 := by
      intro p hp
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
      have h2le : (res.2[idx]'hidx).2 ≤ W₀ i := by
        -- Prove every element in `shortBoxScheduleAux W₀ m` has `.2 ≤ W₀`:
        suffices ∀ m, ∀ q ∈ (NodeTypes.shortBoxScheduleAux (W₀ i) m).2, q.2 ≤ W₀ i from
          this k _ (List.getElem_mem hidx)
        intro m; induction m with
        | zero => intro _ h; cases h
        | succ m ih =>
          dsimp only [NodeTypes.shortBoxScheduleAux]
          split_ifs with hgt
          · intro q hq
            rcases List.mem_append.mp hq with h1 | h2
            · exact ih q h1
            · rw [List.mem_singleton.mp h2]
              have : (NodeTypes.shortBoxScheduleAux (W₀ i) m).1 = shortBoxW (W₀ i) m := shortBoxScheduleAux_fst _ _
              rw [this]
              suffices ∀ n, shortBoxW (W₀ i) n ≤ W₀ i from this m
              intro n; induction n with
              | zero => exact le_rfl
              | succ n ihn =>
                dsimp only [shortBoxW]; split_ifs with h'
                · exact (shortBoxNextW_lt_of_gt h').le.trans ihn
                · exact ihn
          · exact ih
      have h1le : (res.2[idx]'hidx).1 ≤ max (W₀ i) 1 := by
        rw [(hspec.1 idx hidx).2.1]
        exact (fifthRootCeil_le _).trans (max_le_max_right 1 h2le)
      have hsz : (W₀ i + 1).size ≤ (W₀ i).size + 1 := Nat.size_le.mpr (by
        have := Nat.lt_size_self (W₀ i); rw [pow_succ]; omega)
      have ha : (encode (res.2[idx]'hidx).1).width ≤ (encode (W₀ i)).width + 2 := by
        rw [width_encode_nat, width_encode_nat]
        exact Nat.succ_le_succ ((Nat.size_le_size (by omega : (res.2[idx]'hidx).1 ≤ W₀ i + 1)).trans hsz) |>.trans (by omega)
      have hb : (encode (res.2[idx]'hidx).2).width ≤ (encode (W₀ i)).width := by
        rw [width_encode_nat, width_encode_nat]
        exact Nat.succ_le_succ (Nat.size_le_size h2le)
      change (encode (res.2[idx]'hidx).1).width + (encode (res.2[idx]'hidx).2).width + 1 ≤ _
      omega
    have hwl := width_encode_list_le res.2 hmem_w
    have hw1 : (encode res.1).width ≤ (encode (W₀ i)).width := by
      rw [width_encode_nat, width_encode_nat]
      exact Nat.succ_le_succ (Nat.size_le_size hw_le)
    have hpair : (encode res).width ≤
        (encode (W₀ i)).width + res.2.length * (2 * (encode (W₀ i)).width + 6) + 2 := by
      change (encode res.1).width + (encode res.2).width + 1 ≤ _
      have hmul_eq : res.2.length * (2 * (encode (W₀ i)).width + 5 + 1) =
          res.2.length * (2 * (encode (W₀ i)).width + 6) := rfl
      omega
    have hlen_le : res.2.length ≤ ((X i).width + 2) ^ ks := (hlen.trans hk).trans (hks i)
    have hwi : (encode (W₀ i)).width ≤ ((X i).width + 2) ^ kw := hkw i
    have hpow1 : 1 ≤ ((X i).width + 2) ^ kw := Nat.one_le_pow _ _ (by omega)
    have hpow2 : 1 ≤ ((X i).width + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
    have hpow4 : 16 ≤ ((X i).width + 2) ^ 4 :=
      (show 16 = 2 ^ 4 by norm_num).le.trans (Nat.pow_le_pow_left (by omega) 4)
    have hprod_ge : 1 ≤ ((X i).width + 2) ^ kw * ((X i).width + 2) ^ ks := Nat.mul_pos hpow1 hpow2
    have hmul_le : res.2.length * (2 * (encode (W₀ i)).width + 6) ≤
        8 * (((X i).width + 2) ^ kw * ((X i).width + 2) ^ ks) := by
      have h1 : 2 * (encode (W₀ i)).width + 6 ≤ 8 * ((X i).width + 2) ^ kw := by omega
      calc res.2.length * (2 * (encode (W₀ i)).width + 6)
          ≤ ((X i).width + 2) ^ ks * (8 * ((X i).width + 2) ^ kw) := Nat.mul_le_mul hlen_le h1
        _ = 8 * (((X i).width + 2) ^ kw * ((X i).width + 2) ^ ks) := by ring
    have hwi' : (encode (W₀ i)).width ≤ ((X i).width + 2) ^ kw * ((X i).width + 2) ^ ks :=
      hwi.trans (Nat.le_mul_of_pos_right _ hpow2)
    calc (encode res).width
        ≤ 11 * (((X i).width + 2) ^ kw * ((X i).width + 2) ^ ks) := by omega
      _ ≤ 16 * (((X i).width + 2) ^ kw * ((X i).width + 2) ^ ks) := by omega
      _ ≤ ((X i).width + 2) ^ 4 * (((X i).width + 2) ^ kw * ((X i).width + 2) ^ ks) :=
          Nat.mul_le_mul_right _ hpow4
      _ = ((X i).width + 2) ^ (kw + ks + 4) := by rw [pow_add, pow_add]; ring
  · intro J Y σ _ k _ _ hacc
    have hw := hacc.fst
    have hls := hacc.snd
    have hq := P.fifthRootCeil hw
    have hnext : P Y (fun t => shortBoxNextW (NodeTypes.shortBoxScheduleAux (W₀ (σ t)) (k t)).1) :=
      (P.const Y 40).nmul (hq.npow (P.const Y 3) (Small.const Y 3))
    have hcond := (P.const Y shortBoxThresh).nlt hw
    have happ := hls.append ((hq.pair hw).cons (P.const Y []))
    exact (hcond.ite (hnext.pair happ) hacc).congr fun t => by
      dsimp only [NodeTypes.shortBoxScheduleAux]

theorem P.shortBoxSchedule {W₀ : I → ℕ} (hW : P X W₀) :
    P X (fun i => shortBoxSchedule (W₀ i)) :=
  (P.shortBoxScheduleAux hW).snd

theorem P.shortBoxFinalW {W₀ : I → ℕ} (hW : P X W₀) :
    P X (fun i => shortBoxFinalW (W₀ i)) :=
  (P.shortBoxScheduleAux hW).fst

/-- `yVar` is in `BinaryPT.P` whenever `Small` holds on `t`. -/
theorem P.yVar {s m_x : I → ℕ} {lo hi : ∀ i, Fin (m_x i) → ℤ}
    {e0 : I → ℕ} {br : I → List ℕ} {t : I → ℕ} {q : ∀ i, Fin (m_x i)}
    (hs : P X s) (hm : P X m_x) (hsm : Small X m_x)
    (hlo : P X lo) (hhi : P X hi) (he0 : P X e0) (hbr : P X br)
    (ht : P X t) (hst : Small X t) (hq : P X q) :
    P X (fun i => ShortBoxMath.yVar (s i) (m_x i) (lo i) (hi i) (e0 i) (br i) (t i) (q i)) := by
  have hbase : P X (fun i => ShortBoxMath.yVar (s i) (m_x i) (lo i) (hi i) (e0 i) (br i) 0 (q i)) := by
    have hpow : P X (fun i => 2 ^ (q i).val) :=
      (P.const X 2).npow hq.finVal (hsm.mono fun i => (q i).isLt.le)
    have hbit : P X (fun i => decide (((e0 i) / 2 ^ (q i).val) % 2 = 1)) :=
      ((he0.ndiv hpow).nmod (P.const X 2)).eq (P.const X 1)
    have hsh := (hbit.ite (Program.fin_entry hhi hq) (Program.fin_entry hlo hq)).ineg
    exact ((hs.nadd hq.finVal).pair hsh).congr fun _ => rfl
  refine ht.loop hst (fun i k => ShortBoxMath.yVar (s i) (m_x i) (lo i) (hi i) (e0 i) (br i) k (q i)) ?_ hbase ?_
  · obtain ⟨k1, hk1⟩ := hbase.width
    obtain ⟨k2, hk2⟩ := (hs.nadd (hm.nmul (((P.const X 2).nmul ht).nadd (P.const X 1)))).width
    refine ⟨k1 + k2 + 3, fun i k hk => ?_⟩
    have hw_le : (encode (ShortBoxMath.yVar (s i) (m_x i) (lo i) (hi i) (e0 i) (br i) k (q i))).width ≤
        max (encode (ShortBoxMath.yVar (s i) (m_x i) (lo i) (hi i) (e0 i) (br i) 0 (q i))).width
          ((encode (s i + m_x i * (2 * t i + 1))).width + 4) := by
      induction k with
      | zero => exact le_max_left _ _
      | succ k ih =>
        conv_lhs => unfold ShortBoxMath.yVar
        split_ifs
        · exact ih (by omega)
        · apply le_max_of_le_right
          have hidx_le : s i + m_x i * (2 * k + 1) + (q i).val ≤ s i + m_x i * (2 * t i + 1) := by
            have hqlt : (q i).val < m_x i := (q i).isLt
            have h1 : m_x i * (2 * k + 1) + m_x i = m_x i * (2 * k + 2) := by ring
            have h2 : m_x i * (2 * k + 2) ≤ m_x i * (2 * t i + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          have h1 : (encode (s i + m_x i * (2 * k + 1) + (q i).val)).width ≤
              (encode (s i + m_x i * (2 * t i + 1))).width := by
            rw [width_encode_nat, width_encode_nat]
            exact Nat.succ_le_succ (Nat.size_le_size hidx_le)
          have h0 : (encode (0 : ℤ)).width ≤ 3 := by decide
          rw [width_encode_prod]
          dsimp only
          omega
    have hpow1 : 1 ≤ ((X i).width + 2) ^ k1 := Nat.one_le_pow _ _ (by omega)
    have hpow2 : 1 ≤ ((X i).width + 2) ^ k2 := Nat.one_le_pow _ _ (by omega)
    have hpow3 : 8 ≤ ((X i).width + 2) ^ 3 :=
      (show 8 = 2 ^ 3 by norm_num).le.trans (Nat.pow_le_pow_left (by omega) 3)
    have ha : (encode (ShortBoxMath.yVar (s i) (m_x i) (lo i) (hi i) (e0 i) (br i) 0 (q i))).width ≤
        ((X i).width + 2) ^ k1 * ((X i).width + 2) ^ k2 :=
      (hk1 i).trans (Nat.le_mul_of_pos_right _ hpow2)
    have hb : (encode (s i + m_x i * (2 * t i + 1))).width + 4 ≤
        5 * (((X i).width + 2) ^ k1 * ((X i).width + 2) ^ k2) := by
      have h1 : (encode (s i + m_x i * (2 * t i + 1))).width ≤
          ((X i).width + 2) ^ k1 * ((X i).width + 2) ^ k2 :=
        (hk2 i).trans (Nat.le_mul_of_pos_left _ hpow1)
      have h2 : 1 ≤ ((X i).width + 2) ^ k1 * ((X i).width + 2) ^ k2 := Nat.mul_pos hpow1 hpow2
      omega
    have hm5 : max (encode (ShortBoxMath.yVar (s i) (m_x i) (lo i) (hi i) (e0 i) (br i) 0 (q i))).width
        ((encode (s i + m_x i * (2 * t i + 1))).width + 4) ≤
        8 * (((X i).width + 2) ^ k1 * ((X i).width + 2) ^ k2) :=
      max_le (by omega) (by omega)
    exact hw_le.trans (hm5.trans (by
      calc 8 * (((X i).width + 2) ^ k1 * ((X i).width + 2) ^ k2)
          ≤ ((X i).width + 2) ^ 3 * (((X i).width + 2) ^ k1 * ((X i).width + 2) ^ k2) :=
            Nat.mul_le_mul_right _ hpow3
        _ = ((X i).width + 2) ^ (k1 + k2 + 3) := by rw [pow_add, pow_add]; ring))
  · intro J Y σ hσ k _ hkp hacc
    have hidx := (hkp.nmul (hm.pull hσ)).nadd (hq.pull hσ).finVal
    have hcond := ((hbr.pull hσ).listGetD hidx (P.const Y 0)).eq (P.const Y 1)
    have halt : P Y (fun r => (s (σ r) + m_x (σ r) * (2 * k r + 1) + (q (σ r)).val, (0 : ℤ))) :=
      (((hs.pull hσ).nadd ((hm.pull hσ).nmul (((P.const Y 2).nmul hkp).nadd (P.const Y 1)))).nadd
        (hq.pull hσ).finVal).pair (P.const Y (0 : ℤ))
    exact (hcond.ite hacc halt).congr fun _ => rfl

/-- `Pack` instance for `Aff3 N` via `((idx, coeff), shift)`. -/
instance {N : ℕ} : Pack (Aff3 N) where
  encode f := encode ((f.idx, f.coeff), f.shift)

theorem P.mkAff3 {N : I → ℕ} {idx : ∀ i, Fin 3 → Fin (N i)} {coeff : I → Fin 3 → ℚ} {shift : I → ℚ}
    (hidx : P X idx) (hcoeff : P X coeff) (hshift : P X shift) :
    P X (fun i => Aff3.mk (idx i) (coeff i) (shift i)) :=
  (hidx.pair hcoeff).pair hshift

theorem P.aff3_idx {N : I → ℕ} {f : ∀ i, Aff3 (N i)} (h : P X f) : P X (fun i => (f i).idx) :=
  P.of_raw h.raw.left.left
theorem P.aff3_coeff {N : I → ℕ} {f : ∀ i, Aff3 (N i)} (h : P X f) : P X (fun i => (f i).coeff) :=
  P.of_raw h.raw.left.right
theorem P.aff3_shift {N : I → ℕ} {f : ∀ i, Aff3 (N i)} (h : P X f) : P X (fun i => (f i).shift) :=
  P.of_raw h.raw.right

/-- Helper: `![a, b, c]` on `Fin 3 → α` is in `BinaryPT.P`. -/
theorem P.vec3 {α : I → Type} [∀ i, Pack (α i)] {a b c : ∀ i, α i}
    (ha : P X a) (hb : P X b) (hc : P X c) :
    P X (fun i => (![a i, b i, c i] : Fin 3 → α i)) := by
  refine Program.fin_vec (P.const X 3) (Small.const X 3) ?_
  intro J Y σ hσ k hk
  have h0 := (hk.finVal.eq (P.const Y 0)).ite (ha.pull hσ)
    ((hk.finVal.eq (P.const Y 1)).ite (hb.pull hσ) (hc.pull hσ))
  refine h0.congr fun t => ?_
  have hkt := (k t).isLt
  match hkv : k t with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp
  | ⟨2, _⟩ => simp

/-- Helper: `Aff3.sqMat w r c`, `sqLin w r`, `sqConst w` are in `BinaryPT.P`. -/
theorem P.aff3_sqMat_entry {N : I → ℕ} {f : ∀ i, Aff3 (N i)} {w : I → ℚ}
    {r c : ∀ i, Fin (N i)}
    (hf : P X f) (hw : P X w) (hr : P X r) (hc : P X c) :
    P X (fun i => (f i).sqMat (w i) (r i) (c i)) := by
  unfold Aff3.sqMat
  simp only [Matrix.of_apply]
  refine hw.qmul ((P.const X 3).qsumFin (Small.const X 3) ?_)
  intro J Y σ hσ a ha
  refine (P.const Y 3).qsumFin (Small.const Y 3) ?_
  intro K Z τ hτ b hb
  have hf' := hf.pull (hσ.trans hτ)
  have hia := Program.fin_entry (P.aff3_idx hf') (ha.pull hτ)
  have hib := Program.fin_entry (P.aff3_idx hf') hb
  have hca := Program.fin_entry (P.aff3_coeff hf') (ha.pull hτ)
  have hcb := Program.fin_entry (P.aff3_coeff hf') hb
  have hcond := (hia.finVal.eq (hr.pull (hσ.trans hτ)).finVal).band
    (hib.finVal.eq (hc.pull (hσ.trans hτ)).finVal)
  exact ((hcond.congr fun _ => (Bool.decide_and _ _).symm).ite (hca.qmul hcb) (P.const Z (0 : ℚ))).congr fun t => by
    simp only [Fin.ext_iff]

theorem P.aff3_sqLin_entry {N : I → ℕ} {f : ∀ i, Aff3 (N i)} {w : I → ℚ}
    {r : ∀ i, Fin (N i)}
    (hf : P X f) (hw : P X w) (hr : P X r) :
    P X (fun i => (f i).sqLin (w i) (r i)) := by
  unfold Aff3.sqLin
  refine hw.qmul ((P.const X 3).qsumFin (Small.const X 3) ?_)
  intro J Y σ hσ a ha
  have hf' := hf.pull hσ
  have hia := Program.fin_entry (P.aff3_idx hf') ha
  have hca := Program.fin_entry (P.aff3_coeff hf') ha
  have hcond := hia.finVal.eq (hr.pull hσ).finVal
  have hval := ((P.const Y (2 : ℚ)).qmul (P.aff3_shift hf')).qmul hca
  exact (hcond.ite hval (P.const Y (0 : ℚ))).congr fun t => by
    simp only [Fin.ext_iff]

theorem P.aff3_sqConst {N : I → ℕ} {f : ∀ i, Aff3 (N i)} {w : I → ℚ}
    (hf : P X f) (hw : P X w) :
    P X (fun i => (f i).sqConst (w i)) := by
  unfold Aff3.sqConst
  exact hw.qmul ((P.aff3_shift hf).qmul (P.aff3_shift hf) |>.congr fun _ => (sq _).symm)

/-- Bundle of `BinaryPT.P` + `Small` hypotheses on a family of valid `ShortBoxSpec`s. -/
structure ShortBoxFamilyP {I : Type} (X : I → Tree) (spec : I → ShortBoxSpec) : Prop where
  valid : ∀ i, (spec i).Valid
  hs : P X (fun i => (spec i).s)
  hm : P X (fun i => (spec i).m_x)
  hB₀ : P X (fun i => (spec i).B₀)
  hsB₀ : Small X (fun i => (spec i).B₀)
  hs4 : Small X (fun i => 2 ^ (4 * (spec i).totalDim))
  hA₀ : P X (fun i => (spec i).A₀)
  hβ₀ : P X (fun i => (spec i).β₀)
  hγ₀ : P X (fun i => (spec i).γ₀)
  hg1Diag : P X (fun i => (spec i).g1Diag)
  hg1Lin : P X (fun i => (spec i).g1Lin)
  hg1Const : P X (fun i => (spec i).g1Const)
  hC_zx : P X (fun i => (spec i).C_zx)
  hb_zx : P X (fun i => (spec i).b_zx)
  hc_zx : P X (fun i => (spec i).c_zx)
  hlo : P X (fun i => (spec i).lo)
  hhi : P X (fun i => (spec i).hi)
  hb₀ : P X (fun i => (spec i).b₀)
  hsb₀ : Small X (fun i => (spec i).b₀)
  hM_sb : P X (fun i => (spec i).M_sb)
  hsM_sb : Small X (fun i => (spec i).M_sb)
  hshellTables : P X (fun i => (spec i).shellTables)

theorem ShortBoxFamilyP.pull {J : Type} {Y : J → Tree} {spec : I → ShortBoxSpec}
    (hF : ShortBoxFamilyP X spec) {σ : J → I} (hσ : Sub X Y σ) :
    ShortBoxFamilyP Y (fun j => spec (σ j)) :=
  { valid := fun j => hF.valid (σ j)
    hs := hF.hs.pull hσ
    hm := hF.hm.pull hσ
    hB₀ := hF.hB₀.pull hσ
    hsB₀ := hF.hsB₀.pull hσ
    hs4 := hF.hs4.pull hσ
    hA₀ := hF.hA₀.pull hσ
    hβ₀ := hF.hβ₀.pull hσ
    hγ₀ := hF.hγ₀.pull hσ
    hg1Diag := hF.hg1Diag.pull hσ
    hg1Lin := hF.hg1Lin.pull hσ
    hg1Const := hF.hg1Const.pull hσ
    hC_zx := hF.hC_zx.pull hσ
    hb_zx := hF.hb_zx.pull hσ
    hc_zx := hF.hc_zx.pull hσ
    hlo := hF.hlo.pull hσ
    hhi := hF.hhi.pull hσ
    hb₀ := hF.hb₀.pull hσ
    hsb₀ := hF.hsb₀.pull hσ
    hM_sb := hF.hM_sb.pull hσ
    hsM_sb := hF.hsM_sb.pull hσ
    hshellTables := hF.hshellTables.pull hσ }

theorem ShortBoxFamilyP.hsched {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    P X (fun i => (spec i).sched) :=
  P.shortBoxSchedule ((P.const X 2).nmul hF.hB₀)

theorem ShortBoxFamilyP.hdepth {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    P X (fun i => (spec i).depth) :=
  hF.hsched.length

theorem ShortBoxFamilyP.hsdepth {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    Small X (fun i => (spec i).depth) :=
  hF.hsched.length_small

theorem ShortBoxFamilyP.hfinalW {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    P X (fun i => (spec i).finalW) :=
  P.shortBoxFinalW ((P.const X 2).nmul hF.hB₀)

theorem ShortBoxFamilyP.hnumC {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    P X (fun i => (spec i).numConstraints) :=
  ((P.const X 2).nmul hF.hdepth).nadd (P.const X 2)

theorem ShortBoxFamilyP.hsnumC {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    Small X (fun i => (spec i).numConstraints) :=
  ((Small.const X 2).mul hF.hsdepth).add (Small.const X 2)

theorem ShortBoxFamilyP.htotalDim {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    P X (fun i => (spec i).totalDim) :=
  hF.hs.nadd (hF.hm.nmul (((P.const X 2).nmul hF.hdepth).nadd (P.const X 1)))

theorem ShortBoxFamilyP.hstotalDim {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    Small X (fun i => (spec i).totalDim) :=
  hF.hs4.mono fun i => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem ShortBoxFamilyP.hsm {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    Small X (fun i => (spec i).m_x) :=
  hF.hstotalDim.mono fun i => by have := (spec i).s_add_mx_le_totalDim; omega

theorem ShortBoxFamilyP.hss {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    Small X (fun i => (spec i).s) :=
  hF.hstotalDim.mono fun i => by have := (spec i).s_add_mx_le_totalDim; omega

theorem ShortBoxFamilyP.hshellCutoff {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec)
    {A : I → ℕ} (hA : P X A) :
    P X (fun i => shellCutoff (A i) (spec i).m_x) := by
  unfold shellCutoff
  have hB := ((hA.nmul hA).congr fun _ => (sq _).symm).nadd (P.const X 1)
  have h4B := (P.const X 4).nmul hB
  exact (hF.hm.nmul ((h4B.nmul h4B).congr fun _ => (sq _).symm)).ndiv (P.const X 12)

theorem ShortBoxFamilyP.hsbCutoffAt {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec)
    {j : ∀ i, Fin (spec i).numConstraints} (hj : P X j) :
    P X (fun i => sbCutoffAt (spec i) (j i)) := by
  have h0 := (hF.hm.nmul ((hF.hB₀.nmul hF.hB₀).congr fun _ => (sq _).symm))
  have ht := (hj.finVal.nsub (P.const X 1)).ndiv (P.const X 2)
  have hA := (hF.hsched.listGetD ht (P.const X (0, 0))).fst
  have hH := hF.hshellCutoff hA
  have hB := ((hA.nmul hA).congr fun _ => (sq _).symm).nadd (P.const X 1)
  have hmid := ((((hj.finVal.nsub (P.const X 1)).nmod (P.const X 2)).eq (P.const X 0)).ite
    hH (hB.nmul hH))
  have hlt := ht.nlt hF.hdepth
  have hlast := hj.finVal.eq (((P.const X 2).nmul hF.hdepth).nadd (P.const X 1))
  refine ((hj.finVal.eq (P.const X 0)).ite h0
    (hlast.ite (P.const X 0) (hlt.ite hmid (P.const X 0)))).congr fun i => ?_
  have hji := (j i).isLt
  unfold ShortBoxSpec.numConstraints at hji
  by_cases hz : (j i).val = 0
  · rw [if_pos hz]
    have hfin : j i = ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ := Fin.ext hz
    rw [hfin, sbCutoffAt_zero]
  · rw [if_neg hz]
    by_cases hl : (j i).val = 2 * (spec i).depth + 1
    · rw [if_pos hl]
      have hfin : j i = ⟨2 * (spec i).depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ := Fin.ext hl
      rw [hfin, sbCutoffAt_term]
    · rw [if_neg hl]
      set t := ((j i).val - 1) / 2
      have ht_lt : t < (spec i).depth := by omega
      rw [if_pos ht_lt]
      by_cases hm : ((j i).val - 1) % 2 = 0
      · rw [if_pos hm]
        have hfin : j i = ⟨2 * t + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin, sbCutoffAt_shell (spec i) t ht_lt]
      · rw [if_neg hm]
        have hfin : j i = ⟨2 * t + 2, by unfold ShortBoxSpec.numConstraints; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin, sbCutoffAt_win (spec i) t ht_lt]

theorem ShortBoxFamilyP.hsbCutoffsList {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    P X (fun i => sbCutoffsList (spec i)) := by
  unfold sbCutoffsList
  refine hF.hnumC.ofFn hF.hsnumC ?_
  intro J Y σ hσ j hj
  exact (hF.pull hσ).hsbCutoffAt hj

theorem ShortBoxFamilyP.hsbPeriodsList {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    P X (fun i => sbPeriodsList (spec i)) := by
  unfold sbPeriodsList
  refine hF.hnumC.ofFn hF.hsnumC ?_
  intro J Y σ hσ j hj
  have hF' := hF.pull hσ
  unfold DampedFilter.period
  exact ((P.const Y 8).nmul hF'.hnumC).nmul ((hF'.hsbCutoffAt hj).nadd (P.const Y 1))

theorem ShortBoxFamilyP.hsbCutoffMax {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    ∃ mMax : I → ℕ, Small X mMax ∧
      ∀ i, ∀ k < (sbCutoffsList (spec i)).length, (sbCutoffsList (spec i)).getD k 0 ≤ mMax i := by
  -- Every `A_t ≤ max (2 * B₀) 1 ≤ 2 * B₀ + 1`, so every cutoff is `≤ 2 * m_x * (4 * ((2*B₀+1)^2 + 1))^2 * ((2*B₀+1)^2 + 1)`:
  let mMax : I → ℕ := fun i =>
    let Amax := 2 * (spec i).B₀ + 1
    let Bmax := Amax ^ 2 + 1
    let Hmax := (spec i).m_x * (4 * Bmax) ^ 2
    max ((spec i).m_x * (spec i).B₀ ^ 2) (Bmax * Hmax)
  have hsmMax : Small X mMax := by
    have hA : Small X (fun i => 2 * (spec i).B₀ + 1) := ((Small.const X 2).mul hF.hsB₀).succ
    have hB : Small X (fun i => (2 * (spec i).B₀ + 1) ^ 2 + 1) :=
      ((hA.mul hA).congr fun _ => (sq _).symm).succ
    have h4B : Small X (fun i => 4 * ((2 * (spec i).B₀ + 1) ^ 2 + 1)) := (Small.const X 4).mul hB
    have hH : Small X (fun i => (spec i).m_x * (4 * ((2 * (spec i).B₀ + 1) ^ 2 + 1)) ^ 2) :=
      hF.hsm.mul ((h4B.mul h4B).congr fun _ => (sq _).symm)
    have h0 : Small X (fun i => (spec i).m_x * (spec i).B₀ ^ 2) :=
      hF.hsm.mul ((hF.hsB₀.mul hF.hsB₀).congr fun _ => (sq _).symm)
    exact (h0.add (hB.mul hH)).mono fun i => by dsimp only [mMax]; omega
  refine ⟨mMax, hsmMax, fun i k hk => ?_⟩
  rw [sbCutoffsList_length] at hk
  rw [sbCutoffsList_getD (spec i) ⟨k, hk⟩]
  have hk' : k < 2 * (spec i).depth + 2 := hk
  by_cases h0 : k = 0
  · have hfin : (⟨k, hk⟩ : Fin (spec i).numConstraints) = ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ := Fin.ext h0
    rw [hfin, sbCutoffAt_zero]; exact le_max_left _ _
  · by_cases hl : k = 2 * (spec i).depth + 1
    · have hfin : (⟨k, hk⟩ : Fin (spec i).numConstraints) = ⟨2 * (spec i).depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ := Fin.ext hl
      rw [hfin, sbCutoffAt_term]; exact Nat.zero_le _
    · set t := (k - 1) / 2
      have ht : t < (spec i).depth := by omega
      have hAt_le : ((spec i).sched.getD t (0, 0)).1 ≤ 2 * (spec i).B₀ + 1 := by
        have hget : (spec i).sched.getD t (0, 0) = (spec i).sched[t]'ht :=
          List.getD_eq_getElem _ _ ht
        rw [hget]
        have hsp := shortBoxScheduleAux_spec (2 * (spec i).B₀) (shortBoxMaxDepth (2 * (spec i).B₀))
        have hAeq := (hsp.1 t ht).2.1
        have hWle : ((spec i).sched[t]'ht).2 ≤ 2 * (spec i).B₀ := by
          suffices ∀ m, ∀ p ∈ (shortBoxScheduleAux (2 * (spec i).B₀) m).2, p.2 ≤ 2 * (spec i).B₀ from
            this _ _ (List.getElem_mem ht)
          intro m; induction m with
          | zero => intro _ h; cases h
          | succ m ih =>
            dsimp only [shortBoxScheduleAux]; split_ifs with hgt
            · intro p hp; rcases List.mem_append.mp hp with h1 | h2
              · exact ih p h1
              · rw [List.mem_singleton.mp h2, shortBoxScheduleAux_fst]
                suffices ∀ n, shortBoxW (2 * (spec i).B₀) n ≤ 2 * (spec i).B₀ from this m
                intro n; induction n with
                | zero => exact le_rfl
                | succ n ihn =>
                  dsimp only [shortBoxW]; split_ifs with h'
                  · exact (shortBoxNextW_lt_of_gt h').le.trans ihn
                  · exact ihn
            · exact ih
        change ((shortBoxScheduleAux (2 * (spec i).B₀) (shortBoxMaxDepth (2 * (spec i).B₀))).2[t]'ht).1 ≤ _
        rw [hAeq]
        have := fifthRootCeil_le ((spec i).sched[t]'ht).2
        change fifthRootCeil ((spec i).sched[t]'ht).2 ≤ _
        omega
      have hH_le : shellCutoff ((spec i).sched.getD t (0, 0)).1 (spec i).m_x ≤
          (spec i).m_x * (4 * ((2 * (spec i).B₀ + 1) ^ 2 + 1)) ^ 2 := by
        unfold shellCutoff
        refine (Nat.div_le_self _ _).trans ?_
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.pow_le_pow_left hAt_le 2) 1)) 2)
      by_cases hmod : (k - 1) % 2 = 0
      · have hfin : (⟨k, hk⟩ : Fin (spec i).numConstraints) = ⟨2 * t + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin, sbCutoffAt_shell (spec i) t ht]
        have hB1 : 1 ≤ (2 * (spec i).B₀ + 1) ^ 2 + 1 := by omega
        exact (hH_le.trans (Nat.le_mul_of_pos_left _ hB1)).trans (le_max_right _ _)
      · have hfin : (⟨k, hk⟩ : Fin (spec i).numConstraints) = ⟨2 * t + 2, by unfold ShortBoxSpec.numConstraints; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin, sbCutoffAt_win (spec i) t ht]
        have hBle : ((spec i).sched.getD t (0, 0)).1 ^ 2 + 1 ≤ (2 * (spec i).B₀ + 1) ^ 2 + 1 :=
          Nat.add_le_add_right (Nat.pow_le_pow_left hAt_le 2) 1
        exact (Nat.mul_le_mul hBle hH_le).trans (le_max_right _ _)

theorem ShortBoxFamilyP.hsbWeightTables {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    P X (fun i => sbWeightTables (spec i)) := by
  unfold sbWeightTables
  obtain ⟨mMax, hsmMax, hm_le⟩ := hF.hsbCutoffMax
  have hrep : ∀ {n : I → ℕ} (hn : P X n) (hsn : Small X n),
      P X (fun i => List.replicate (n i) (1 : ℤ)) := fun hn hsn =>
    (hn.ofFn (f := fun _ _ => (1 : ℤ)) hsn (fun {_ _ _} _ _ _ => P.const _ (1 : ℤ))).congr fun i => by
      simp [List.ofFn_const]
  have h0 := hrep ((hF.hm.nmul ((hF.hB₀.nmul hF.hB₀).congr fun _ => (sq _).symm)).nadd (P.const X 1))
    ((hF.hsm.mul ((hF.hsB₀.mul hF.hsB₀).congr fun _ => (sq _).symm)).succ)
  have hmid : P X (fun i => ((List.range (spec i).depth).map fun t =>
      let A_t := ((spec i).sched.getD t (0, 0)).1
      let m_w := (A_t ^ 2 + 1) * shellCutoff A_t (spec i).m_x
      [((spec i).shellTables.getD t (1, [])).2, List.replicate (m_w + 1) 1]).flatten) := by
    have hmap : P X (fun i => (List.range (spec i).depth).map fun t =>
        let A_t := ((spec i).sched.getD t (0, 0)).1
        let m_w := (A_t ^ 2 + 1) * shellCutoff A_t (spec i).m_x
        [((spec i).shellTables.getD t (1, [])).2, List.replicate (m_w + 1) 1]) := by
      refine (hF.hdepth.range hF.hsdepth).map ?_
      intro J Y σ hσ j hj ht_p
      have hF' := hF.pull hσ
      have hA := (hF'.hsched.listGetD ht_p (P.const Y (0, 0))).fst
      have hB := ((hA.nmul hA).congr fun _ => (sq _).symm).nadd (P.const Y 1)
      have hH := hF'.hshellCutoff hA
      have hmw := hB.nmul hH
      have hsmw : Small Y (fun r =>
          let t := j r
          let A_t := ((spec (σ r)).sched.getD t (0, 0)).1
          (A_t ^ 2 + 1) * shellCutoff A_t (spec (σ r)).m_x + 1) := by
        refine ((hsmMax.pull hσ).succ).mono fun r => ?_
        have ht_lt : j r < (spec (σ r)).depth := List.mem_range.mp (hj r)
        have hidx_lt : 2 * j r + 2 < (sbCutoffsList (spec (σ r))).length := by
          rw [sbCutoffsList_length]; unfold ShortBoxSpec.numConstraints
          exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ht_lt Nat.two_pos) 2
        have h1 := hm_le (σ r) _ hidx_lt
        rw [sbCutoffsList_getD (spec (σ r)) ⟨_, by rw [sbCutoffsList_length] at hidx_lt; exact hidx_lt⟩,
          sbCutoffAt_win (spec (σ r)) _ ht_lt] at h1
        exact Nat.add_le_add_right h1 1
      have hc := (hF'.hshellTables.listGetD ht_p (P.const Y (1, []))).snd
      have hones : P Y (fun r => List.replicate
          ((((spec (σ r)).sched.getD (j r) (0, 0)).1 ^ 2 + 1) *
            shellCutoff ((spec (σ r)).sched.getD (j r) (0, 0)).1 (spec (σ r)).m_x + 1) (1 : ℤ)) :=
        ((hmw.nadd (P.const Y 1)).ofFn (f := fun _ _ => (1 : ℤ)) hsmw
          (fun {_ _ _} _ _ _ => P.const _ (1 : ℤ))).congr fun r => by
            rw [List.ofFn_const]
      exact hc.cons (hones.cons (P.const Y []))
    exact hmap.flatten
  exact (h0.cons (hmid.append ((P.const X [(1 : ℤ)]).cons (P.const X [])))).congr fun _ => by
    simp [List.flatMap_def]

theorem ShortBoxFamilyP.hsbWeightBits {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    P X (fun i => sbWeightBits (spec i)) ∧ Small X (fun i => sbWeightBits (spec i)) := by
  have hP : P X (fun i => sbWeightBits (spec i)) := by
    unfold sbWeightBits
    refine P.list_nmax (hF.hsbWeightTables.map ?_) (P.const X 1)
    intro J Y _ _ _ _ htbl
    exact P.list_nmax (htbl.map fun {_ _ _} _ _ _ hw => hw.natAbs.size) (P.const Y 0)
  have hS : Small X (fun i => sbWeightBits (spec i)) := by
    obtain ⟨k, hk⟩ := hF.hsbWeightTables.width
    refine ⟨k + 1, fun i => ?_⟩
    -- Every entry in `sbWeightTables` has `natAbs.size ≤ width (encode sbWeightTables)`:
    have hbd : ∀ (ls : List (List ℤ)) (a : ℕ),
        (∀ tbl ∈ ls, ∀ w ∈ tbl, w.natAbs.size ≤ (encode (sbWeightTables (spec i))).width) →
        a ≤ max (encode (sbWeightTables (spec i))).width 1 →
        (ls.map fun tbl => (tbl.map fun w => w.natAbs.size).foldl max 0).foldl max a ≤
          max (encode (sbWeightTables (spec i))).width 1 := by
      intro ls; induction ls with
      | nil => intro a _ ha; exact ha
      | cons tbl rest ih =>
        intro a hall ha
        simp only [List.map_cons, List.foldl_cons]
        refine ih (max a _) (fun t ht => hall t (List.mem_cons_of_mem _ ht)) (max_le ha ?_)
        have hinner : ∀ (ws : List ℤ) (b : ℕ),
            (∀ w ∈ ws, w.natAbs.size ≤ (encode (sbWeightTables (spec i))).width) →
            b ≤ max (encode (sbWeightTables (spec i))).width 1 →
            (ws.map fun w => w.natAbs.size).foldl max b ≤
              max (encode (sbWeightTables (spec i))).width 1 := by
          intro ws; induction ws with
          | nil => intro b _ hb; exact hb
          | cons w ws' ihw =>
            intro b hwa hb
            simp only [List.map_cons, List.foldl_cons]
            exact ihw _ (fun w' hw' => hwa w' (List.mem_cons_of_mem _ hw'))
              (max_le hb ((hwa w List.mem_cons_self).trans (le_max_left _ _)))
        exact hinner tbl 0 (hall tbl List.mem_cons_self) (Nat.zero_le _)
    have hmem_sz : ∀ tbl ∈ sbWeightTables (spec i), ∀ w ∈ tbl,
        w.natAbs.size ≤ (encode (sbWeightTables (spec i))).width := by
      have hmem_w : ∀ {α : Type} [Pack α] (a : α) (ls : List α),
          a ∈ ls → (encode a).width ≤ (encode ls).width := by
        intro α _ a ls; induction ls with
        | nil => intro h; cases h
        | cons x xs ih =>
          intro h; rcases List.mem_cons.mp h with rfl | ht
          · change (encode a).width ≤ (encode a).width + (encode xs).width + 1; omega
          · have := ih ht; change _ ≤ (encode x).width + (encode xs).width + 1; omega
      intro tbl htbl w hw
      have h1 := hmem_w tbl (sbWeightTables (spec i)) htbl
      have h2 := hmem_w w tbl hw
      have h3 : w.natAbs.size ≤ (encode w).width := by
        rw [width_encode_int]; omega
      omega
    have hle := hbd (sbWeightTables (spec i)) 1 hmem_sz (le_max_right _ _)
    have hwi := hk i
    have hpow : 1 ≤ ((X i).width + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    calc sbWeightBits (spec i)
        ≤ max (encode (sbWeightTables (spec i))).width 1 := hle
      _ ≤ ((X i).width + 2) ^ k := max_le hwi hpow
      _ ≤ ((X i).width + 2) ^ (k + 1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨hP, hS⟩

set_option maxHeartbeats 800000 in
theorem ShortBoxFamilyP.hsbBudgets {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    P X (fun i => sbMassBits (spec i)) ∧ Small X (fun i => sbMassBits (spec i)) ∧
    P X (fun i => sbLogNumBranches (spec i)) ∧ Small X (fun i => sbLogNumBranches (spec i)) ∧
    P X (fun i => sbLogNumFreqs (spec i)) ∧ Small X (fun i => sbLogNumFreqs (spec i)) ∧
    P X (fun i => sbPf (spec i)) ∧ Small X (fun i => sbPf (spec i)) ∧
    P X (fun i => sbLeafPrec (spec i)) ∧ Small X (fun i => sbLeafPrec (spec i)) ∧
    P X (fun i => sbLeafQAxis (spec i)) ∧ Small X (fun i => sbLeafQAxis (spec i)) ∧
    P X (fun i => sbAccPrec (spec i)) ∧ Small X (fun i => sbAccPrec (spec i)) := by
  have ⟨hwB_P, hwB_S⟩ := hF.hsbWeightBits
  have hm₀_P : P X (fun i => (spec i).m_x * (spec i).B₀ ^ 2) :=
    hF.hm.nmul ((hF.hB₀.nmul hF.hB₀).congr fun _ => (sq _).symm)
  have hm₀_S : Small X (fun i => (spec i).m_x * (spec i).B₀ ^ 2) :=
    hF.hsm.mul ((hF.hsB₀.mul hF.hsB₀).congr fun _ => (sq _).symm)
  have hsched_sum_P : P X (fun i => ((spec i).sched.map fun p =>
      (2 * shellCutoff p.1 (spec i).m_x + 4).size).sum) := by
    refine P.list_nsum (hF.hsched.map ?_)
    intro J Y σ hσ _ _ hp
    exact (((P.const Y 2).nmul ((hF.pull hσ).hshellCutoff hp.fst)).nadd (P.const Y 4)).size
  have hsched_sum_S : Small X (fun i => ((spec i).sched.map fun p =>
      (2 * shellCutoff p.1 (spec i).m_x + 4).size).sum) := by
    obtain ⟨mMax, hsmMax, hm_le⟩ := hF.hsbCutoffMax
    refine (hF.hsdepth.mul ((((Small.const X 2).mul hsmMax).add (Small.const X 4)))).mono fun i => ?_
    have hbd : ∀ k (l : List (ℕ × ℕ)), (∀ p ∈ l, (2 * shellCutoff p.1 (spec i).m_x + 4).size ≤ k) →
        (l.map fun p => (2 * shellCutoff p.1 (spec i).m_x + 4).size).sum ≤ l.length * k := by
      intro k l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hall; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        have h1 := hall a List.mem_cons_self
        have h2 := ih fun b hb => hall b (List.mem_cons_of_mem _ hb)
        omega
    refine hbd _ (spec i).sched fun p hp => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hp
    have hidx : 2 * t + 1 < (sbCutoffsList (spec i)).length := by
      rw [sbCutoffsList_length]; unfold ShortBoxSpec.numConstraints ShortBoxSpec.depth; omega
    have hle := hm_le i _ hidx
    rw [sbCutoffsList_getD (spec i) ⟨_, by rw [sbCutoffsList_length] at hidx; exact hidx⟩,
      sbCutoffAt_shell (spec i) t ht, List.getD_eq_getElem _ _ ht] at hle
    exact (nat_size_le_self _).trans (by omega)
  have hmass_P : P X (fun i => sbMassBits (spec i)) := by
    unfold sbMassBits
    exact (hF.hb₀.nadd (hF.hm.nmul (((P.const X 2).nmul hm₀_P).nadd (P.const X 4)).size)).nadd
      (((P.const X 2).nmul hF.hm).nmul hsched_sum_P)
  have hmass_S : Small X (fun i => sbMassBits (spec i)) := by
    unfold sbMassBits
    exact (hF.hsb₀.add (hF.hsm.mul (((Small.const X 2).mul hm₀_S).add (Small.const X 4) |>.mono fun _ => nat_size_le_self _))).add
      (((Small.const X 2).mul hF.hsm).mul hsched_sum_S)
  have hbr_P : P X (fun i => sbLogNumBranches (spec i)) := by
    unfold sbLogNumBranches
    exact (hF.hm.nadd (((P.const X 2).nmul hF.hdepth).nmul hF.hm)).nadd
      (hF.hm.nmul (((P.const X 32).nmul ((P.const X 2).nadd hF.hfinalW)).size))
  have hbr_S : Small X (fun i => sbLogNumBranches (spec i)) := by
    unfold sbLogNumBranches
    have hfw : Small X (fun i => (32 * (2 + (spec i).finalW)).size) :=
      ((Small.const X 32).mul ((Small.const X 2).add (Small.const X shortBoxThresh))).mono fun i =>
        (nat_size_le_self _).trans (Nat.mul_le_mul_left 32 (Nat.add_le_add_left (shortBoxFinalW_le _) 2))
    exact (hF.hsm.add (((Small.const X 2).mul hF.hsdepth).mul hF.hsm)).add (hF.hsm.mul hfw)
  have hfr_P : P X (fun i => sbLogNumFreqs (spec i)) :=
    P.list_nsum (hF.hsbPeriodsList.map fun {_ _ _} _ _ _ hr => hr.size)
  have hfr_S : Small X (fun i => sbLogNumFreqs (spec i)) := by
    obtain ⟨mMax, hsmMax, hm_le⟩ := hF.hsbCutoffMax
    refine (hF.hsnumC.mul ((Small.const X 8).mul (hF.hsnumC.mul hsmMax.succ))).mono fun i => ?_
    unfold sbLogNumFreqs
    have hbd : ∀ k (l : List ℕ), (∀ r ∈ l, r.size ≤ k) → (l.map Nat.size).sum ≤ l.length * k := by
      intro k l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hall; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        have h1 := hall a List.mem_cons_self
        have h2 := ih fun b hb => hall b (List.mem_cons_of_mem _ hb)
        omega
    calc ((sbPeriodsList (spec i)).map Nat.size).sum
        ≤ (sbPeriodsList (spec i)).length * (8 * ((spec i).numConstraints * (mMax i + 1))) := by
          refine hbd (8 * ((spec i).numConstraints * (mMax i + 1))) (sbPeriodsList (spec i)) fun r hr => ?_
          simp only [sbPeriodsList, List.mem_ofFn] at hr
          obtain ⟨j, rfl⟩ := hr
          have hmj : sbCutoffAt (spec i) j ≤ mMax i := by
            have h0 := hm_le i j.val (by rw [sbCutoffsList_length]; exact j.isLt)
            rwa [sbCutoffsList_getD (spec i) j] at h0
          refine (nat_size_le_self _).trans ?_
          change 8 * (spec i).numConstraints * (sbCutoffAt (spec i) j + 1) ≤
            8 * ((spec i).numConstraints * (mMax i + 1))
          rw [mul_assoc]
          exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (spec i).numConstraints (Nat.add_le_add_right hmj 1))
      _ = (spec i).numConstraints * (8 * ((spec i).numConstraints * (mMax i + 1))) := by
          rw [sbPeriodsList_length]
  have hPf_P : P X (fun i => sbPf (spec i)) := by
    unfold sbPf
    exact (((((P.const X 1).nadd hF.hM_sb).nadd hbr_P).nadd hmass_P).nadd hwB_P).nadd (P.const X 4)
  have hPf_S : Small X (fun i => sbPf (spec i)) := by
    unfold sbPf
    exact (((((Small.const X 1).add hF.hsM_sb).add hbr_S).add hmass_S).add hwB_S).add (Small.const X 4)
  have hcn_P : P X (fun i => sbLogCoeffNorm (spec i)) :=
    hF.hnumC.nmul (((P.const X 5).nmul hPf_P).nadd hwB_P)
  have hcn_S : Small X (fun i => sbLogCoeffNorm (spec i)) :=
    hF.hsnumC.mul (((Small.const X 5).mul hPf_S).add hwB_S)
  have hlt_P : P X (fun i => sbLogTotalSteps (spec i)) := hbr_P.nadd hfr_P
  have hlt_S : Small X (fun i => sbLogTotalSteps (spec i)) := hbr_S.add hfr_S
  have hmax_P : P X (fun i => max (sbMassBits (spec i)) (sbLogCoeffNorm (spec i))) :=
    ((hmass_P.nle hcn_P).ite hcn_P hmass_P).congr fun _ => by simp [max_def]
  have hmax_S : Small X (fun i => max (sbMassBits (spec i)) (sbLogCoeffNorm (spec i))) :=
    (hmass_S.add hcn_S).mono fun _ => by omega
  have hlp_P : P X (fun i => sbLeafPrec (spec i)) :=
    ((hF.hM_sb.nadd hlt_P).nadd hmax_P).nadd (P.const X 10)
  have hlp_S : Small X (fun i => sbLeafPrec (spec i)) :=
    ((hF.hsM_sb.add hlt_S).add hmax_S).add (Small.const X 10)
  have hqa_P : P X (fun i => sbLeafQAxis (spec i)) :=
    ((hlp_P.nadd (hF.hnumC.nmul ((((P.const X 5).nmul hPf_P).nadd hwB_P).nadd (P.const X 2)))).nadd
      hF.hnumC.size).nadd (P.const X 4)
  have hqa_S : Small X (fun i => sbLeafQAxis (spec i)) :=
    ((hlp_S.add (hF.hsnumC.mul ((((Small.const X 5).mul hPf_S).add hwB_S).add (Small.const X 2)))).add
      (hF.hsnumC.mono fun _ => nat_size_le_self _)).add (Small.const X 4)
  have hap_P : P X (fun i => sbAccPrec (spec i)) := (hF.hM_sb.nadd hlt_P).nadd (P.const X 8)
  have hap_S : Small X (fun i => sbAccPrec (spec i)) := (hF.hsM_sb.add hlt_S).add (Small.const X 8)
  exact ⟨hmass_P, hmass_S, hbr_P, hbr_S, hfr_P, hfr_S, hPf_P, hPf_S, hlp_P, hlp_S, hqa_P, hqa_S, hap_P, hap_S⟩

set_option maxHeartbeats 800000 in
theorem ShortBoxFamilyP.hsbConstraintAff3 {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec)
    {e0 : I → ℕ} {br u : I → List ℕ} {j : ∀ i, Fin (spec i).numConstraints}
    (he0 : P X e0) (hbr : P X br) (hu : P X u) (hj : P X j) :
    P X (fun i => sbConstraintAff3 (spec i) (e0 i) (br i) (u i) (j i)) := by
  have htot_pos : ∀ i, 0 < (spec i).totalDim := fun i => by
    have h1 := (hF.valid i).mx_pos
    have h2 := (spec i).s_add_mx_le_totalDim
    omega
  have hz0 : P X (fun i => (⟨0, htot_pos i⟩ : Fin (spec i).totalDim)) :=
    (P.const X 0).finMk htot_pos
  have h0_branch : P X (fun i => List.ofFn fun q : Fin (spec i).m_x =>
      let ix : Fin (spec i).totalDim := ⟨(spec i).s + q.val, by
        have := (spec i).s_add_mx_le_totalDim; omega⟩
      Aff3.mk ![ix, ⟨0, htot_pos i⟩, ⟨0, htot_pos i⟩] ![(1 : ℚ), 0, 0] 0) := by
    refine hF.hm.ofFn hF.hsm ?_
    intro J Y σ hσ q hq
    have hF' := hF.pull hσ
    have hix : P Y (fun r => (⟨(spec (σ r)).s + (q r).val, by
        have := (spec (σ r)).s_add_mx_le_totalDim; omega⟩ : Fin (spec (σ r)).totalDim)) :=
      (hF'.hs.nadd hq.finVal).finMk fun r => by have := (spec (σ r)).s_add_mx_le_totalDim; omega
    exact P.mkAff3 (P.vec3 hix (hz0.pull hσ) (hz0.pull hσ))
      (P.vec3 (P.const Y 1) (P.const Y 0) (P.const Y 0)) (P.const Y 0)
  have hlast_branch : P X (fun i => List.ofFn fun q : Fin (spec i).m_x =>
      let yv := yVar (spec i).s (spec i).m_x (spec i).lo (spec i).hi (e0 i) (br i) (spec i).depth q
      let iy : Fin (spec i).totalDim := ⟨yv.1, yVar_idx_lt_totalDim (spec i) (e0 i) (br i) le_rfl q⟩
      Aff3.mk ![iy, ⟨0, htot_pos i⟩, ⟨0, htot_pos i⟩] ![(1 : ℚ), 0, 0]
        (yv.2 - ((u i).getD q.val 0 : ℤ) : ℚ)) := by
    refine hF.hm.ofFn hF.hsm ?_
    intro J Y σ hσ q hq
    have hF' := hF.pull hσ
    have hyv := P.yVar hF'.hs hF'.hm hF'.hsm hF'.hlo hF'.hhi (he0.pull hσ) (hbr.pull hσ)
      hF'.hdepth hF'.hsdepth hq
    have hiy := hyv.fst.finMk fun r => yVar_idx_lt_totalDim (spec (σ r)) (e0 (σ r)) (br (σ r)) le_rfl (q r)
    have hsh : P Y (fun r =>
        ((ShortBoxMath.yVar (spec (σ r)).s (spec (σ r)).m_x (spec (σ r)).lo (spec (σ r)).hi
            (e0 (σ r)) (br (σ r)) (spec (σ r)).depth (q r)).2 : ℚ) -
          (((u (σ r)).getD (q r).val 0 : ℤ) : ℚ)) :=
      ((hyv.snd.isub (((hu.pull hσ).listGetD hq.finVal (P.const Y 0)).intCast)).qint).congr fun _ => by
        push_cast; rfl
    exact P.mkAff3 (P.vec3 hiy (hz0.pull hσ) (hz0.pull hσ))
      (P.vec3 (P.const Y 1) (P.const Y 0) (P.const Y 0)) hsh
  have ht_fn : P X (fun i => ((j i).val - 1) / 2) := (hj.finVal.nsub (P.const X 1)).ndiv (P.const X 2)
  have hst_fn : Small X (fun i => ((j i).val - 1) / 2) :=
    hF.hsnumC.mono fun i => by have := (j i).isLt; omega
  have hmid_branch : P X (fun i =>
      let t := ((j i).val - 1) / 2
      if ht : t < (spec i).depth then
        let A_t : ℕ := ((spec i).sched.getD t (0, 0)).1
        let B_t : ℕ := A_t ^ 2 + 1
        if ((j i).val - 1) % 2 = 0 then
          (List.ofFn fun q : Fin (spec i).m_x =>
            let yv := yVar (spec i).s (spec i).m_x (spec i).lo (spec i).hi (e0 i) (br i) t q
            let iy : Fin (spec i).totalDim := ⟨yv.1, yVar_idx_lt_totalDim (spec i) (e0 i) (br i) ht.le q⟩
            let iv : Fin (spec i).totalDim := ⟨(spec i).s + (spec i).m_x * (2 * t + 1) + q.val, by
              unfold ShortBoxSpec.totalDim
              have h1 : 2 * t + 2 ≤ 2 * (spec i).depth + 1 := by omega
              have h2 : (spec i).m_x * (2 * t + 1) + (spec i).m_x = (spec i).m_x * (2 * t + 2) := by ring
              have h3 : (spec i).m_x * (2 * t + 2) ≤ (spec i).m_x * (2 * (spec i).depth + 1) :=
                Nat.mul_le_mul_left _ h1
              omega⟩
            let iw : Fin (spec i).totalDim := ⟨(spec i).s + (spec i).m_x * (2 * t + 2) + q.val, by
              unfold ShortBoxSpec.totalDim
              have h1 : 2 * t + 3 ≤ 2 * (spec i).depth + 1 := by omega
              have h2 : (spec i).m_x * (2 * t + 2) + (spec i).m_x = (spec i).m_x * (2 * t + 3) := by ring
              have h3 : (spec i).m_x * (2 * t + 3) ≤ (spec i).m_x * (2 * (spec i).depth + 1) :=
                Nat.mul_le_mul_left _ h1
              omega⟩
            Aff3.mk ![iy, iv, iw] ![1, -((B_t : ℤ) : ℚ), -((A_t : ℤ) : ℚ)] (yv.2 : ℚ)) ++
          (List.ofFn fun q : Fin (spec i).m_x =>
            let iw : Fin (spec i).totalDim := ⟨(spec i).s + (spec i).m_x * (2 * t + 2) + q.val, by
              unfold ShortBoxSpec.totalDim
              have h1 : 2 * t + 3 ≤ 2 * (spec i).depth + 1 := by omega
              have h2 : (spec i).m_x * (2 * t + 2) + (spec i).m_x = (spec i).m_x * (2 * t + 3) := by ring
              have h3 : (spec i).m_x * (2 * t + 3) ≤ (spec i).m_x * (2 * (spec i).depth + 1) :=
                Nat.mul_le_mul_left _ h1
              omega⟩
            Aff3.mk ![iw, ⟨0, htot_pos i⟩, ⟨0, htot_pos i⟩] ![1, 0, 0] 0)
        else
          List.ofFn fun q : Fin (spec i).m_x =>
            let yv := yVar (spec i).s (spec i).m_x (spec i).lo (spec i).hi (e0 i) (br i) t q
            let iy : Fin (spec i).totalDim := ⟨yv.1, yVar_idx_lt_totalDim (spec i) (e0 i) (br i) ht.le q⟩
            if (br i).getD (t * (spec i).m_x + q.val) 0 ≠ 0 then
              Aff3.mk ![iy, ⟨0, htot_pos i⟩, ⟨0, htot_pos i⟩] ![1, 0, 0] (yv.2 : ℚ)
            else
              Aff3.mk ![⟨0, htot_pos i⟩, ⟨0, htot_pos i⟩, ⟨0, htot_pos i⟩] ![0, 0, 0] 0
      else []) := by
    refine P.dite (ht_fn.nlt hF.hdepth) ?_ (fun {_ _ _} _ _ => P.of_encode (P.const _ ([] : List ℕ)) fun _ => rfl)
    intro J Y σ hσ ht_lt
    have hF' := hF.pull hσ
    have ht' := ht_fn.pull hσ
    have hst' := hst_fn.pull hσ
    have hA := (hF'.hsched.listGetD ht' (P.const Y (0, 0))).fst
    have hB := ((hA.nmul hA).congr fun _ => (sq _).symm).nadd (P.const Y 1)
    have hsh1 : P Y (fun r => List.ofFn fun q : Fin (spec (σ r)).m_x =>
        let t := ((j (σ r)).val - 1) / 2
        let A_t : ℕ := ((spec (σ r)).sched.getD t (0, 0)).1
        let B_t : ℕ := A_t ^ 2 + 1
        let yv := yVar (spec (σ r)).s (spec (σ r)).m_x (spec (σ r)).lo (spec (σ r)).hi
          (e0 (σ r)) (br (σ r)) t q
        let iy : Fin (spec (σ r)).totalDim :=
          ⟨yv.1, yVar_idx_lt_totalDim (spec (σ r)) (e0 (σ r)) (br (σ r)) (ht_lt r).le q⟩
        let iv : Fin (spec (σ r)).totalDim :=
          ⟨(spec (σ r)).s + (spec (σ r)).m_x * (2 * t + 1) + q.val, by
            unfold ShortBoxSpec.totalDim
            have h1 : 2 * t + 2 ≤ 2 * (spec (σ r)).depth + 1 := by have := ht_lt r; omega
            have h2 : (spec (σ r)).m_x * (2 * t + 1) + (spec (σ r)).m_x = (spec (σ r)).m_x * (2 * t + 2) := by ring
            have h3 : (spec (σ r)).m_x * (2 * t + 2) ≤ (spec (σ r)).m_x * (2 * (spec (σ r)).depth + 1) :=
              Nat.mul_le_mul_left _ h1
            omega⟩
        let iw : Fin (spec (σ r)).totalDim :=
          ⟨(spec (σ r)).s + (spec (σ r)).m_x * (2 * t + 2) + q.val, by
            unfold ShortBoxSpec.totalDim
            have h1 : 2 * t + 3 ≤ 2 * (spec (σ r)).depth + 1 := by have := ht_lt r; omega
            have h2 : (spec (σ r)).m_x * (2 * t + 2) + (spec (σ r)).m_x = (spec (σ r)).m_x * (2 * t + 3) := by ring
            have h3 : (spec (σ r)).m_x * (2 * t + 3) ≤ (spec (σ r)).m_x * (2 * (spec (σ r)).depth + 1) :=
              Nat.mul_le_mul_left _ h1
            omega⟩
        Aff3.mk ![iy, iv, iw] ![1, -((B_t : ℤ) : ℚ), -((A_t : ℤ) : ℚ)] (yv.2 : ℚ)) := by
      refine hF'.hm.ofFn hF'.hsm ?_
      intro K Z τ hτ q hq
      have hF'' := hF'.pull hτ
      have ht'' := ht'.pull hτ
      have hyv := P.yVar hF''.hs hF''.hm hF''.hsm hF''.hlo hF''.hhi
        (he0.pull (hσ.trans hτ)) (hbr.pull (hσ.trans hτ)) ht'' (hst'.pull hτ) hq
      have hiy := hyv.fst.finMk fun k =>
        yVar_idx_lt_totalDim (spec (σ (τ k))) (e0 (σ (τ k))) (br (σ (τ k))) (ht_lt (τ k)).le (q k)
      have hiv : P Z (fun k => (⟨(spec (σ (τ k))).s + (spec (σ (τ k))).m_x *
          (2 * (((j (σ (τ k))).val - 1) / 2) + 1) + (q k).val, by
            unfold ShortBoxSpec.totalDim
            have h1 : 2 * (((j (σ (τ k))).val - 1) / 2) + 2 ≤ 2 * (spec (σ (τ k))).depth + 1 := by
              have := ht_lt (τ k); omega
            have h2 : (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 1) + (spec (σ (τ k))).m_x =
                (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 2) := by ring
            have h3 : (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 2) ≤
                (spec (σ (τ k))).m_x * (2 * (spec (σ (τ k))).depth + 1) := Nat.mul_le_mul_left _ h1
            omega⟩ : Fin (spec (σ (τ k))).totalDim)) :=
        ((hF''.hs.nadd (hF''.hm.nmul (((P.const Z 2).nmul ht'').nadd (P.const Z 1)))).nadd
          hq.finVal).finMk fun k => by
            unfold ShortBoxSpec.totalDim
            have h1 : 2 * (((j (σ (τ k))).val - 1) / 2) + 2 ≤ 2 * (spec (σ (τ k))).depth + 1 := by
              have := ht_lt (τ k); omega
            have h2 : (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 1) + (spec (σ (τ k))).m_x =
                (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 2) := by ring
            have h3 : (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 2) ≤
                (spec (σ (τ k))).m_x * (2 * (spec (σ (τ k))).depth + 1) := Nat.mul_le_mul_left _ h1
            omega
      have hiw : P Z (fun k => (⟨(spec (σ (τ k))).s + (spec (σ (τ k))).m_x *
          (2 * (((j (σ (τ k))).val - 1) / 2) + 2) + (q k).val, by
            unfold ShortBoxSpec.totalDim
            have h1 : 2 * (((j (σ (τ k))).val - 1) / 2) + 3 ≤ 2 * (spec (σ (τ k))).depth + 1 := by
              have := ht_lt (τ k); omega
            have h2 : (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 2) + (spec (σ (τ k))).m_x =
                (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 3) := by ring
            have h3 : (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 3) ≤
                (spec (σ (τ k))).m_x * (2 * (spec (σ (τ k))).depth + 1) := Nat.mul_le_mul_left _ h1
            omega⟩ : Fin (spec (σ (τ k))).totalDim)) :=
        ((hF''.hs.nadd (hF''.hm.nmul (((P.const Z 2).nmul ht'').nadd (P.const Z 2)))).nadd
          hq.finVal).finMk fun k => by
            unfold ShortBoxSpec.totalDim
            have h1 : 2 * (((j (σ (τ k))).val - 1) / 2) + 3 ≤ 2 * (spec (σ (τ k))).depth + 1 := by
              have := ht_lt (τ k); omega
            have h2 : (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 2) + (spec (σ (τ k))).m_x =
                (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 3) := by ring
            have h3 : (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 3) ≤
                (spec (σ (τ k))).m_x * (2 * (spec (σ (τ k))).depth + 1) := Nat.mul_le_mul_left _ h1
            omega
      exact P.mkAff3 (P.vec3 hiy hiv hiw)
        (P.vec3 (P.const Z 1) (hB.pull hτ).intCast.qint.qneg (hA.pull hτ).intCast.qint.qneg)
        hyv.snd.qint
    have hsh2 : P Y (fun r => List.ofFn fun q : Fin (spec (σ r)).m_x =>
        let t := ((j (σ r)).val - 1) / 2
        let iw : Fin (spec (σ r)).totalDim :=
          ⟨(spec (σ r)).s + (spec (σ r)).m_x * (2 * t + 2) + q.val, by
            unfold ShortBoxSpec.totalDim
            have h1 : 2 * t + 3 ≤ 2 * (spec (σ r)).depth + 1 := by have := ht_lt r; omega
            have h2 : (spec (σ r)).m_x * (2 * t + 2) + (spec (σ r)).m_x = (spec (σ r)).m_x * (2 * t + 3) := by ring
            have h3 : (spec (σ r)).m_x * (2 * t + 3) ≤ (spec (σ r)).m_x * (2 * (spec (σ r)).depth + 1) :=
              Nat.mul_le_mul_left _ h1
            omega⟩
        Aff3.mk ![iw, ⟨0, htot_pos (σ r)⟩, ⟨0, htot_pos (σ r)⟩] ![1, 0, 0] 0) := by
      refine hF'.hm.ofFn hF'.hsm ?_
      intro K Z τ hτ q hq
      have hF'' := hF'.pull hτ
      have ht'' := ht'.pull hτ
      have hiw : P Z (fun k => (⟨(spec (σ (τ k))).s + (spec (σ (τ k))).m_x *
          (2 * (((j (σ (τ k))).val - 1) / 2) + 2) + (q k).val, by
            unfold ShortBoxSpec.totalDim
            have h1 : 2 * (((j (σ (τ k))).val - 1) / 2) + 3 ≤ 2 * (spec (σ (τ k))).depth + 1 := by
              have := ht_lt (τ k); omega
            have h2 : (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 2) + (spec (σ (τ k))).m_x =
                (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 3) := by ring
            have h3 : (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 3) ≤
                (spec (σ (τ k))).m_x * (2 * (spec (σ (τ k))).depth + 1) := Nat.mul_le_mul_left _ h1
            omega⟩ : Fin (spec (σ (τ k))).totalDim)) :=
        ((hF''.hs.nadd (hF''.hm.nmul (((P.const Z 2).nmul ht'').nadd (P.const Z 2)))).nadd
          hq.finVal).finMk fun k => by
            unfold ShortBoxSpec.totalDim
            have h1 : 2 * (((j (σ (τ k))).val - 1) / 2) + 3 ≤ 2 * (spec (σ (τ k))).depth + 1 := by
              have := ht_lt (τ k); omega
            have h2 : (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 2) + (spec (σ (τ k))).m_x =
                (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 3) := by ring
            have h3 : (spec (σ (τ k))).m_x * (2 * (((j (σ (τ k))).val - 1) / 2) + 3) ≤
                (spec (σ (τ k))).m_x * (2 * (spec (σ (τ k))).depth + 1) := Nat.mul_le_mul_left _ h1
            omega
      exact P.mkAff3 (P.vec3 hiw (hz0.pull (hσ.trans hτ)) (hz0.pull (hσ.trans hτ)))
        (P.vec3 (P.const Z 1) (P.const Z 0) (P.const Z 0)) (P.const Z 0)
    have hwin : P Y (fun r => List.ofFn fun q : Fin (spec (σ r)).m_x =>
        let t := ((j (σ r)).val - 1) / 2
        let yv := yVar (spec (σ r)).s (spec (σ r)).m_x (spec (σ r)).lo (spec (σ r)).hi
          (e0 (σ r)) (br (σ r)) t q
        let iy : Fin (spec (σ r)).totalDim :=
          ⟨yv.1, yVar_idx_lt_totalDim (spec (σ r)) (e0 (σ r)) (br (σ r)) (ht_lt r).le q⟩
        if (br (σ r)).getD (t * (spec (σ r)).m_x + q.val) 0 ≠ 0 then
          Aff3.mk ![iy, ⟨0, htot_pos (σ r)⟩, ⟨0, htot_pos (σ r)⟩] ![1, 0, 0] (yv.2 : ℚ)
        else
          Aff3.mk ![⟨0, htot_pos (σ r)⟩, ⟨0, htot_pos (σ r)⟩, ⟨0, htot_pos (σ r)⟩] ![0, 0, 0] 0) := by
      refine hF'.hm.ofFn hF'.hsm ?_
      intro K Z τ hτ q hq
      have hF'' := hF'.pull hτ
      have ht'' := ht'.pull hτ
      have hyv := P.yVar hF''.hs hF''.hm hF''.hsm hF''.hlo hF''.hhi
        (he0.pull (hσ.trans hτ)) (hbr.pull (hσ.trans hτ)) ht'' (hst'.pull hτ) hq
      have hiy := hyv.fst.finMk fun k =>
        yVar_idx_lt_totalDim (spec (σ (τ k))) (e0 (σ (τ k))) (br (σ (τ k))) (ht_lt (τ k)).le (q k)
      have hz0' := hz0.pull (hσ.trans hτ)
      have hcond := (((hbr.pull (hσ.trans hτ)).listGetD
        ((ht''.nmul hF''.hm).nadd hq.finVal) (P.const Z 0)).eq (P.const Z 0)).bnot
      have hpos := P.mkAff3 (P.vec3 hiy hz0' hz0')
        (P.vec3 (P.const Z 1) (P.const Z 0) (P.const Z 0)) hyv.snd.qint
      have hneg := P.mkAff3 (P.vec3 hz0' hz0' hz0')
        (P.vec3 (P.const Z 0) (P.const Z 0) (P.const Z 0)) (P.const Z 0)
      exact (hcond.bite hpos hneg).congr fun _ => by simp
    have hmod := (((hj.pull hσ).finVal.nsub (P.const Y 1)).nmod (P.const Y 2)).eq (P.const Y 0)
    exact (hmod.ite (hsh1.append hsh2) hwin).congr fun _ => rfl
  have h0c := hj.finVal.eq (P.const X 0)
  have hlc := hj.finVal.eq (((P.const X 2).nmul hF.hdepth).nadd (P.const X 1))
  refine (h0c.ite h0_branch (hlc.ite hlast_branch hmid_branch)).congr fun i => ?_
  unfold sbConstraintAff3
  rw [dif_pos (htot_pos i)]

theorem ShortBoxFamilyP.hsbQuadMat {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec)
    {Pf e0 : I → ℕ} {br u : I → List ℕ}
    (hPf : P X Pf) (he0 : P X e0) (hbr : P X br) (hu : P X u) :
    P X (fun i => sbQuadMat (spec i) (Pf i) (e0 i) (br i) (u i)) := by
  refine Program.fin_matrix hF.htotalDim hF.hstotalDim hF.htotalDim hF.hstotalDim ?_
  intro J Y σ hσ r c hr hc
  have hF' := hF.pull hσ
  have hA_term : P Y (fun t =>
      if hr' : (r t).val < (spec (σ t)).s then
        if hc' : (c t).val < (spec (σ t)).s then
          (spec (σ t)).A₀ ⟨(r t).val, hr'⟩ ⟨(c t).val, hc'⟩
        else 0
      else 0) := by
    refine P.dite (hr.finVal.nlt hF'.hs) ?_ (fun _ _ => P.const _ (0 : ℚ))
    intro K Z τ hτ hrlt
    refine P.dite ((hc.pull hτ).finVal.nlt (hF'.hs.pull hτ)) ?_ (fun _ _ => P.const _ (0 : ℚ))
    intro L W υ hυ hclt
    exact Program.fin_matrix_entry (hF'.hA₀.pull (hτ.trans hυ))
      (((hr.pull (hτ.trans hυ)).finVal).finMk fun l => hrlt (υ l))
      (((hc.pull (hτ.trans hυ)).finVal).finMk hclt)
  have hg1_term : P Y (fun t =>
      if hr' : (spec (σ t)).s ≤ (r t).val ∧ (r t).val < (spec (σ t)).s + (spec (σ t)).m_x then
        if (r t).val = (c t).val then
          (spec (σ t)).g1Diag ⟨(r t).val - (spec (σ t)).s, by omega⟩
        else 0
      else 0) := by
    have hcond := ((hF'.hs.nle hr.finVal).band (hr.finVal.nlt (hF'.hs.nadd hF'.hm))).congr
      fun _ => (Bool.decide_and _ _).symm
    refine P.dite hcond ?_ (fun _ _ => P.const _ (0 : ℚ))
    intro K Z τ hτ hbd
    have hidx : P Z (fun k => (⟨(r (τ k)).val - (spec (σ (τ k))).s, by have := hbd k; omega⟩ : Fin (spec (σ (τ k))).m_x)) :=
      ((hr.pull hτ).finVal.nsub (hF'.hs.pull hτ)).finMk fun k => by have := hbd k; omega
    have hval := Program.fin_entry (hF'.hg1Diag.pull hτ) hidx
    exact ((hr.pull hτ).finVal.eq (hc.pull hτ).finVal).ite hval (P.const Z 0)
  have hsum_term : P Y (fun t =>
      ∑ j : Fin (spec (σ t)).numConstraints,
        let w : ℚ := ((Pf (σ t) : ℚ) / ((sbCutoffAt (spec (σ t)) j + 1 : ℕ) : ℚ))
        ((sbConstraintAff3 (spec (σ t)) (e0 (σ t)) (br (σ t)) (u (σ t)) j).map
          fun f => f.sqMat w (r t) (c t)).sum) := by
    refine hF'.hnumC.qsumFin hF'.hsnumC ?_
    intro K Z τ hτ j hj
    have hF'' := hF'.pull hτ
    have hw := (hPf.pull (hσ.trans hτ)).qnat.qdiv ((hF''.hsbCutoffAt hj).nadd (P.const Z 1)).qnat
    have haff := hF''.hsbConstraintAff3 (he0.pull (hσ.trans hτ)) (hbr.pull (hσ.trans hτ))
      (hu.pull (hσ.trans hτ)) hj
    exact P.list_qsum (haff.map fun {_ _ _} hυ _ _ hf =>
      P.aff3_sqMat_entry hf (hw.pull hυ) (hr.pull (hτ.trans hυ)) (hc.pull (hτ.trans hυ)))
  exact ((hA_term.qadd hg1_term).qadd hsum_term).congr fun _ => rfl

theorem ShortBoxFamilyP.hsbQuadLin {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec)
    {Pf e0 : I → ℕ} {br u : I → List ℕ}
    (hPf : P X Pf) (he0 : P X e0) (hbr : P X br) (hu : P X u) :
    P X (fun i => sbQuadLin (spec i) (Pf i) (e0 i) (br i) (u i)) := by
  refine Program.fin_vec hF.htotalDim hF.hstotalDim ?_
  intro J Y σ hσ r hr
  have hF' := hF.pull hσ
  have hβ_term : P Y (fun t => if hr' : (r t).val < (spec (σ t)).s then
      (spec (σ t)).β₀ ⟨(r t).val, hr'⟩ else 0) := by
    refine P.dite (hr.finVal.nlt hF'.hs) ?_ (fun _ _ => P.const _ (0 : ℚ))
    intro K Z τ hτ hrlt
    exact Program.fin_entry (hF'.hβ₀.pull hτ) ((hr.pull hτ).finVal.finMk hrlt)
  have hg1_term : P Y (fun t =>
      if hr' : (spec (σ t)).s ≤ (r t).val ∧ (r t).val < (spec (σ t)).s + (spec (σ t)).m_x then
        (spec (σ t)).g1Lin ⟨(r t).val - (spec (σ t)).s, by omega⟩ else 0) := by
    have hcond := ((hF'.hs.nle hr.finVal).band (hr.finVal.nlt (hF'.hs.nadd hF'.hm))).congr
      fun _ => (Bool.decide_and _ _).symm
    refine P.dite hcond ?_ (fun _ _ => P.const _ (0 : ℚ))
    intro K Z τ hτ hbd
    exact Program.fin_entry (hF'.hg1Lin.pull hτ)
      (((hr.pull hτ).finVal.nsub (hF'.hs.pull hτ)).finMk fun k => by have := hbd k; omega)
  have hsum_term : P Y (fun t =>
      ∑ j : Fin (spec (σ t)).numConstraints,
        let w : ℚ := ((Pf (σ t) : ℚ) / ((sbCutoffAt (spec (σ t)) j + 1 : ℕ) : ℚ))
        ((sbConstraintAff3 (spec (σ t)) (e0 (σ t)) (br (σ t)) (u (σ t)) j).map
          fun f => f.sqLin w (r t)).sum) := by
    refine hF'.hnumC.qsumFin hF'.hsnumC ?_
    intro K Z τ hτ j hj
    have hF'' := hF'.pull hτ
    have hw := (hPf.pull (hσ.trans hτ)).qnat.qdiv ((hF''.hsbCutoffAt hj).nadd (P.const Z 1)).qnat
    have haff := hF''.hsbConstraintAff3 (he0.pull (hσ.trans hτ)) (hbr.pull (hσ.trans hτ))
      (hu.pull (hσ.trans hτ)) hj
    exact P.list_qsum (haff.map fun {_ _ _} hυ _ _ hf =>
      P.aff3_sqLin_entry hf (hw.pull hυ) (hr.pull (hτ.trans hυ)))
  exact ((hβ_term.qadd hg1_term).qadd hsum_term).congr fun _ => rfl

theorem ShortBoxFamilyP.hsbQuadConst {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec)
    {Pf e0 : I → ℕ} {br u : I → List ℕ}
    (hPf : P X Pf) (he0 : P X e0) (hbr : P X br) (hu : P X u) :
    P X (fun i => sbQuadConst (spec i) (Pf i) (e0 i) (br i) (u i)) := by
  unfold sbQuadConst
  refine (hF.hγ₀.qadd hF.hg1Const).qadd (hF.hnumC.qsumFin hF.hsnumC ?_)
  intro J Y σ hσ j hj
  have hF' := hF.pull hσ
  have hw := (hPf.pull hσ).qnat.qdiv ((hF'.hsbCutoffAt hj).nadd (P.const Y 1)).qnat
  have haff := hF'.hsbConstraintAff3 (he0.pull hσ) (hbr.pull hσ) (hu.pull hσ) hj
  exact P.list_qsum (haff.map fun {_ _ _} hτ _ _ hf => P.aff3_sqConst hf (hw.pull hτ))

theorem ShortBoxFamilyP.hsbPhaseMat {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec)
    {e0 : I → ℕ} {br u fr : I → List ℕ}
    (he0 : P X e0) (hbr : P X br) (hu : P X u) (hfr : P X fr) :
    P X (fun i => sbPhaseMat (spec i) (e0 i) (br i) (u i) (fr i)) := by
  refine Program.fin_matrix hF.htotalDim hF.hstotalDim hF.htotalDim hF.hstotalDim ?_
  intro J Y σ hσ r c hr hc
  have hF' := hF.pull hσ
  have hC_term : P Y (fun t =>
      if hr' : (r t).val < (spec (σ t)).s + (spec (σ t)).m_x then
        if hc' : (c t).val < (spec (σ t)).s + (spec (σ t)).m_x then
          (spec (σ t)).C_zx ⟨(r t).val, hr'⟩ ⟨(c t).val, hc'⟩
        else 0
      else 0) := by
    refine P.dite (hr.finVal.nlt (hF'.hs.nadd hF'.hm)) ?_ (fun _ _ => P.const _ (0 : ℚ))
    intro K Z τ hτ hrlt
    refine P.dite ((hc.pull hτ).finVal.nlt ((hF'.hs.nadd hF'.hm).pull hτ)) ?_ (fun _ _ => P.const _ (0 : ℚ))
    intro L W υ hυ hclt
    exact Program.fin_matrix_entry (hF'.hC_zx.pull (hτ.trans hυ))
      (((hr.pull (hτ.trans hυ)).finVal).finMk fun l => hrlt (υ l))
      (((hc.pull (hτ.trans hυ)).finVal).finMk hclt)
  have hsum_term : P Y (fun t =>
      ∑ j : Fin (spec (σ t)).numConstraints,
        let Lj := DampedFilter.period (spec (σ t)).numConstraints (sbCutoffAt (spec (σ t))) j
        let w : ℚ := ((fr (σ t)).getD j.val 0 : ℚ) / (Lj : ℚ)
        ((sbConstraintAff3 (spec (σ t)) (e0 (σ t)) (br (σ t)) (u (σ t)) j).map
          fun f => f.sqMat w (r t) (c t)).sum) := by
    refine hF'.hnumC.qsumFin hF'.hsnumC ?_
    intro K Z τ hτ j hj
    have hF'' := hF'.pull hτ
    have hL := ((P.const Z 8).nmul hF''.hnumC).nmul ((hF''.hsbCutoffAt hj).nadd (P.const Z 1))
    have hw := ((hfr.pull (hσ.trans hτ)).listGetD hj.finVal (P.const Z 0)).qnat.qdiv hL.qnat
    have haff := hF''.hsbConstraintAff3 (he0.pull (hσ.trans hτ)) (hbr.pull (hσ.trans hτ))
      (hu.pull (hσ.trans hτ)) hj
    exact P.list_qsum (haff.map fun {_ _ _} hυ _ _ hf =>
      P.aff3_sqMat_entry hf (hw.pull hυ) (hr.pull (hτ.trans hυ)) (hc.pull (hτ.trans hυ)))
  exact (hC_term.qadd hsum_term).congr fun _ => rfl

theorem ShortBoxFamilyP.hsbPhaseLin {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec)
    {e0 : I → ℕ} {br u fr : I → List ℕ}
    (he0 : P X e0) (hbr : P X br) (hu : P X u) (hfr : P X fr) :
    P X (fun i => sbPhaseLin (spec i) (e0 i) (br i) (u i) (fr i)) := by
  refine Program.fin_vec hF.htotalDim hF.hstotalDim ?_
  intro J Y σ hσ r hr
  have hF' := hF.pull hσ
  have hb_term : P Y (fun t => if hr' : (r t).val < (spec (σ t)).s + (spec (σ t)).m_x then
      (spec (σ t)).b_zx ⟨(r t).val, hr'⟩ else 0) := by
    refine P.dite (hr.finVal.nlt (hF'.hs.nadd hF'.hm)) ?_ (fun _ _ => P.const _ (0 : ℚ))
    intro K Z τ hτ hrlt
    exact Program.fin_entry (hF'.hb_zx.pull hτ) ((hr.pull hτ).finVal.finMk hrlt)
  have hsum_term : P Y (fun t =>
      ∑ j : Fin (spec (σ t)).numConstraints,
        let Lj := DampedFilter.period (spec (σ t)).numConstraints (sbCutoffAt (spec (σ t))) j
        let w : ℚ := ((fr (σ t)).getD j.val 0 : ℚ) / (Lj : ℚ)
        ((sbConstraintAff3 (spec (σ t)) (e0 (σ t)) (br (σ t)) (u (σ t)) j).map
          fun f => f.sqLin w (r t)).sum) := by
    refine hF'.hnumC.qsumFin hF'.hsnumC ?_
    intro K Z τ hτ j hj
    have hF'' := hF'.pull hτ
    have hL := ((P.const Z 8).nmul hF''.hnumC).nmul ((hF''.hsbCutoffAt hj).nadd (P.const Z 1))
    have hw := ((hfr.pull (hσ.trans hτ)).listGetD hj.finVal (P.const Z 0)).qnat.qdiv hL.qnat
    have haff := hF''.hsbConstraintAff3 (he0.pull (hσ.trans hτ)) (hbr.pull (hσ.trans hτ))
      (hu.pull (hσ.trans hτ)) hj
    exact P.list_qsum (haff.map fun {_ _ _} hυ _ _ hf =>
      P.aff3_sqLin_entry hf (hw.pull hυ) (hr.pull (hτ.trans hυ)))
  exact (hb_term.qadd hsum_term).congr fun _ => rfl

theorem ShortBoxFamilyP.hsbPhaseConst {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec)
    {e0 : I → ℕ} {br u fr : I → List ℕ}
    (he0 : P X e0) (hbr : P X br) (hu : P X u) (hfr : P X fr) :
    P X (fun i => sbPhaseConst (spec i) (e0 i) (br i) (u i) (fr i)) := by
  unfold sbPhaseConst
  refine hF.hc_zx.qadd (hF.hnumC.qsumFin hF.hsnumC ?_)
  intro J Y σ hσ j hj
  have hF' := hF.pull hσ
  have hL := ((P.const Y 8).nmul hF'.hnumC).nmul ((hF'.hsbCutoffAt hj).nadd (P.const Y 1))
  have hw := ((hfr.pull hσ).listGetD hj.finVal (P.const Y 0)).qnat.qdiv hL.qnat
  have haff := hF'.hsbConstraintAff3 (he0.pull hσ) (hbr.pull hσ) (hu.pull hσ) hj
  exact P.list_qsum (haff.map fun {_ _ _} hτ _ _ hf => P.aff3_sqConst hf (hw.pull hτ))

theorem P.sbSignZ {m_x ℓ e0 : I → ℕ} {br : I → List ℕ}
    (hm : P X m_x) (hsm : Small X m_x) (hℓ : P X ℓ) (hsℓ : Small X ℓ)
    (he0 : P X e0) (hbr : P X br) :
    P X (fun i => ShortBoxMath.sbSignZ (m_x i) (ℓ i) (e0 i) (br i)) := by
  unfold ShortBoxMath.sbSignZ ShortBoxMath.sbSignParity
  have h1 : P X (fun i => ((List.range (m_x i)).map fun q => ((e0 i) / 2 ^ q) % 2).sum) := by
    refine P.list_nsum ((hm.range hsm).map ?_)
    intro J Y σ hσ q hq_mem hq
    have hsq : Small Y (fun t => q t) :=
      (hsm.pull hσ).mono fun t => (List.mem_range.mp (hq_mem t)).le
    exact ((he0.pull hσ).ndiv ((P.const Y 2).npow hq hsq)).nmod (P.const Y 2)
  have h2 : P X (fun i => ((List.range (ℓ i * m_x i)).map fun idx =>
      if (br i).getD idx 0 = 2 then 1 else 0).sum) := by
    refine P.list_nsum (((hℓ.nmul hm).range (hsℓ.mul hsm)).map ?_)
    intro J Y σ hσ _ _ hidx
    exact (((hbr.pull hσ).listGetD hidx (P.const Y 0)).eq (P.const Y 2)).ite
      (P.const Y 1) (P.const Y 0)
  exact (((h1.nadd h2).nmod (P.const X 2)).eq (P.const X 0)).ite (P.const X (1 : ℤ)) (P.const X (-1 : ℤ))

/-- **Main Leaf `BinaryPT.P` Theorem:** `sbEvalLeaf` is in `BinaryPT.P` for any valid
ShortBox family and valid frequency digits! -/
theorem P.sbEvalLeaf {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec)
    {e0 : I → ℕ} {br u fr : I → List ℕ}
    (he0 : P X e0) (hbr : P X br) (hu : P X u) (hfr : P X fr)
    (hfr_lt : ∀ i, ∀ j : Fin (spec i).numConstraints,
      (fr i).getD j.val 0 < DampedFilter.period (spec i).numConstraints (sbCutoffAt (spec i)) j) :
    P X (fun i => sbEvalLeaf (spec i) (e0 i) (br i) (u i) (fr i)) := by
  unfold Sqrt12.ShortBoxPT.sbEvalLeaf
  have ⟨hwB_P, hwB_S⟩ := hF.hsbWeightBits
  obtain ⟨_, _, _, _, _, _, hPf_P, hPf_S, hlp_P, hlp_S, hqa_P, hqa_S, hap_P, hap_S⟩ := hF.hsbBudgets
  obtain ⟨mMax, hsmMax, hm_le⟩ := hF.hsbCutoffMax
  have hcHat := P.approxProdCoeff hPf_P hPf_S hF.hsbPeriodsList hF.hsbCutoffsList
    hF.hsbWeightTables hfr hwB_P hwB_S hqa_P hqa_S hlp_P hlp_S hsmMax hm_le
    (fun i k => by
      have hk : k.val < (spec i).numConstraints := by rw [← sbCutoffsList_length]; exact k.isLt
      rw [sbCutoffsList_getD (spec i) ⟨k.val, hk⟩, sbPeriodsList_getD (spec i) ⟨k.val, hk⟩]
      exact DampedFilter.m_lt_period (by unfold ShortBoxSpec.numConstraints; omega) _ _)
    (fun i k => by
      have hk : k.val < (spec i).numConstraints := by rw [← sbCutoffsList_length]; exact k.isLt
      rw [sbPeriodsList_getD (spec i) ⟨k.val, hk⟩]
      exact hfr_lt i ⟨k.val, hk⟩)
    (fun i k j _ => by
      have hk : k.val < (spec i).numConstraints := by rw [← sbCutoffsList_length]; exact k.isLt
      exact sbWeightTables_abs_le (spec i) ⟨k.val, hk⟩ j)
    (fun i => by rw [sbCutoffsList_length]; exact le_rfl)
  have hgHat := P.evalQuadGaussAffine hF.htotalDim hF.hs4
    (hF.hsbQuadMat hPf_P he0 hbr hu)
    (fun i => sbQuadMat_posDef (hF.valid i) (by unfold sbPf; omega) (e0 i) (br i) (u i))
    (hF.hsbQuadLin hPf_P he0 hbr hu)
    (hF.hsbQuadConst hPf_P he0 hbr hu)
    (hF.hsbPhaseMat he0 hbr hu hfr)
    (hF.hsbPhaseLin he0 hbr hu hfr)
    (hF.hsbPhaseConst he0 hbr hu hfr)
    hlp_P hlp_S
  have hsgn := (P.sbSignZ hF.hm hF.hsm hF.hdepth hF.hsdepth he0 hbr).qint
  exact P_dyadicRoundPair (P_cScale hsgn (P_cMul hcHat hgHat)) hap_P hap_S

/-- `sbCursorInit` is in `BinaryPT.P`. -/
theorem P.sbCursorInit {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec) :
    P X (fun i => sbCursorInit (spec i)) := by
  unfold Sqrt12.ShortBoxPT.sbCursorInit odometerZero
  have hrep : ∀ {n : I → ℕ} (hn : P X n) (hsn : Small X n),
      P X (fun i => List.replicate (n i) (0 : ℕ)) := fun hn hsn =>
    (hn.ofFn (f := fun _ _ => (0 : ℕ)) hsn (fun {_ _ _} _ _ _ => P.const _ 0)).congr fun i => by
      simp [List.ofFn_const]
  exact P.mkShortBoxCursor (P.const X 0)
    (hrep (hF.hdepth.nmul hF.hm) (hF.hsdepth.mul hF.hsm))
    (hrep hF.hm hF.hsm)
    (hrep hF.hsbPeriodsList.length hF.hsbPeriodsList.length_small)
    (P.const X cZero)

/-- **Main Step `BinaryPT.P` Theorem:** `sbCursorStep` is in `BinaryPT.P`! -/
theorem P.sbCursorStep {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec)
    {cur : I → ShortBoxCursor} (hcur : P X cur)
    (hbr_len : ∀ i, (cur i).branchDigits.length = (spec i).depth * (spec i).m_x)
    (hfr_len : ∀ i, (cur i).freqDigits.length = (spec i).numConstraints)
    (hfr_lt : ∀ i, ∀ j : Fin (spec i).numConstraints,
      (cur i).freqDigits.getD j.val 0 <
        DampedFilter.period (spec i).numConstraints (sbCutoffAt (spec i)) j) :
    P X (fun i => sbCursorStep (spec i) (cur i)) := by
  unfold Sqrt12.ShortBoxPT.sbCursorStep odometerZero
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hap_P, hap_S⟩ := hF.hsbBudgets
  have he0 := P.sbc_e0Mask hcur
  have hbr := P.sbc_branchDigits hcur
  have hu := P.sbc_termVec hcur
  have hfr := P.sbc_freqDigits hcur
  have hacc := P.sbc_acc hcur
  have hleaf := P.sbEvalLeaf hF he0 hbr hu hfr hfr_lt
  have hacc' := P_dyadicRoundPair (P_cAdd hacc hleaf) hap_P hap_S
  have hrep : ∀ {n : I → ℕ} (hn : P X n) (hsn : Small X n) (v : ℕ),
      P X (fun i => List.replicate (n i) v) := fun hn hsn v =>
    (hn.ofFn (f := fun _ _ => v) hsn (fun {_ _ _} _ _ _ => P.const _ v)).congr fun i => by
      simp [List.ofFn_const]
  have hnextF := P.odometerNext hF.hsbPeriodsList hfr fun i => by rw [sbPeriodsList_length]; exact hfr_len i
  have hfreq0 := hrep hF.hsbPeriodsList.length hF.hsbPeriodsList.length_small 0
  have hD := hF.hm.nmul ((hF.hfinalW.nmul hF.hfinalW).congr fun _ => (sq _).symm)
  have hnextU := ShortBoxMath.P.termVecNext hF.hm hF.hsm hD hu
  have hu0 := hrep hF.hm hF.hsm 0
  have hradBr := hrep (hF.hdepth.nmul hF.hm) (hF.hsdepth.mul hF.hsm) 3
  have hnextBr := P.odometerNext hradBr hbr fun i => by rw [List.length_replicate]; exact hbr_len i
  have hbr0 := hrep (hF.hdepth.nmul hF.hm) (hF.hsdepth.mul hF.hsm) 0
  have hpow2 : P X (fun i => 2 ^ (spec i).m_x) := (P.const X 2).npow hF.hm hF.hsm
  have hc1 := (P.const X true).pair (P.mkShortBoxCursor he0 hbr hu hnextF.snd hacc')
  have hc2 := (P.const X true).pair (P.mkShortBoxCursor he0 hbr hnextU.snd hfreq0 hacc')
  have hc3 := (P.const X true).pair (P.mkShortBoxCursor he0 hnextBr.snd hu0 hfreq0 hacc')
  have hc4 := (P.const X true).pair (P.mkShortBoxCursor he0.succ hbr0 hu0 hfreq0 hacc')
  have hc5 := (P.const X false).pair (P.mkShortBoxCursor (P.const X 0) hbr0 hu0 hfreq0 hacc')
  exact (hnextF.fst.bite hc1
    (hnextU.fst.bite hc2
      (hnextBr.fst.bite hc3
        ((he0.succ.nlt hpow2).ite hc4 hc5)))).congr fun _ => rfl

/-- `sbCursorResult` is in `BinaryPT.P`! -/
theorem P.sbCursorResult {spec : I → ShortBoxSpec} (hF : ShortBoxFamilyP X spec)
    {cur : I → ShortBoxCursor} (hcur : P X cur) :
    P X (fun i => sbCursorResult (spec i) (cur i)) := by
  unfold Sqrt12.ShortBoxPT.sbCursorResult
  have hden : P X (fun i => sbDenProd (spec i)) := by
    unfold sbDenProd
    have hlist : P X (fun i => (spec i).shellTables.map Prod.fst) :=
      hF.hshellTables.map (f := fun _ p => p.1) fun {_ _ _} _ _ _ hp => hp.fst
    have hprod_eq : ∀ l : List ℕ, l.prod = l.foldl (· * ·) 1 := fun l => by
      suffices ∀ a, l.foldl (· * ·) a = a * l.prod by simpa using (this 1).symm
      induction l with
      | nil => intro a; simp
      | cons x xs ih => intro a; simp [ih, mul_assoc]
    refine (hlist.foldl_of_step (P.const X 1)
      (fun {_ _ _} _ _ _ _ hacc hx => hacc.nmul hx) ?_).congr fun i => (hprod_eq _).symm
    obtain ⟨kw, hkw⟩ := hlist.width
    obtain ⟨kl, hkl⟩ := hlist.length_small
    refine ⟨kw + kl + 3, fun i j _ => ?_⟩
    have hbd : ∀ ls : List ℕ, (∀ a ∈ ls, a < 2 ^ (encode ( (spec i).shellTables.map Prod.fst )).width) →
        ls.foldl (· * ·) 1 ≤ (2 ^ (encode ((spec i).shellTables.map Prod.fst)).width) ^ ls.length := by
      intro ls hall
      rw [← hprod_eq]
      induction ls with
      | nil => simp
      | cons x xs ih =>
        simp only [List.prod_cons, List.length_cons, pow_succ']
        exact Nat.mul_le_mul (hall x List.mem_cons_self).le
          (ih fun y hy => hall y (List.mem_cons_of_mem _ hy))
    have hmem_lt : ∀ a ∈ List.take j ((spec i).shellTables.map Prod.fst),
        a < 2 ^ (encode ((spec i).shellTables.map Prod.fst)).width := fun a ha => by
      have hmem := List.mem_of_mem_take ha
      have hw : (encode a).width ≤ (encode ((spec i).shellTables.map Prod.fst)).width := by
        have : ∀ ls : List ℕ, a ∈ ls → (encode a).width ≤ (encode ls).width := by
          intro ls; induction ls with
          | nil => intro h; cases h
          | cons x xs ih =>
            intro h; rcases List.mem_cons.mp h with rfl | ht
            · change (encode a).width ≤ (encode a).width + (encode xs).width + 1; omega
            · have := ih ht; change _ ≤ (encode x).width + (encode xs).width + 1; omega
        exact this _ hmem
      rw [width_encode_nat] at hw
      exact (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have htake_len : (List.take j ((spec i).shellTables.map Prod.fst)).length ≤
        ((spec i).shellTables.map Prod.fst).length := by simp
    have hprod_le : (List.take j ((spec i).shellTables.map Prod.fst)).foldl (· * ·) 1 ≤
        2 ^ ((encode ((spec i).shellTables.map Prod.fst)).width *
          ((spec i).shellTables.map Prod.fst).length) := by
      refine (hbd _ hmem_lt).trans ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ htake_len)
    have hsz : ((List.take j ((spec i).shellTables.map Prod.fst)).foldl (· * ·) 1).size ≤
        (encode ((spec i).shellTables.map Prod.fst)).width * ((spec i).shellTables.map Prod.fst).length + 1 := by
      apply Nat.size_le.mpr
      exact hprod_le.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [width_encode_nat]
    have hwi := hkw i
    have hli := hkl i
    have hpow1 : 1 ≤ ((X i).width + 2) ^ kw := Nat.one_le_pow _ _ (by omega)
    have hpow2 : 1 ≤ ((X i).width + 2) ^ kl := Nat.one_le_pow _ _ (by omega)
    have hpow3 : 8 ≤ ((X i).width + 2) ^ 3 :=
      (show 8 = 2 ^ 3 by norm_num).le.trans (Nat.pow_le_pow_left (by omega) 3)
    have hmul : (encode ((spec i).shellTables.map Prod.fst)).width *
        ((spec i).shellTables.map Prod.fst).length ≤
        ((X i).width + 2) ^ kw * ((X i).width + 2) ^ kl := Nat.mul_le_mul hwi hli
    have hge1 : 1 ≤ ((X i).width + 2) ^ kw * ((X i).width + 2) ^ kl := Nat.mul_pos hpow1 hpow2
    calc ((List.take j ((spec i).shellTables.map Prod.fst)).foldl (· * ·) 1).size + 1
        ≤ 3 * (((X i).width + 2) ^ kw * ((X i).width + 2) ^ kl) := by omega
      _ ≤ ((X i).width + 2) ^ 3 * (((X i).width + 2) ^ kw * ((X i).width + 2) ^ kl) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = ((X i).width + 2) ^ (kw + kl + 3) := by rw [pow_add, pow_add]; ring
  exact P_dyadicRoundPair (P_cDivReal (P.sbc_acc hcur) hden.qnat)
    (hF.hM_sb.nadd (P.const X 3)) (hF.hsM_sb.add (Small.const X 3))

end ShortBoxBinaryPT


end Sqrt12.ShortBoxPT
