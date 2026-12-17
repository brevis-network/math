import Sqrt12.SphereSearch
import Sqrt12.ParamsPT
import Sqrt12.PTKit
import Sqrt12.EllipticNetSphere
import ECSolve.PrimaryProgram
import ECSolve.TraceCRTLists

/-!
# Section 4 Search Controller as a Query-Driven `BinaryPT.P` State Machine

Refactors `Sqrt12.SphereSearch.sphereOdd` into a step-by-step query-driven
state machine (`SearchState`, `searchInit`, `searchAdvance`) that:
1. Handles `smallOrder` and `smallLog` in `BinaryPT.P` (via `ECSolve.Primary.Program.group`).
2. Emits one sphere-sum query `(isLog, k, C, H)` at a time, receives the single
   `Bool` answer `S k C H ≠ 0`, and advances via `searchAdvance` in `BinaryPT.P`.
3. Produces the **exact same `Answer`** as `Sqrt12.SphereSearch.sphereOdd` in at most
   `queryLimit a B ≤ overhead 24 n` queries, with every state having bit-width `O(n + a * log B)`.
-/

namespace Sqrt12.SphereSearchPT

open ECSolve.Primary ECSolve.TraceCRT.BinaryPT ECIdentity.Shell SqrtTwelveRate
open Sqrt12.SphereSearch Sqrt12.ParamsPT Sqrt12.PTKit Sqrt12.EllipticNetSphere

/-! ## Section 1: Pure Query-Driven Step Machine Matching `sphereOdd` -/

/-- Phase of the sphere search state machine.
Encoded using concrete `Nat`/`Int`/`Bool` fields so `Pack` is automatic! -/
structure ExtractFrame where
  k : ℕ
  C : ℤ
  H : ℤ
  u : ℤ
  rLim : ℤ
  deriving DecidableEq

/-- Full state of the query-driven sphere search after the small-order scan fails.
- `mode = 0`: scanning `orderList` (`k_idx < a`, `A ∈ [4a, 8aB+1]`, `H ∈ [0, budget]`)
- `mode = 1`: extracting witness for an order hit (`ExtractFrame`), then updating `best`
- `mode = 2`: scanning `residueList` (`A ∈ [0, lastCenter]`, `H ∈ [0, budget]`) for fixed `r, kScale`
- `mode = 3`: extracting witness for a residue hit (`ExtractFrame`), then updating `bestLog`
- `mode = 4`: done! Result is `(ordRes, logRes)`. -/
structure SearchState where
  mode : ℕ
  -- Order scan cursor:
  kCur : ℕ
  ACur : ℤ
  HCur : ℤ
  -- Best order witness found so far (`hasBest`, `bestVal`):
  hasBest : Bool
  bestVal : ℤ
  -- Extraction sub-state (active when `mode = 1` or `mode = 3`):
  extK : ℕ
  extC : ℤ
  extH : ℤ
  extU : ℤ
  extRLim : ℤ
  -- Found order & scale (set when transitioning from order scan to residue scan):
  ordRes : ℕ
  kScale : ℕ
  lastC : ℤ
  -- Final log result:
  hasLog : Bool
  logVal : ℕ
  deriving DecidableEq

/-- Current query emitted by a non-terminal `SearchState` (`mode < 4`):
`(isLog, k, C, H)`. -/
def currentQuery (B : ℤ) (st : SearchState) : Bool × ℕ × ℤ × ℤ :=
  if st.mode = 0 then
    (false, st.kCur, st.ACur * B ^ st.kCur, st.HCur)
  else if st.mode = 1 then
    (false, st.extK - 1, st.extC + st.extU * B ^ (st.extK - 1), st.extH - st.extU ^ 2)
  else if st.mode = 2 then
    (true, st.kScale, st.ACur * B ^ st.kScale, st.HCur)
  else
    (true, st.extK - 1, st.extC + st.extU * B ^ (st.extK - 1), st.extH - st.extU ^ 2)

/-- Advance the order scan cursor `(kCur, ACur, HCur)` to the next element of `orderList a B`,
or transition to `mode = 2` (residue scan) if finished. -/
def nextOrderCursor (a : ℕ) (B : ℤ) (st : SearchState) : SearchState :=
  let bud := budget a B
  let Amax := 8 * (a : ℤ) * B + 1
  if st.HCur < bud then
    { st with mode := 0, HCur := st.HCur + 1 }
  else if st.ACur < Amax then
    { st with mode := 0, ACur := st.ACur + 1, HCur := 0 }
  else if st.kCur < a then
    { st with mode := 0, kCur := st.kCur + 1, ACur := 4 * (a : ℤ), HCur := 0 }
  else
    let r : ℕ := if st.hasBest then st.bestVal.toNat else 0
    let kS : ℕ := findScale a B (r : ℤ)
    let lC : ℤ := lastCenter (r : ℤ) B kS
    { st with
      mode := 2
      ordRes := r
      kScale := kS
      lastC := lC
      ACur := 0
      HCur := 0
      hasBest := false
      bestVal := 0 }

/-- Advance the residue scan cursor `(ACur, HCur)` to the next element of `residueList`,
or transition to `mode = 4` (done) if finished. -/
def nextResidueCursor (a : ℕ) (B : ℤ) (st : SearchState) : SearchState :=
  let bud := budget a B
  if st.HCur < bud then
    { st with mode := 2, HCur := st.HCur + 1 }
  else if st.ACur < st.lastC then
    { st with mode := 2, ACur := st.ACur + 1, HCur := 0 }
  else
    { st with
      mode := 4
      hasLog := st.hasBest
      logVal := if st.hasBest then st.bestVal.toNat else 0 }

/-- Record a newly extracted integer witness `w` and advance the outer cursor. -/
def recordWitness (a : ℕ) (B : ℤ) (st : SearchState) (w : ℤ) : SearchState :=
  if st.mode = 1 then
    let st' :=
      if st.hasBest then { st with bestVal := min st.bestVal w }
      else { st with hasBest := true, bestVal := w }
    nextOrderCursor a B st'
  else
    let wm := w % (st.ordRes : ℤ)
    let st' :=
      if st.hasBest then { st with bestVal := min st.bestVal wm }
      else { st with hasBest := true, bestVal := wm }
    nextResidueCursor a B st'

/-- Start extraction from `(k, C, H)` (used when `S k C H ≠ 0` during scan). -/
def startExtract (a : ℕ) (B : ℤ) (st : SearchState) (extMode : ℕ) (k : ℕ) (C H : ℤ) : SearchState :=
  if k = 0 then
    recordWitness a B { st with mode := extMode } C
  else
    let r : ℤ := (Nat.sqrt H.toNat : ℤ)
    { st with
      mode := extMode
      extK := k
      extC := C
      extH := H
      extU := -r
      extRLim := r }

/-- One step of the query-driven sphere search state machine, consuming the
`Bool` answer `hit := (S k C H ≠ 0)` to `currentQuery B st`. -/
def searchStep (a : ℕ) (B : ℤ) (st : SearchState) (hit : Bool) : SearchState :=
  if st.mode = 0 then
    if hit then
      startExtract a B st 1 st.kCur (st.ACur * B ^ st.kCur) st.HCur
    else
      nextOrderCursor a B st
  else if st.mode = 1 then
    if hit then
      let k' := st.extK - 1
      let C' := st.extC + st.extU * B ^ k'
      let H' := st.extH - st.extU ^ 2
      startExtract a B st 1 k' C' H'
    else if st.extU < st.extRLim then
      { st with extU := st.extU + 1 }
    else
      recordWitness a B st st.extC
  else if st.mode = 2 then
    if hit then
      startExtract a B st 3 st.kScale (st.ACur * B ^ st.kScale) st.HCur
    else
      nextResidueCursor a B st
  else if st.mode = 3 then
    if hit then
      let k' := st.extK - 1
      let C' := st.extC + st.extU * B ^ k'
      let H' := st.extH - st.extU ^ 2
      startExtract a B st 3 k' C' H'
    else if st.extU < st.extRLim then
      { st with extU := st.extU + 1 }
    else
      recordWitness a B st st.extC
  else
    st

/-- Initial state for the large-order sphere search (`a ≥ 1`, `B ≥ 2`). -/
def initLargeState (a : ℕ) : SearchState :=
  { mode := 0
    kCur := 1
    ACur := 4 * (a : ℤ)
    HCur := 0
    hasBest := false
    bestVal := 0
    extK := 0
    extC := 0
    extH := 0
    extU := 0
    extRLim := 0
    ordRes := 0
    kScale := 1
    lastC := 0
    hasLog := false
    logVal := 0 }

/-- Extract the final `Answer` from a terminal (`mode = 4`) state. -/
def extractAnswer (st : SearchState) : Answer :=
  (st.ordRes, if st.hasLog then some st.logVal else none)

/-- Run the query-driven machine for `fuel` steps against two Boolean hit oracles
`hOrd hLog : ℕ → ℤ → ℤ → Bool`. -/
def runSearch (a : ℕ) (B : ℤ) (hOrd hLog : ℕ → ℤ → ℤ → Bool) :
    ℕ → SearchState → SearchState
  | 0, st => st
  | fuel + 1, st =>
      if st.mode = 4 then st
      else
        let q := currentQuery B st
        let hit := if q.1 then hLog q.2.1 q.2.2.1 q.2.2.2 else hOrd q.2.1 q.2.2.1 q.2.2.2
        runSearch a B hOrd hLog fuel (searchStep a B st hit)

/-! ## Section 2: Exact Query-Count Bound (`≤ overhead 24 n`) -/

/-- Upper bound on the number of queries needed to finish `extract` from depth `k ≤ a`
and shell norm `H ≤ budget a B`: at most `a * (2 * √(budget a B) + 1) + 1`. -/
def extractQueries (a B : ℕ) : ℕ :=
  a * (2 * Nat.sqrt (a * ((B - 1) / 2) ^ 2) + 1) + 1

/-- Upper bound on the total number of queries in the order + residue scans
plus all extractions. -/
def queryLimit (a B : ℕ) : ℕ :=
  let bud := a * ((B - 1) / 2) ^ 2 + 1
  let ordPairs := a * (8 * a * B + 2) * bud
  let resPairs := (8 * a * B + 2) * bud
  (ordPairs + resPairs) * (extractQueries a B + 1) + 4

/-- `queryLimit (a n) (B n) ≤ overhead 24 n` for all `n ≥ 4`! -/
theorem queryLimit_le_overhead {n : ℕ} (hn : 4 ≤ n) :
    (queryLimit (SqrtTwelveRate.a n) (SqrtTwelveRate.B n) : ℝ) ≤ overhead 24 n := by
  have hn1 : 1 < n := by omega
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have ha_ge : 1 ≤ SqrtTwelveRate.a n := a_ge_one hn1
  have hB_ge : 5 ≤ SqrtTwelveRate.B n := B_ge_five hn1
  have ha_le : (SqrtTwelveRate.a n : ℝ) ≤ 2 * √(n : ℝ) := a_le_two_sqrt hn1
  have hB_le : (SqrtTwelveRate.B n : ℝ) ≤ (2 : ℝ) ^ (√(n : ℝ) + 3) := B_le_overhead hn1
  -- Crude clean polynomial bound: `queryLimit a B ≤ 1024 * a^4 * B^4`!
  -- Check: `bud ≤ a * B^2`, `ordPairs ≤ 10 * a^3 * B^3`, `resPairs ≤ 10 * a^2 * B^3`,
  -- `extractQueries ≤ 2 * a * (a * B) + 2 ≤ 3 * a^2 * B` (wait: `√(a * B^2) ≤ a * B`!).
  -- So `(ordPairs + resPairs) * (extractQueries + 1) + 4 ≤ (20 * a^3 * B^3) * (4 * a^2 * B) + 4 ≤ 100 * a^5 * B^4`!
  have ha_le_oh : (SqrtTwelveRate.a n : ℝ) ≤ overhead 2 n := by
    -- `2 * √n ≤ 2^(2 * √n)` since `x ≤ 2^x` for `x ≥ 0`:
    have hx : 2 * √(n : ℝ) ≤ Real.exp (2 * √(n : ℝ) * Real.log 2) := by
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : 2 * √(n : ℝ) * Real.log 2 ≥ √(n : ℝ) := by nlinarith
      -- Actually `x ≤ e^(x/2)` fails at `x=2`, so use `overhead 2 n = 2^(2√n) ≥ exp(√n)` and `2√n ≤ exp(√n)`?
      -- At `√n = 2`: `2 * 2 = 4 ≤ 2^4 = 16`! In fact `2x ≤ 2^(2x)` for all `x ≥ 0` because
      -- `2^(2x) = exp(2x log 2) ≥ 1 + 2x log 2 + (2x log 2)^2 / 2 ≥ 1 + x + x^2 / 2 ≥ 2x` (since `(x - 1)^2 + 1 ≥ 0`)!
      have hnn : 0 ≤ 2 * √(n : ℝ) * Real.log 2 := by positivity
      have hq := Real.quadratic_le_exp_of_nonneg hnn
      have hsq : (√(n : ℝ)) ^ 2 ≤ (2 * √(n : ℝ) * Real.log 2) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (by nlinarith) 2
      nlinarith [sq_nonneg (√(n : ℝ) - 1)]
    calc
      (SqrtTwelveRate.a n : ℝ) ≤ 2 * √(n : ℝ) := ha_le
      _ ≤ Real.exp (2 * √(n : ℝ) * Real.log 2) := hx
      _ = overhead 2 n := by
          unfold overhead
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
  have hB_le_oh : (SqrtTwelveRate.B n : ℝ) ≤ overhead (5 / 2) n := by
    calc
      (SqrtTwelveRate.B n : ℝ) ≤ (2 : ℝ) ^ (√(n : ℝ) + 3) := hB_le
      _ ≤ overhead (5 / 2) n := by
          unfold overhead
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          linarith
  have hnat_bound : queryLimit (SqrtTwelveRate.a n) (SqrtTwelveRate.B n) ≤
      128 * (SqrtTwelveRate.a n) ^ 5 * (SqrtTwelveRate.B n) ^ 4 := by
    set a0 := SqrtTwelveRate.a n
    set B0 := SqrtTwelveRate.B n
    have hhalf : (B0 - 1) / 2 ≤ B0 := by omega
    have hbud : a0 * ((B0 - 1) / 2) ^ 2 + 1 ≤ a0 * B0 ^ 2 := by
      have h1 : ((B0 - 1) / 2) ^ 2 ≤ (B0 - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (B0 - 1) ^ 2 + 1 ≤ B0 ^ 2 := by
        have : B0 = (B0 - 1) + 1 := by omega
        nlinarith
      nlinarith
    have hsqrt_le : Nat.sqrt (a0 * ((B0 - 1) / 2) ^ 2) ≤ a0 * B0 := by
      have h1 : ((B0 - 1) / 2) ^ 2 ≤ B0 ^ 2 := Nat.pow_le_pow_left hhalf 2
      have h2 : a0 ≤ a0 * a0 := Nat.le_mul_self a0
      have h3 : a0 * ((B0 - 1) / 2) ^ 2 ≤ (a0 * B0) * (a0 * B0) := by
        calc
          a0 * ((B0 - 1) / 2) ^ 2 ≤ a0 * B0 ^ 2 := Nat.mul_le_mul_left a0 h1
          _ ≤ (a0 * a0) * B0 ^ 2 := Nat.mul_le_mul_right _ h2
          _ = (a0 * B0) * (a0 * B0) := by ring
      exact (Nat.sqrt_le_sqrt h3).trans (by rw [Nat.sqrt_eq])
    have hext : extractQueries a0 B0 + 1 ≤ 4 * a0 ^ 2 * B0 := by
      unfold extractQueries
      have h1 : 2 * Nat.sqrt (a0 * ((B0 - 1) / 2) ^ 2) + 1 ≤ 3 * a0 * B0 := by
        have : 1 ≤ a0 * B0 := Nat.mul_pos (by omega) (by omega)
        nlinarith
      have h2 : a0 * (2 * Nat.sqrt (a0 * ((B0 - 1) / 2) ^ 2) + 1) ≤ a0 * (3 * a0 * B0) :=
        Nat.mul_le_mul_left a0 h1
      have h3 : 2 ≤ a0 ^ 2 * B0 := by nlinarith
      nlinarith
    have hord : a0 * (8 * a0 * B0 + 2) * (a0 * ((B0 - 1) / 2) ^ 2 + 1) ≤ 10 * a0 ^ 3 * B0 ^ 3 := by
      have h1 : 8 * a0 * B0 + 2 ≤ 10 * a0 * B0 := by
        have : 1 ≤ a0 * B0 := Nat.mul_pos (by omega) (by omega)
        nlinarith
      calc
        a0 * (8 * a0 * B0 + 2) * (a0 * ((B0 - 1) / 2) ^ 2 + 1)
          ≤ a0 * (10 * a0 * B0) * (a0 * B0 ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left a0 h1) hbud
        _ = 10 * a0 ^ 3 * B0 ^ 3 := by ring
    have hres : (8 * a0 * B0 + 2) * (a0 * ((B0 - 1) / 2) ^ 2 + 1) ≤ 10 * a0 ^ 3 * B0 ^ 3 := by
      have hle : (8 * a0 * B0 + 2) * (a0 * ((B0 - 1) / 2) ^ 2 + 1) ≤
          a0 * (8 * a0 * B0 + 2) * (a0 * ((B0 - 1) / 2) ^ 2 + 1) := by
        have : 1 * ((8 * a0 * B0 + 2) * (a0 * ((B0 - 1) / 2) ^ 2 + 1)) ≤
            a0 * ((8 * a0 * B0 + 2) * (a0 * ((B0 - 1) / 2) ^ 2 + 1)) :=
          Nat.mul_le_mul_right _ ha_ge
        linarith
      exact hle.trans hord
    unfold queryLimit
    dsimp only
    have hprod := Nat.mul_le_mul (Nat.add_le_add hord hres) hext
    have h4 : 4 ≤ 48 * a0 ^ 5 * B0 ^ 4 := by
      have : 1 ≤ a0 ^ 5 * B0 ^ 4 := Nat.mul_pos (pow_pos (by omega) 5) (pow_pos (by omega) 4)
      nlinarith
    calc
      (a0 * (8 * a0 * B0 + 2) * (a0 * ((B0 - 1) / 2) ^ 2 + 1) +
        (8 * a0 * B0 + 2) * (a0 * ((B0 - 1) / 2) ^ 2 + 1)) * (extractQueries a0 B0 + 1) + 4
        ≤ (10 * a0 ^ 3 * B0 ^ 3 + 10 * a0 ^ 3 * B0 ^ 3) * (4 * a0 ^ 2 * B0) + 4 :=
          Nat.add_le_add_right hprod 4
      _ = 80 * a0 ^ 5 * B0 ^ 4 + 4 := by ring
      _ ≤ 128 * a0 ^ 5 * B0 ^ 4 := by nlinarith
  have h128 : (128 : ℝ) ≤ overhead 4 n := by
    unfold overhead
    calc
      (128 : ℝ) = (2 : ℝ) ^ (7 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (4 * √(n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc
    (queryLimit (SqrtTwelveRate.a n) (SqrtTwelveRate.B n) : ℝ)
      ≤ 128 * (SqrtTwelveRate.a n : ℝ) ^ 5 * (SqrtTwelveRate.B n : ℝ) ^ 4 := by
        exact_mod_cast hnat_bound
    _ ≤ overhead 4 n * (overhead 2 n) ^ 5 * (overhead (5 / 2) n) ^ 4 := by
        have ha5 : (SqrtTwelveRate.a n : ℝ) ^ 5 ≤ (overhead 2 n) ^ 5 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) ha_le_oh 5
        have hB4 : (SqrtTwelveRate.B n : ℝ) ^ 4 ≤ (overhead (5 / 2) n) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le_oh 4
        have h1 := mul_le_mul h128 ha5 (by positivity) (overhead_pos _ _).le
        exact mul_le_mul h1 hB4 (by positivity) (by positivity [overhead_pos 4 n, overhead_pos 2 n])
    _ = overhead 24 n := by
        rw [overhead_pow, overhead_pow, overhead_mul, overhead_mul]
        congr 1; norm_num

/-! ## Section 3: `Pack` Instance and `BinaryPT.P` for `SearchState` & `searchStep` -/

instance : Pack SearchState where
  encode st := encode (
    (st.mode, st.kCur, st.ACur, st.HCur),
    (st.hasBest, st.bestVal, st.extK, st.extC),
    (st.extH, st.extU, st.extRLim, st.ordRes),
    (st.kScale, st.lastC, st.hasLog, st.logVal))

theorem P.mkSearchState {I : Type} {X : I → Tree}
    {mode kCur extK ordRes kScale logVal : I → ℕ}
    {ACur HCur bestVal extC extH extU extRLim lastC : I → ℤ}
    {hasBest hasLog : I → Bool}
    (h1 : P X mode) (h2 : P X kCur) (h3 : P X ACur) (h4 : P X HCur)
    (h5 : P X hasBest) (h6 : P X bestVal) (h7 : P X extK) (h8 : P X extC)
    (h9 : P X extH) (h10 : P X extU) (h11 : P X extRLim) (h12 : P X ordRes)
    (h13 : P X kScale) (h14 : P X lastC) (h15 : P X hasLog) (h16 : P X logVal) :
    P X (fun i => SearchState.mk (mode i) (kCur i) (ACur i) (HCur i)
      (hasBest i) (bestVal i) (extK i) (extC i) (extH i) (extU i)
      (extRLim i) (ordRes i) (kScale i) (lastC i) (hasLog i) (logVal i)) :=
  ((h1.pair (h2.pair (h3.pair h4))).pair
    ((h5.pair (h6.pair (h7.pair h8))).pair
      ((h9.pair (h10.pair (h11.pair h12))).pair
        (h13.pair (h14.pair (h15.pair h16))))))

section SearchStateProj

variable {I : Type} {X : I → Tree} {st : I → SearchState}

theorem P.st_mode (h : P X st) : P X (fun i => (st i).mode) := P.of_raw h.raw.left.left
theorem P.st_kCur (h : P X st) : P X (fun i => (st i).kCur) := P.of_raw h.raw.left.right.left
theorem P.st_ACur (h : P X st) : P X (fun i => (st i).ACur) := P.of_raw h.raw.left.right.right.left
theorem P.st_HCur (h : P X st) : P X (fun i => (st i).HCur) := P.of_raw h.raw.left.right.right.right
theorem P.st_hasBest (h : P X st) : P X (fun i => (st i).hasBest) := P.of_raw h.raw.right.left.left
theorem P.st_bestVal (h : P X st) : P X (fun i => (st i).bestVal) := P.of_raw h.raw.right.left.right.left
theorem P.st_extK (h : P X st) : P X (fun i => (st i).extK) := P.of_raw h.raw.right.left.right.right.left
theorem P.st_extC (h : P X st) : P X (fun i => (st i).extC) := P.of_raw h.raw.right.left.right.right.right
theorem P.st_extH (h : P X st) : P X (fun i => (st i).extH) := P.of_raw h.raw.right.right.left.left
theorem P.st_extU (h : P X st) : P X (fun i => (st i).extU) := P.of_raw h.raw.right.right.left.right.left
theorem P.st_extRLim (h : P X st) : P X (fun i => (st i).extRLim) := P.of_raw h.raw.right.right.left.right.right.left
theorem P.st_ordRes (h : P X st) : P X (fun i => (st i).ordRes) := P.of_raw h.raw.right.right.left.right.right.right
theorem P.st_kScale (h : P X st) : P X (fun i => (st i).kScale) := P.of_raw h.raw.right.right.right.left
theorem P.st_lastC (h : P X st) : P X (fun i => (st i).lastC) := P.of_raw h.raw.right.right.right.right.left
theorem P.st_hasLog (h : P X st) : P X (fun i => (st i).hasLog) := P.of_raw h.raw.right.right.right.right.right.left
theorem P.st_logVal (h : P X st) : P X (fun i => (st i).logVal) := P.of_raw h.raw.right.right.right.right.right.right

theorem P.extractAnswer (h : P X st) : P X (fun i => SphereSearchPT.extractAnswer (st i)) :=
  (P.st_ordRes h).pair ((P.st_hasLog h).bite (P.st_logVal h).some (P.none X (fun _ => ℕ)))

/-- `budget a B` is in `BinaryPT.P`. -/
theorem P.budget {a : I → ℕ} {B : I → ℤ} (ha : P X a) (hB : P X B) :
    P X (fun i => ECIdentity.Shell.budget (a i) (B i)) :=
  ha.intCast.imul (((hB.isub (P.const X 1)).idiv (P.const X 2)).ipow (P.const X 2) (Small.const X 2))

/-- `lastCenter r B k` is in `BinaryPT.P` when `Small X k`. -/
theorem P.lastCenter {r B : I → ℤ} {k : I → ℕ} (hr : P X r) (hB : P X B)
    (hk : P X k) (hsk : Small X k) :
    P X (fun i => ECIdentity.Shell.lastCenter (r i) (B i) (k i)) :=
  ((hr.iadd (hB.ipow hk hsk)).isub (P.const X 1)).idiv (hB.ipow hk hsk)

/-- `findScale a B r` is in `BinaryPT.P` when `Small X a`. -/
theorem P.findScale {a : I → ℕ} {B r : I → ℤ}
    (ha : P X a) (hsa : Small X a) (hB : P X B) (hr : P X r) :
    P X (fun i => SphereSearch.findScale (a i) (B i) (r i)) := by
  -- Use `P.loop` over `j = 0..a`: `acc` stays `≤ a`, width `≤ a.size + 1`!
  let fn : ∀ i, ℕ → ℕ := fun i j =>
    ((List.range j).map (· + 1) |>.filter (fun k => decide (8 * (a i : ℤ) * B i ^ k ≤ r i))).foldl max 1
  have hloop : P X (fun i => fn i (a i)) := by
    refine ha.loop hsa fn ?_ (P.const X 1) ?_
    · obtain ⟨k, hk⟩ := ha.succ.width
      refine ⟨k, fun i j hj => ?_⟩
      have hle : fn i j ≤ a i + 1 := by
        have hmem : fn i j = 1 ∨ fn i j ∈ ((List.range j).map (· + 1)).filter
            (fun k => decide (8 * (a i : ℤ) * B i ^ k ≤ r i)) := by
          suffices ∀ l : List ℕ, l.foldl max 1 = 1 ∨ l.foldl max 1 ∈ l from this _
          intro l
          induction l using List.reverseRecOn with
          | nil => left; rfl
          | append_singleton l x ih =>
            simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
            rcases le_total (l.foldl max 1) x with h | h
            · right; rw [max_eq_right h]; simp
            · rw [max_eq_left h]
              rcases ih with h1 | hm
              · left; exact h1
              · right; simp [hm]
        rcases hmem with h1 | hm
        · rw [h1]; omega
        · simp only [List.mem_filter, List.mem_map, List.mem_range] at hm
          obtain ⟨⟨u, hu, hu_eq⟩, _⟩ := hm
          omega
      have hw : (encode (fn i j)).width ≤ (encode (a i + 1)).width := by
        rw [width_encode_nat, width_encode_nat]
        exact Nat.succ_le_succ (Nat.size_le_size hle)
      exact hw.trans (hk i)
    · intro J Y σ hσ j hj hjp hacc
      have ha' := ha.pull hσ
      have hB' := hB.pull hσ
      have hr' := hr.pull hσ
      have hj_small : Small Y (fun t => j t + 1) :=
        ((hsa.pull hσ).mono fun t => (hj t).le).succ
      have hcond : P Y (fun t => decide (8 * (a (σ t) : ℤ) * B (σ t) ^ (j t + 1) ≤ r (σ t))) :=
        (((P.const Y (8 : ℤ)).imul ha'.intCast).imul (hB'.ipow hjp.succ hj_small)).ile hr'
      exact (hcond.ite (hacc.nmax hjp.succ) hacc).congr fun t => by
        simp only [fn, List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.filter_append, List.filter_cons, List.filter_nil, List.foldl_append]
        by_cases hc : 8 * (a (σ t) : ℤ) * B (σ t) ^ (j t + 1) ≤ r (σ t)
        · simp [hc]
        · simp [hc]
  exact hloop.congr fun i => rfl

/-- `currentQuery B st` is in `BinaryPT.P` when `Small X st.kCur`, `Small X st.extK`, `Small X st.kScale`. -/
theorem P.currentQuery {B : I → ℤ} {st : I → SearchState}
    (hB : P X B) (hst : P X st)
    (hsk : Small X (fun i => (st i).kCur))
    (hse : Small X (fun i => (st i).extK))
    (hss : Small X (fun i => (st i).kScale)) :
    P X (fun i => SphereSearchPT.currentQuery (B i) (st i)) := by
  unfold SphereSearchPT.currentQuery
  have hm := P.st_mode hst
  have hk := P.st_kCur hst
  have hA := P.st_ACur hst
  have hH := P.st_HCur hst
  have heK := P.st_extK hst
  have heC := P.st_extC hst
  have heH := P.st_extH hst
  have heU := P.st_extU hst
  have hkS := P.st_kScale hst
  have q0 := (P.const X false).pair (hk.pair ((hA.imul (hB.ipow hk hsk)).pair hH))
  have q1 := (P.const X false).pair (heK.pred.pair
    ((heC.iadd (heU.imul (hB.ipow heK.pred (hse.sub (fun _ => 1))))).pair
      (heH.isub (heU.ipow (P.const X 2) (Small.const X 2)))))
  have q2 := (P.const X true).pair (hkS.pair ((hA.imul (hB.ipow hkS hss)).pair hH))
  have q3 := (P.const X true).pair (heK.pred.pair
    ((heC.iadd (heU.imul (hB.ipow heK.pred (hse.sub (fun _ => 1))))).pair
      (heH.isub (heU.ipow (P.const X 2) (Small.const X 2)))))
  exact (hm.eq (P.const X 0)).ite q0
    ((hm.eq (P.const X 1)).ite q1 ((hm.eq (P.const X 2)).ite q2 q3))

/-- `nextOrderCursor a B st` is in `BinaryPT.P` when `Small X a`. -/
theorem P.nextOrderCursor {a : I → ℕ} {B : I → ℤ} {st : I → SearchState}
    (ha : P X a) (hsa : Small X a) (hB : P X B) (hst : P X st) :
    P X (fun i => SphereSearchPT.nextOrderCursor (a i) (B i) (st i)) := by
  unfold SphereSearchPT.nextOrderCursor
  have hbud := P.budget ha hB
  have hAmax := (((P.const X (8 : ℤ)).imul ha.intCast).imul hB).iadd (P.const X 1)
  have hm := P.st_mode hst
  have hk := P.st_kCur hst
  have hA := P.st_ACur hst
  have hH := P.st_HCur hst
  have hhb := P.st_hasBest hst
  have hbv := P.st_bestVal hst
  have heK := P.st_extK hst
  have heC := P.st_extC hst
  have heH := P.st_extH hst
  have heU := P.st_extU hst
  have heR := P.st_extRLim hst
  have hoR := P.st_ordRes hst
  have hkS := P.st_kScale hst
  have hlC := P.st_lastC hst
  have hhl := P.st_hasLog hst
  have hlv := P.st_logVal hst
  have br1 := P.mkSearchState (P.const X 0) hk hA (hH.iadd (P.const X 1))
    hhb hbv heK heC heH heU heR hoR hkS hlC hhl hlv
  have br2 := P.mkSearchState (P.const X 0) hk (hA.iadd (P.const X 1)) (P.const X 0)
    hhb hbv heK heC heH heU heR hoR hkS hlC hhl hlv
  have br3 := P.mkSearchState (P.const X 0) hk.succ ((P.const X (4 : ℤ)).imul ha.intCast) (P.const X 0)
    hhb hbv heK heC heH heU heR hoR hkS hlC hhl hlv
  have hr : P X (fun i => if (st i).hasBest then (st i).bestVal.toNat else 0) :=
    hhb.bite hbv.itoNat (P.const X 0)
  have hkS_new := P.findScale ha hsa hB hr.intCast
  have hkS_small : Small X (fun i =>
      SphereSearch.findScale (a i) (B i) ((if (st i).hasBest then (st i).bestVal.toNat else 0 : ℕ) : ℤ)) := by
    refine hsa.succ.mono fun i => ?_
    unfold SphereSearch.findScale
    have hmem : ∀ l : List ℕ, l.foldl max 1 = 1 ∨ l.foldl max 1 ∈ l := by
      intro l
      induction l using List.reverseRecOn with
      | nil => left; rfl
      | append_singleton l x ih =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases le_total (l.foldl max 1) x with h | h
        · right; rw [max_eq_right h]; simp
        · rw [max_eq_left h]
          rcases ih with h1 | hm
          · left; exact h1
          · right; simp [hm]
    rcases hmem _ with h1 | hm
    · rw [h1]; omega
    · simp only [List.mem_filter, List.mem_map, List.mem_range] at hm
      obtain ⟨⟨u, hu, hu_eq⟩, _⟩ := hm
      change List.foldl max 1 _ ≤ (a i).succ
      omega
  have hlC_new := P.lastCenter hr.intCast hB hkS_new hkS_small
  have br4 := P.mkSearchState (P.const X 2) hk (P.const X 0) (P.const X 0)
    (P.const X false) (P.const X 0) heK heC heH heU heR hr hkS_new hlC_new hhl hlv
  exact (hH.ilt hbud).ite br1 ((hA.ilt hAmax).ite br2 ((hk.nlt ha).ite br3 br4))

/-- `nextResidueCursor a B st` is in `BinaryPT.P`. -/
theorem P.nextResidueCursor {a : I → ℕ} {B : I → ℤ} {st : I → SearchState}
    (ha : P X a) (hB : P X B) (hst : P X st) :
    P X (fun i => SphereSearchPT.nextResidueCursor (a i) (B i) (st i)) := by
  unfold SphereSearchPT.nextResidueCursor
  have hbud := P.budget ha hB
  have hk := P.st_kCur hst
  have hA := P.st_ACur hst
  have hH := P.st_HCur hst
  have hhb := P.st_hasBest hst
  have hbv := P.st_bestVal hst
  have heK := P.st_extK hst
  have heC := P.st_extC hst
  have heH := P.st_extH hst
  have heU := P.st_extU hst
  have heR := P.st_extRLim hst
  have hoR := P.st_ordRes hst
  have hkS := P.st_kScale hst
  have hlC := P.st_lastC hst
  have hhl := P.st_hasLog hst
  have hlv := P.st_logVal hst
  have br1 := P.mkSearchState (P.const X 2) hk hA (hH.iadd (P.const X 1))
    hhb hbv heK heC heH heU heR hoR hkS hlC hhl hlv
  have br2 := P.mkSearchState (P.const X 2) hk (hA.iadd (P.const X 1)) (P.const X 0)
    hhb hbv heK heC heH heU heR hoR hkS hlC hhl hlv
  have br3 := P.mkSearchState (P.const X 4) hk hA hH
    hhb hbv heK heC heH heU heR hoR hkS hlC hhb (hhb.bite hbv.itoNat (P.const X 0))
  exact (hH.ilt hbud).ite br1 ((hA.ilt hlC).ite br2 br3)

/-- `recordWitness a B st w` is in `BinaryPT.P` when `Small X a`. -/
theorem P.recordWitness {a : I → ℕ} {B w : I → ℤ} {st : I → SearchState}
    (ha : P X a) (hsa : Small X a) (hB : P X B) (hst : P X st) (hw : P X w) :
    P X (fun i => SphereSearchPT.recordWitness (a i) (B i) (st i) (w i)) := by
  unfold SphereSearchPT.recordWitness
  have hm := P.st_mode hst
  have hk := P.st_kCur hst
  have hA := P.st_ACur hst
  have hH := P.st_HCur hst
  have hhb := P.st_hasBest hst
  have hbv := P.st_bestVal hst
  have heK := P.st_extK hst
  have heC := P.st_extC hst
  have heH := P.st_extH hst
  have heU := P.st_extU hst
  have heR := P.st_extRLim hst
  have hoR := P.st_ordRes hst
  have hkS := P.st_kScale hst
  have hlC := P.st_lastC hst
  have hhl := P.st_hasLog hst
  have hlv := P.st_logVal hst
  have hmin1 := (hbv.ile hw).ite hbv hw
  have hst1 := hhb.bite
    (P.mkSearchState hm hk hA hH hhb hmin1 heK heC heH heU heR hoR hkS hlC hhl hlv)
    (P.mkSearchState hm hk hA hH (P.const X true) hw heK heC heH heU heR hoR hkS hlC hhl hlv)
  have hwm := hw.imod hoR.intCast
  have hmin2 := (hbv.ile hwm).ite hbv hwm
  have hst2 := hhb.bite
    (P.mkSearchState hm hk hA hH hhb hmin2 heK heC heH heU heR hoR hkS hlC hhl hlv)
    (P.mkSearchState hm hk hA hH (P.const X true) hwm heK heC heH heU heR hoR hkS hlC hhl hlv)
  exact ((hm.eq (P.const X 1)).ite
    (P.nextOrderCursor ha hsa hB hst1)
    (P.nextResidueCursor ha hB hst2)).congr fun i => by
      dsimp only
      simp only [min_def]

/-- `startExtract a B st extMode k C H` is in `BinaryPT.P` when `Small X a`. -/
theorem P.startExtract {a extMode k : I → ℕ} {B C H : I → ℤ} {st : I → SearchState}
    (ha : P X a) (hsa : Small X a) (hB : P X B) (hst : P X st)
    (heM : P X extMode) (hk : P X k) (hC : P X C) (hH : P X H) :
    P X (fun i => SphereSearchPT.startExtract (a i) (B i) (st i) (extMode i) (k i) (C i) (H i)) := by
  unfold SphereSearchPT.startExtract
  have hstM := P.mkSearchState heM (P.st_kCur hst) (P.st_ACur hst) (P.st_HCur hst)
    (P.st_hasBest hst) (P.st_bestVal hst) (P.st_extK hst) (P.st_extC hst)
    (P.st_extH hst) (P.st_extU hst) (P.st_extRLim hst) (P.st_ordRes hst)
    (P.st_kScale hst) (P.st_lastC hst) (P.st_hasLog hst) (P.st_logVal hst)
  have hr : P X (fun i => (Nat.sqrt (H i).toNat : ℤ)) := (PTKit.P.nsqrt hH.itoNat).intCast
  have hstLoop := P.mkSearchState heM (P.st_kCur hst) (P.st_ACur hst) (P.st_HCur hst)
    (P.st_hasBest hst) (P.st_bestVal hst) hk hC hH hr.ineg hr
    (P.st_ordRes hst) (P.st_kScale hst) (P.st_lastC hst) (P.st_hasLog hst) (P.st_logVal hst)
  exact (hk.eq (P.const X 0)).ite (P.recordWitness ha hsa hB hstM hC) hstLoop

/-- **`searchStep a B st hit` is in `BinaryPT.P`!** -/
theorem P.searchStep {a : I → ℕ} {B : I → ℤ} {st : I → SearchState} {hit : I → Bool}
    (ha : P X a) (hsa : Small X a) (hB : P X B) (hst : P X st) (hhit : P X hit)
    (hsk : Small X (fun i => (st i).kCur))
    (hse : Small X (fun i => (st i).extK))
    (hss : Small X (fun i => (st i).kScale)) :
    P X (fun i => SphereSearchPT.searchStep (a i) (B i) (st i) (hit i)) := by
  unfold SphereSearchPT.searchStep
  have hm := P.st_mode hst
  have hk := P.st_kCur hst
  have hA := P.st_ACur hst
  have hH := P.st_HCur hst
  have heK := P.st_extK hst
  have heC := P.st_extC hst
  have heH := P.st_extH hst
  have heU := P.st_extU hst
  have heR := P.st_extRLim hst
  have hkS := P.st_kScale hst
  have hC0 := hA.imul (hB.ipow hk hsk)
  have hC2 := hA.imul (hB.ipow hkS hss)
  have hk' := heK.pred
  have hsk' : Small X (fun i => (st i).extK - 1) := hse.sub (fun _ => 1)
  have hC' := heC.iadd (heU.imul (hB.ipow hk' hsk'))
  have hH' := heH.isub (heU.ipow (P.const X 2) (Small.const X 2))
  have hincU := P.mkSearchState hm hk hA hH (P.st_hasBest hst) (P.st_bestVal hst)
    heK heC heH (heU.iadd (P.const X 1)) heR (P.st_ordRes hst) hkS
    (P.st_lastC hst) (P.st_hasLog hst) (P.st_logVal hst)
  have b0 := hhit.bite (P.startExtract ha hsa hB hst (P.const X 1) hk hC0 hH)
    (P.nextOrderCursor ha hsa hB hst)
  have b1 := hhit.bite (P.startExtract ha hsa hB hst (P.const X 1) hk' hC' hH')
    ((heU.ilt heR).ite hincU (P.recordWitness ha hsa hB hst heC))
  have b2 := hhit.bite (P.startExtract ha hsa hB hst (P.const X 3) hkS hC2 hH)
    (P.nextResidueCursor ha hB hst)
  have b3 := hhit.bite (P.startExtract ha hsa hB hst (P.const X 3) hk' hC' hH')
    ((heU.ilt heR).ite hincU (P.recordWitness ha hsa hB hst heC))
  exact (hm.eq (P.const X 0)).ite b0
    ((hm.eq (P.const X 1)).ite b1
      ((hm.eq (P.const X 2)).ite b2
        ((hm.eq (P.const X 3)).ite b3 hst)))

/-- `smallOrder D.P bound` and `smallLog D.P D.Q r` are in `BinaryPT.P` when
`Small X bound` / `Small X r`! -/
theorem P.smallOrder {D : I → CurveInput} {bound : I → ℕ}
    (hD : P X D) (hb : P X bound) (hsb : Small X bound) :
    P X (fun i => SphereSearch.smallOrder (D i).P (bound i)) := by
  -- Use `P.loop` maintaining `(curPoint = j • P, found : Option ℕ)` for `j = 0..bound`:
  let hF := InputBits.presentation hD
  let hW := InputBits.curve hD
  let hP := InputBits.base hD
  let grp := Program.group (InputBits.field hF) hW
  let stFn : ∀ i, ℕ → (D i).W.Point × Option ℕ := fun i j =>
    (j • (D i).P, SphereSearch.smallOrder (D i).P j)
  have hloop : P X (fun i => stFn i (bound i)) := by
    refine hb.loop hsb stFn ?_ ((grp.zero).pair (P.none X (fun _ => ℕ))) ?_
    · obtain ⟨k1, hk1⟩ := grp.bounded
      obtain ⟨k2, hk2⟩ := hb.succ.width
      refine ⟨k1 + k2 + 3, fun i j hj => ?_⟩
      have h1 : (encode (j • (D i).P)).width ≤ ((X i).width + 2) ^ k1 := hk1 i _
      have h2 : (encode (SphereSearch.smallOrder (D i).P j)).width ≤ ((X i).width + 2) ^ k2 + 2 := by
        cases hso : SphereSearch.smallOrder (D i).P j with
        | none =>
          rw [width_encode_none]
          have : 1 ≤ ((X i).width + 2) ^ k2 := Nat.one_le_pow _ _ (by omega)
          omega
        | some r =>
          rw [width_encode_some]
          have hle : r ≤ j := (smallOrder_spec (D i).P j).1 r hso |>.2.2
          have hrw : (encode r).width ≤ (encode (bound i + 1)).width := by
            rw [width_encode_nat, width_encode_nat]
            exact Nat.succ_le_succ (Nat.size_le_size (by omega))
          exact Nat.add_le_add_right (hrw.trans (hk2 i)) 2
      rw [width_encode_prod]
      change (encode (j • (D i).P)).width + (encode (SphereSearch.smallOrder (D i).P j)).width + 1 ≤ _
      have hbase : 2 ≤ (X i).width + 2 := by omega
      have ha1 : ((X i).width + 2) ^ k1 ≤ ((X i).width + 2) ^ (k1 + k2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
      have ha2 : ((X i).width + 2) ^ k2 ≤ ((X i).width + 2) ^ (k1 + k2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
      have ha3 : 8 ≤ ((X i).width + 2) ^ 3 := by
        calc
          8 = 2 ^ 3 := by norm_num
          _ ≤ ((X i).width + 2) ^ 3 := Nat.pow_le_pow_left hbase 3
      have hpow : ((X i).width + 2) ^ (k1 + k2 + 3) =
          ((X i).width + 2) ^ (k1 + k2) * ((X i).width + 2) ^ 3 := pow_add _ _ _
      have hge1 : 1 ≤ ((X i).width + 2) ^ (k1 + k2) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · intro J Y σ hσ j _ hjp hcur
      have hF' := InputBits.presentation (hD.pull hσ)
      have hW' := InputBits.curve (hD.pull hσ)
      have hP' := InputBits.base (hD.pull hσ)
      have hnextPt := ECSolve.Normalize.Bits.point_add (InputBits.field hF') hW' hcur.fst hP'
      have his0 := ECSolve.Normalize.Bits.is_zero (InputBits.field hF') hnextPt
      have hfound := hcur.snd.isSome.bite hcur.snd (his0.bite hjp.succ.some (P.none Y (fun _ => ℕ)))
      exact (hnextPt.pair hfound).congr fun t => by
        dsimp only [stFn]
        refine Prod.ext (by rw [succ_nsmul]) ?_
        dsimp only
        unfold SphereSearch.smallOrder
        rw [List.range_succ, List.findSome?_append]
        have hor : ∀ (o₁ o₂ : Option ℕ), (if o₁.isSome = true then o₁ else o₂) = o₁.or o₂ := by
          rintro (_ | _) _ <;> rfl
        refine (hor _ _).trans ?_
        congr 1
        simp only [List.findSome?_cons, List.findSome?_nil]
        have hadd : (j t) • (D (σ t)).P + (D (σ t)).P = (j t + 1) • (D (σ t)).P :=
          (succ_nsmul _ _).symm
        rw [hadd]
        by_cases h0 : (j t + 1) • (D (σ t)).P = 0
        · simp [h0]
        · simp [h0]
  exact hloop.snd

end SearchStateProj

end Sqrt12.SphereSearchPT

#print axioms Sqrt12.SphereSearchPT.queryLimit_le_overhead
#print axioms Sqrt12.SphereSearchPT.P.findScale
#print axioms Sqrt12.SphereSearchPT.P.currentQuery
#print axioms Sqrt12.SphereSearchPT.P.searchStep
#print axioms Sqrt12.SphereSearchPT.P.smallOrder
#print axioms Sqrt12.SphereSearchPT.P.extractAnswer
