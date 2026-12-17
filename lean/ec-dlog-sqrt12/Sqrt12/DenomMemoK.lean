import Sqrt12.DenomMemoBase

namespace Sqrt12.DenomMemoVM

open scoped BigOperators Polynomial
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.PadicLift Sqrt12.SeriesOps
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM
open Sqrt12.ExplicitDenom Sqrt12.CurveNetBridgePT

/-! ## Section 5: Part 4 — `denomCommonMemoK_VM` (Scalar Memoized DP over `RingCtx`) -/

section DenomMemoKVM

/-- Ring-parameter bit-width scale `D_R` (ZERO `Y` factor, ZERO `K` factor). -/
def D_ring (ctx : RingCtx) : ℕ :=
  ctxWidthBound ctx + elemWidthBound ctx + 2

lemma D_ring_ge_three (ctx : RingCtx) : 3 ≤ D_ring ctx := by
  unfold D_ring elemWidthBound; omega

/-- Concrete `RingData` over `RingCtx`: `(a, r, s, Xs, ys)`. -/
abbrev ConcreteRingData := RingElem × RingElem × RingElem × List RingElem × List RingElem

/-- Validity predicate for `ConcreteRingData` of `m + 1` axes over `ctx`. -/
def ValidRingData (ctx : RingCtx) (m : ℕ) (rdK : ConcreteRingData) : Prop :=
  ValidElem ctx rdK.1 ∧ ValidElem ctx rdK.2.1 ∧ ValidElem ctx rdK.2.2.1 ∧
  rdK.2.2.2.1.length = m + 1 ∧ (∀ e ∈ rdK.2.2.2.1, ValidElem ctx e) ∧
  rdK.2.2.2.2.length = m + 1 ∧ (∀ e ∈ rdK.2.2.2.2, ValidElem ctx e)

/-- Validity predicate for a `BddPair RingElem` over `ctx`. -/
def ValidPairElem (ctx : RingCtx) (p : BddPair RingElem) : Prop :=
  ValidElem ctx p.1 ∧ ValidElem ctx p.2

/-- Evaluate a `ConcreteRingData` into `RingData (Fin (m + 1)) (AdjoinRoot fLift)`. -/
noncomputable def evalRingData {M₀ : ℕ} (fLift : (ZMod M₀)[X]) (ctx : RingCtx) (m : ℕ)
    (rdK : ConcreteRingData) : RingData (Fin (m + 1)) (AdjoinRoot fLift) where
  a := evalElem fLift rdK.1
  r := evalElem fLift rdK.2.1
  s := evalElem fLift rdK.2.2.1
  X i := evalElem fLift (rdK.2.2.2.1.getD i.val (rZero ctx.2.length))
  y i := evalElem fLift (rdK.2.2.2.2.getD i.val (rZero ctx.2.length))

/-- Evaluate a `BddPair RingElem` into `BddPair (AdjoinRoot fLift)`. -/
noncomputable def evalPairElem {M₀ : ℕ} (fLift : (ZMod M₀)[X]) (p : BddPair RingElem) :
    BddPair (AdjoinRoot fLift) :=
  (evalElem fLift p.1, evalElem fLift p.2)

/-- Shape-validity predicate for `nzGrid` of dimensions `3^m × (2*m + 13)`. -/
def ValidNzGrid (m : ℕ) (nzGrid : List (List (Bool × Bool))) : Prop :=
  nzGrid.length = 3 ^ m ∧ ∀ row ∈ nzGrid, row.length = 2 * m + 13

lemma validNzGrid_of_matches {m : ℕ} {nz : (Fin (m + 1) → ℤ) → Bool}
    {nzGrid : List (List (Bool × Bool))} (h : NzGridMatches m nz nzGrid) :
    ValidNzGrid m nzGrid := by
  refine ⟨h.1, fun row hrow => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hrow
  have hget := (h.2 idx (by rw [← h.1]; exact hidx)).1
  rwa [List.getD_eq_getElem _ _ hidx] at hget

/-! ### Concrete `BddPair RingElem` Operations, Validity, Homomorphism, and `BinaryPT.P` -/

def bpPolyK (ctx : RingCtx) (x : RingElem) : BddPair RingElem :=
  (rOne (modSafe ctx.1) ctx.2.length, rAdd (modSafe ctx.1) (rZero ctx.2.length) x)

def bpZeroK (ctx : RingCtx) : BddPair RingElem :=
  (rOne (modSafe ctx.1) ctx.2.length, rZero ctx.2.length)

def bpOneK (ctx : RingCtx) : BddPair RingElem :=
  (rOne (modSafe ctx.1) ctx.2.length, rOne (modSafe ctx.1) ctx.2.length)

def bpNegK (ctx : RingCtx) (p : BddPair RingElem) : BddPair RingElem :=
  (p.1, rSub (modSafe ctx.1) (rZero ctx.2.length) p.2)

def bpMulK (ctx : RingCtx) (p q : BddPair RingElem) : BddPair RingElem :=
  (rMulSafe ctx.1 ctx.2 p.1 q.1, rMulSafe ctx.1 ctx.2 p.2 q.2)

def bpAddK (ctx : RingCtx) (p q : BddPair RingElem) : BddPair RingElem :=
  (rMulSafe ctx.1 ctx.2 p.1 q.1,
   rAdd (modSafe ctx.1) (rMulSafe ctx.1 ctx.2 p.2 q.1) (rMulSafe ctx.1 ctx.2 p.1 q.2))

def bpSubK (ctx : RingCtx) (p q : BddPair RingElem) : BddPair RingElem :=
  (rMulSafe ctx.1 ctx.2 p.1 q.1,
   rSub (modSafe ctx.1) (rMulSafe ctx.1 ctx.2 p.2 q.1) (rMulSafe ctx.1 ctx.2 p.1 q.2))

def bpPow2K (ctx : RingCtx) (p : BddPair RingElem) : BddPair RingElem :=
  (rMulSafe ctx.1 ctx.2 p.1 p.1, rMulSafe ctx.1 ctx.2 p.2 p.2)

def bpByPivotK (ctx : RingCtx) (piv h : BddPair RingElem) : BddPair RingElem :=
  (rMulSafe ctx.1 ctx.2 h.1 piv.2, rMulSafe ctx.1 ctx.2 h.2 piv.1)

def bpPairStepK (ctx : RingCtx) (hd hp hp₁ hp₂ hq hq₁ hq₂ : BddPair RingElem) : BddPair RingElem :=
  bpByPivotK ctx hd
    (bpSubK ctx
      (bpMulK ctx (bpNegK ctx (bpMulK ctx hq₁ hq₂)) (bpPow2K ctx hp))
      (bpMulK ctx (bpNegK ctx (bpMulK ctx hp₁ hp₂)) (bpPow2K ctx hq)))

def bpWardStepK (ctx : RingCtx) (hd he hf a b c d u v w x : BddPair RingElem) : BddPair RingElem :=
  let ht := bpNegK ctx (bpAddK ctx (bpMulK ctx (bpMulK ctx (bpMulK ctx a b) c) d)
                                   (bpMulK ctx (bpMulK ctx (bpMulK ctx u v) w) x))
  bpByPivotK ctx hd (bpByPivotK ctx he (bpByPivotK ctx hf ht))

lemma bpOneK_valid {ctx : RingCtx} (hM : 0 < ctx.1) : ValidPairElem ctx (bpOneK ctx) := by
  unfold bpOneK ValidPairElem; rw [modSafe_eq hM]; exact ⟨rOne_valid hM, rOne_valid hM⟩

lemma bpZeroK_valid {ctx : RingCtx} (hM : 0 < ctx.1) : ValidPairElem ctx (bpZeroK ctx) := by
  unfold bpZeroK ValidPairElem; rw [modSafe_eq hM]; exact ⟨rOne_valid hM, rZero_valid hM⟩

lemma bpPolyK_valid {ctx : RingCtx} (hM : 0 < ctx.1) (x : RingElem) :
    ValidPairElem ctx (bpPolyK ctx x) := by
  unfold bpPolyK ValidPairElem; rw [modSafe_eq hM]
  exact ⟨rOne_valid hM, rAdd_valid hM (rZero_valid hM).1⟩

lemma bpNegK_valid {ctx : RingCtx} (hM : 0 < ctx.1) {p : BddPair RingElem} (hp : ValidPairElem ctx p) :
    ValidPairElem ctx (bpNegK ctx p) := by
  unfold bpNegK ValidPairElem; rw [modSafe_eq hM]
  exact ⟨hp.1, rSub_valid hM (rZero_valid hM).1⟩

lemma bpMulK_valid {ctx : RingCtx} (hM : 0 < ctx.1) (p q : BddPair RingElem) :
    ValidPairElem ctx (bpMulK ctx p q) :=
  ⟨rMulSafe_valid hM _ _, rMulSafe_valid hM _ _⟩

lemma bpAddK_valid {ctx : RingCtx} (hM : 0 < ctx.1) (p q : BddPair RingElem) :
    ValidPairElem ctx (bpAddK ctx p q) := by
  unfold bpAddK ValidPairElem; rw [modSafe_eq hM]
  exact ⟨rMulSafe_valid hM _ _, rAdd_valid hM (rMulSafe_valid hM _ _).1⟩

lemma bpSubK_valid {ctx : RingCtx} (hM : 0 < ctx.1) (p q : BddPair RingElem) :
    ValidPairElem ctx (bpSubK ctx p q) := by
  unfold bpSubK ValidPairElem; rw [modSafe_eq hM]
  exact ⟨rMulSafe_valid hM _ _, rSub_valid hM (rMulSafe_valid hM _ _).1⟩

lemma bpPow2K_valid {ctx : RingCtx} (hM : 0 < ctx.1) (p : BddPair RingElem) :
    ValidPairElem ctx (bpPow2K ctx p) :=
  ⟨rMulSafe_valid hM _ _, rMulSafe_valid hM _ _⟩

lemma bpByPivotK_valid {ctx : RingCtx} (hM : 0 < ctx.1) (piv h : BddPair RingElem) :
    ValidPairElem ctx (bpByPivotK ctx piv h) :=
  ⟨rMulSafe_valid hM _ _, rMulSafe_valid hM _ _⟩

lemma bpPairStepK_valid {ctx : RingCtx} (hM : 0 < ctx.1)
    (hd hp hp₁ hp₂ hq hq₁ hq₂ : BddPair RingElem) :
    ValidPairElem ctx (bpPairStepK ctx hd hp hp₁ hp₂ hq hq₁ hq₂) :=
  bpByPivotK_valid hM _ _

lemma bpWardStepK_valid {ctx : RingCtx} (hM : 0 < ctx.1)
    (hd he hf a b c d u v w x : BddPair RingElem) :
    ValidPairElem ctx (bpWardStepK ctx hd he hf a b c d u v w x) :=
  bpByPivotK_valid hM _ _

lemma evalPairElem_bpPolyK {ctx : RingCtx} (hM : 0 < ctx.1) (hm : 0 < ctx.2.length)
    {x : RingElem} (hx : x.length = ctx.2.length) :
    evalPairElem (ctxPoly ctx.1 ctx.2) (bpPolyK ctx x) = bpPoly (evalElem (ctxPoly ctx.1 ctx.2) x) := by
  have hlen : (rZero ctx.2.length).length = x.length := by simp [rZero, hx]
  simp [evalPairElem, bpPolyK, bpPoly, modSafe_eq hM, evalElem_rOne _ hm,
    evalElem_rAdd _ hlen, evalElem_rZero]

lemma evalPairElem_bpZeroK {ctx : RingCtx} (hM : 0 < ctx.1) (hm : 0 < ctx.2.length) :
    evalPairElem (ctxPoly ctx.1 ctx.2) (bpZeroK ctx) = bpZero := by
  simp [evalPairElem, bpZeroK, bpZero, modSafe_eq hM, evalElem_rOne _ hm, evalElem_rZero]

lemma evalPairElem_bpOneK {ctx : RingCtx} (hM : 0 < ctx.1) (hm : 0 < ctx.2.length) :
    evalPairElem (ctxPoly ctx.1 ctx.2) (bpOneK ctx) = bpOne := by
  simp [evalPairElem, bpOneK, bpOne, modSafe_eq hM, evalElem_rOne _ hm]

lemma evalPairElem_bpNegK {ctx : RingCtx} (hM : 0 < ctx.1) {p : BddPair RingElem}
    (hp : p.2.length = ctx.2.length) :
    evalPairElem (ctxPoly ctx.1 ctx.2) (bpNegK ctx p) =
      bpNeg (evalPairElem (ctxPoly ctx.1 ctx.2) p) := by
  have hlen : (rZero ctx.2.length).length = p.2.length := by simp [rZero, hp]
  simp [evalPairElem, bpNegK, bpNeg, modSafe_eq hM, evalElem_rSub hM _ hlen, evalElem_rZero]

lemma evalPairElem_bpMulK {ctx : RingCtx} (hM : 0 < ctx.1) {p q : BddPair RingElem}
    (hq : ValidPairElem ctx q) :
    evalPairElem (ctxPoly ctx.1 ctx.2) (bpMulK ctx p q) =
      bpMul (evalPairElem (ctxPoly ctx.1 ctx.2) p) (evalPairElem (ctxPoly ctx.1 ctx.2) q) := by
  simp [evalPairElem, bpMulK, bpMul, evalElem_rMulSafe hM hq.1.1, evalElem_rMulSafe hM hq.2.1]

lemma evalPairElem_bpAddK {ctx : RingCtx} (hM : 0 < ctx.1) {p q : BddPair RingElem}
    (hq : ValidPairElem ctx q) :
    evalPairElem (ctxPoly ctx.1 ctx.2) (bpAddK ctx p q) =
      bpAdd (evalPairElem (ctxPoly ctx.1 ctx.2) p) (evalPairElem (ctxPoly ctx.1 ctx.2) q) := by
  have h1 := (rMulSafe_valid hM p.2 q.1).1
  have h2 := (rMulSafe_valid hM p.1 q.2).1
  simp [evalPairElem, bpAddK, bpAdd, modSafe_eq hM, evalElem_rAdd _ (h1.trans h2.symm),
    evalElem_rMulSafe hM hq.1.1, evalElem_rMulSafe hM hq.2.1]

lemma evalPairElem_bpSubK {ctx : RingCtx} (hM : 0 < ctx.1) {p q : BddPair RingElem}
    (hq : ValidPairElem ctx q) :
    evalPairElem (ctxPoly ctx.1 ctx.2) (bpSubK ctx p q) =
      bpSub (evalPairElem (ctxPoly ctx.1 ctx.2) p) (evalPairElem (ctxPoly ctx.1 ctx.2) q) := by
  have h1 := (rMulSafe_valid hM p.2 q.1).1
  have h2 := (rMulSafe_valid hM p.1 q.2).1
  simp [evalPairElem, bpSubK, bpSub, modSafe_eq hM, evalElem_rSub hM _ (h1.trans h2.symm),
    evalElem_rMulSafe hM hq.1.1, evalElem_rMulSafe hM hq.2.1]

lemma evalPairElem_bpPow2K {ctx : RingCtx} (hM : 0 < ctx.1) {p : BddPair RingElem}
    (hp : ValidPairElem ctx p) :
    evalPairElem (ctxPoly ctx.1 ctx.2) (bpPow2K ctx p) =
      bpPow (evalPairElem (ctxPoly ctx.1 ctx.2) p) 2 := by
  simp [evalPairElem, bpPow2K, bpPow, sq, evalElem_rMulSafe hM hp.1.1, evalElem_rMulSafe hM hp.2.1]

lemma evalPairElem_bpByPivotK {ctx : RingCtx} (hM : 0 < ctx.1) {piv h : BddPair RingElem}
    (hpiv : ValidPairElem ctx piv) :
    evalPairElem (ctxPoly ctx.1 ctx.2) (bpByPivotK ctx piv h) =
      bpByPivot (evalPairElem (ctxPoly ctx.1 ctx.2) piv) (evalPairElem (ctxPoly ctx.1 ctx.2) h) := by
  simp [evalPairElem, bpByPivotK, bpByPivot, evalElem_rMulSafe hM hpiv.2.1,
    evalElem_rMulSafe hM hpiv.1.1]

lemma evalPairElem_bpPairStepK {ctx : RingCtx} (hM : 0 < ctx.1)
    {hd hp hp₁ hp₂ hq hq₁ hq₂ : BddPair RingElem}
    (hvd : ValidPairElem ctx hd) (hvp : ValidPairElem ctx hp)
    (hvp₂ : ValidPairElem ctx hp₂) (hvq : ValidPairElem ctx hq) (hvq₂ : ValidPairElem ctx hq₂) :
    evalPairElem (ctxPoly ctx.1 ctx.2) (bpPairStepK ctx hd hp hp₁ hp₂ hq hq₁ hq₂) =
      bpPairStep (evalPairElem (ctxPoly ctx.1 ctx.2) hd)
        (evalPairElem (ctxPoly ctx.1 ctx.2) hp) (evalPairElem (ctxPoly ctx.1 ctx.2) hp₁)
        (evalPairElem (ctxPoly ctx.1 ctx.2) hp₂) (evalPairElem (ctxPoly ctx.1 ctx.2) hq)
        (evalPairElem (ctxPoly ctx.1 ctx.2) hq₁) (evalPairElem (ctxPoly ctx.1 ctx.2) hq₂) := by
  unfold bpPairStepK bpPairStep
  rw [evalPairElem_bpByPivotK hM hvd,
      evalPairElem_bpSubK hM (bpMulK_valid hM _ _),
      evalPairElem_bpMulK hM (bpPow2K_valid hM _),
      evalPairElem_bpMulK hM (bpPow2K_valid hM _),
      evalPairElem_bpNegK hM (bpMulK_valid hM _ _).2.1,
      evalPairElem_bpNegK hM (bpMulK_valid hM _ _).2.1,
      evalPairElem_bpMulK hM hvq₂, evalPairElem_bpMulK hM hvp₂,
      evalPairElem_bpPow2K hM hvp, evalPairElem_bpPow2K hM hvq]

lemma evalPairElem_bpWardStepK {ctx : RingCtx} (hM : 0 < ctx.1)
    {hd he hf a b c d u v w x : BddPair RingElem}
    (hvd : ValidPairElem ctx hd) (hve : ValidPairElem ctx he) (hvf : ValidPairElem ctx hf)
    (hvb : ValidPairElem ctx b) (hvc : ValidPairElem ctx c) (hvd' : ValidPairElem ctx d)
    (hvv : ValidPairElem ctx v) (hvw : ValidPairElem ctx w) (hvx : ValidPairElem ctx x) :
    evalPairElem (ctxPoly ctx.1 ctx.2) (bpWardStepK ctx hd he hf a b c d u v w x) =
      bpWardStep (evalPairElem (ctxPoly ctx.1 ctx.2) hd)
        (evalPairElem (ctxPoly ctx.1 ctx.2) he) (evalPairElem (ctxPoly ctx.1 ctx.2) hf)
        (evalPairElem (ctxPoly ctx.1 ctx.2) a) (evalPairElem (ctxPoly ctx.1 ctx.2) b)
        (evalPairElem (ctxPoly ctx.1 ctx.2) c) (evalPairElem (ctxPoly ctx.1 ctx.2) d)
        (evalPairElem (ctxPoly ctx.1 ctx.2) u) (evalPairElem (ctxPoly ctx.1 ctx.2) v)
        (evalPairElem (ctxPoly ctx.1 ctx.2) w) (evalPairElem (ctxPoly ctx.1 ctx.2) x) := by
  unfold bpWardStepK bpWardStep
  dsimp only
  rw [evalPairElem_bpByPivotK hM hvd, evalPairElem_bpByPivotK hM hve,
      evalPairElem_bpByPivotK hM hvf, evalPairElem_bpNegK hM (bpAddK_valid hM _ _).2.1,
      evalPairElem_bpAddK hM (bpMulK_valid hM _ _),
      evalPairElem_bpMulK hM hvd', evalPairElem_bpMulK hM hvc, evalPairElem_bpMulK hM hvb,
      evalPairElem_bpMulK hM hvx, evalPairElem_bpMulK hM hvw, evalPairElem_bpMulK hM hvv]

/-! ### `BinaryPT.P` for All Concrete `BddPair RingElem` Combinators -/

section P_PairK

variable {I : Type} {X : I → Tree}

theorem P_bpOneK {ctx : I → RingCtx} (hc : P X ctx) : P X (fun i => bpOneK (ctx i)) :=
  let h1 := P_rOne (P_modSafe hc.fst) hc.snd.length hc.snd.length_small
  h1.pair h1

theorem P_bpZeroK {ctx : I → RingCtx} (hc : P X ctx) : P X (fun i => bpZeroK (ctx i)) :=
  (P_rOne (P_modSafe hc.fst) hc.snd.length hc.snd.length_small).pair
    (P_rZero hc.snd.length hc.snd.length_small)

theorem P_bpPolyK {ctx : I → RingCtx} {x : I → RingElem} (hc : P X ctx) (hx : P X x) :
    P X (fun i => bpPolyK (ctx i) (x i)) :=
  (P_rOne (P_modSafe hc.fst) hc.snd.length hc.snd.length_small).pair
    (P.rAdd (P_modSafe hc.fst) (P_rZero hc.snd.length hc.snd.length_small) hx)

theorem P_bpNegK {ctx : I → RingCtx} {p : I → BddPair RingElem} (hc : P X ctx) (hp : P X p) :
    P X (fun i => bpNegK (ctx i) (p i)) :=
  hp.fst.pair (P.rSub (P_modSafe hc.fst) (P_rZero hc.snd.length hc.snd.length_small) hp.snd)

theorem P_bpMulK {ctx : I → RingCtx} {p q : I → BddPair RingElem}
    (hc : P X ctx) (hp : P X p) (hq : P X q) :
    P X (fun i => bpMulK (ctx i) (p i) (q i)) :=
  (P_rMulSafe hc.fst hc.snd hp.fst hq.fst).pair (P_rMulSafe hc.fst hc.snd hp.snd hq.snd)

theorem P_bpAddK {ctx : I → RingCtx} {p q : I → BddPair RingElem}
    (hc : P X ctx) (hp : P X p) (hq : P X q) :
    P X (fun i => bpAddK (ctx i) (p i) (q i)) :=
  (P_rMulSafe hc.fst hc.snd hp.fst hq.fst).pair
    (P.rAdd (P_modSafe hc.fst)
      (P_rMulSafe hc.fst hc.snd hp.snd hq.fst)
      (P_rMulSafe hc.fst hc.snd hp.fst hq.snd))

theorem P_bpSubK {ctx : I → RingCtx} {p q : I → BddPair RingElem}
    (hc : P X ctx) (hp : P X p) (hq : P X q) :
    P X (fun i => bpSubK (ctx i) (p i) (q i)) :=
  (P_rMulSafe hc.fst hc.snd hp.fst hq.fst).pair
    (P.rSub (P_modSafe hc.fst)
      (P_rMulSafe hc.fst hc.snd hp.snd hq.fst)
      (P_rMulSafe hc.fst hc.snd hp.fst hq.snd))

theorem P_bpPow2K {ctx : I → RingCtx} {p : I → BddPair RingElem} (hc : P X ctx) (hp : P X p) :
    P X (fun i => bpPow2K (ctx i) (p i)) :=
  (P_rMulSafe hc.fst hc.snd hp.fst hp.fst).pair (P_rMulSafe hc.fst hc.snd hp.snd hp.snd)

theorem P_bpByPivotK {ctx : I → RingCtx} {piv h : I → BddPair RingElem}
    (hc : P X ctx) (hpiv : P X piv) (hh : P X h) :
    P X (fun i => bpByPivotK (ctx i) (piv i) (h i)) :=
  (P_rMulSafe hc.fst hc.snd hh.fst hpiv.snd).pair (P_rMulSafe hc.fst hc.snd hh.snd hpiv.fst)

theorem P_bpPairStepK {ctx : I → RingCtx} {hd hp hp₁ hp₂ hq hq₁ hq₂ : I → BddPair RingElem}
    (hc : P X ctx) (hhd : P X hd) (hhp : P X hp) (hhp₁ : P X hp₁) (hhp₂ : P X hp₂)
    (hhq : P X hq) (hhq₁ : P X hq₁) (hhq₂ : P X hq₂) :
    P X (fun i => bpPairStepK (ctx i) (hd i) (hp i) (hp₁ i) (hp₂ i) (hq i) (hq₁ i) (hq₂ i)) :=
  P_bpByPivotK hc hhd
    (P_bpSubK hc
      (P_bpMulK hc (P_bpNegK hc (P_bpMulK hc hhq₁ hhq₂)) (P_bpPow2K hc hhp))
      (P_bpMulK hc (P_bpNegK hc (P_bpMulK hc hhp₁ hhp₂)) (P_bpPow2K hc hhq)))

theorem P_bpWardStepK {ctx : I → RingCtx} {hd he hf a b c d u v w x : I → BddPair RingElem}
    (hc : P X ctx) (hhd : P X hd) (hhe : P X he) (hhf : P X hf)
    (ha : P X a) (hb : P X b) (hhc : P X c) (hd' : P X d)
    (hu : P X u) (hv : P X v) (hw : P X w) (hx : P X x) :
    P X (fun i => bpWardStepK (ctx i) (hd i) (he i) (hf i)
      (a i) (b i) (c i) (d i) (u i) (v i) (w i) (x i)) :=
  let ht := P_bpNegK hc (P_bpAddK hc
    (P_bpMulK hc (P_bpMulK hc (P_bpMulK hc ha hb) hhc) hd')
    (P_bpMulK hc (P_bpMulK hc (P_bpMulK hc hu hv) hw) hx))
  P_bpByPivotK hc hhd (P_bpByPivotK hc hhe (P_bpByPivotK hc hhf ht))

/-- Append a single element `v` to `xs` via `List.ofFn` (so it is directly in `BinaryPT.P`). -/
def listSnoc {α : Type*} (xs : List α) (v : α) : List α :=
  List.ofFn fun (i : Fin (xs.length + 1)) =>
    if i.val < xs.length then xs.getD i.val v else v

lemma listSnoc_eq_append {α : Type*} (xs : List α) (v : α) :
    listSnoc xs v = xs ++ [v] := by
  apply List.ext_getElem
  · simp [listSnoc]
  · intro i hi1 hi2
    simp only [listSnoc, List.getElem_ofFn]
    by_cases hlt : i < xs.length
    · rw [if_pos hlt, List.getD_eq_getElem _ _ hlt, List.getElem_append_left hlt]
    · have heq : i = xs.length := by simp [listSnoc] at hi1; omega
      subst heq
      rw [if_neg (lt_irrefl _), List.getElem_append_right le_rfl]
      simp

theorem P_listSnoc {A : I → Type} [∀ i, Pack (A i)]
    {xs : ∀ i, List (A i)} {v : ∀ i, A i}
    (hxs : P X xs) (hv : P X v) :
    P X (fun i => listSnoc (xs i) (v i)) := by
  refine (hxs.length.nadd (P.const X 1)).ofFn hxs.length_small.succ ?_
  intro J Y σ hσ k hk
  exact (hk.finVal.nlt (hxs.pull hσ).length).ite
    ((hxs.pull hσ).listGetD hk.finVal (hv.pull hσ))
    (hv.pull hσ)

theorem P_listReplicate {A : I → Type} [∀ i, Pack (A i)]
    {n : I → ℕ} {v : ∀ i, A i}
    (hn : P X n) (hns : BinaryPT.Small X n) (hv : P X v) :
    P X (fun i => List.replicate (n i) (v i)) := by
  refine (hn.ofFn (f := fun i _ => v i) hns fun {_ _ _} hσ _ _ => hv.pull hσ).congr fun i => ?_
  simp [List.ofFn_const]

end P_PairK

/-! ### Concrete Scalar Tables (`bpAxisTableK`, `bpRowTableK`, `bpCrossK`, `bpPairK`) -/

def bpAxisSmallK (ctx : RingCtx) (rdK : ConcreteRingData) (k : ℕ) : BddPair RingElem :=
  let a := rdK.1
  let r := rdK.2.1
  let s := rdK.2.2.1
  let mS := modSafe ctx.1
  if k = 0 then bpZeroK ctx
  else if k = 1 then bpOneK ctx
  else if k = 2 then bpPolyK ctx a
  else if k = 3 then bpPolyK ctx (rMulSafe ctx.1 ctx.2 s (rMulSafe ctx.1 ctx.2 a a))
  else
    let a2 := rMulSafe ctx.1 ctx.2 a a
    let a4 := rMulSafe ctx.1 ctx.2 a2 a2
    let rs := rMulSafe ctx.1 ctx.2 r s
    bpPolyK ctx (rMulSafe ctx.1 ctx.2 a4 (rSub mS rs a))

def bpAxisStepK (ctx : RingCtx) (rdK : ConcreteRingData) (tbl : List (BddPair RingElem)) (k : ℕ) :
    BddPair RingElem :=
  if k ≤ 4 then bpAxisSmallK ctx rdK k
  else
    let i := k / 2 + 1
    let j := k - i
    let d1 := bpOneK ctx
    bpPairStepK ctx (tbl.getD (i - j) d1)
      (tbl.getD i d1) (tbl.getD (i + 1) d1) (tbl.getD (i - 1) d1)
      (tbl.getD j d1) (tbl.getD (j + 1) d1) (tbl.getD (j - 1) d1)

def bpAxisTableKLoop (ctx : RingCtx) (rdK : ConcreteRingData) : ℕ → List (BddPair RingElem)
  | 0 => []
  | n + 1 =>
    let prev := bpAxisTableKLoop ctx rdK n
    listSnoc prev (bpAxisStepK ctx rdK prev n)

def bpAxisTableK (ctx : RingCtx) (rdK : ConcreteRingData) (Kmax : ℕ) : List (BddPair RingElem) :=
  bpAxisTableKLoop ctx rdK (Kmax + 1)

/-- Concrete `bpAxisRowBase` for `k ∈ {-2, -1, 0, 1, 2}` encoded as `kShift = k + 2 ∈ {0, 1, 2, 3, 4}`. -/
def bpAxisRowBaseK (ctx : RingCtx) (rdK : ConcreteRingData) (idx kShift : ℕ) : BddPair RingElem :=
  let a := rdK.1
  let r := rdK.2.1
  let z := rZero ctx.2.length
  let xi := rdK.2.2.2.1.getD idx z
  let yi := rdK.2.2.2.2.getD idx z
  let mS := modSafe ctx.1
  if kShift = 0 then
    bpPolyK ctx (rMulSafe ctx.1 ctx.2 a
      (rSub mS (rSub mS (rNeg mS yi) (rMulSafe ctx.1 ctx.2 r xi)) a))
  else if kShift = 1 then
    bpPolyK ctx (rNeg mS xi)
  else if kShift = 2 then
    bpOneK ctx
  else if kShift = 3 then
    bpOneK ctx
  else
    (rMulSafe ctx.1 ctx.2 xi xi, rMulSafe ctx.1 ctx.2 a yi)

/-- Concrete `bpSignedRowBase` for `kShift = k + 2 ∈ {0, 1, 2, 3, 4}` (`-k` has shift `4 - kShift`). -/
def bpSignedRowBaseK (ctx : RingCtx) (rdK : ConcreteRingData) (idx : ℕ) (pos : Bool) (kShift : ℕ) :
    BddPair RingElem :=
  if pos then bpAxisRowBaseK ctx rdK idx kShift
  else bpNegK ctx (bpAxisRowBaseK ctx rdK idx (4 - kShift))

/-- Concrete `bpRowStep` for nonneg `k = +d` (`isNeg = false`) or nonpos `k = -d` (`isNeg = true`). -/
def bpRowStepK (ctx : RingCtx) (rdK : ConcreteRingData)
    (axisTbl rowTbl : List (BddPair RingElem)) (Kmax idx : ℕ) (pos isNeg : Bool) (d : ℕ) :
    BddPair RingElem :=
  let d1 := bpOneK ctx
  if d ≤ 2 then
    let kShift := if isNeg then 2 - d else 2 + d
    bpSignedRowBaseK ctx rdK idx pos kShift
  else if !isNeg then
    let a := d / 2
    let b := d - a
    let diffShift := if d % 2 = 0 then 2 else 1
    bpPairStepK ctx (bpSignedRowBaseK ctx rdK idx pos diffShift)
      (rowTbl.getD (Kmax + a) d1)
      (rowTbl.getD (Kmax + a + 1) d1)
      (rowTbl.getD (Kmax + a - 1) d1)
      (axisTbl.getD b d1)
      (axisTbl.getD (b + 1) d1)
      (axisTbl.getD (b - 1) d1)
  else
    let aNat := d / 2
    let bNat := d - aNat
    let diffShift := 2 + d % 2
    bpPairStepK ctx (bpSignedRowBaseK ctx rdK idx pos diffShift)
      (rowTbl.getD (Kmax - aNat) d1)
      (rowTbl.getD (Kmax + 1 - aNat) d1)
      (rowTbl.getD (Kmax - 1 - aNat) d1)
      (bpNegK ctx (axisTbl.getD bNat d1))
      (bpNegK ctx (axisTbl.getD (bNat - 1) d1))
      (bpNegK ctx (axisTbl.getD (bNat + 1) d1))

def bpRowTableKLoop (ctx : RingCtx) (rdK : ConcreteRingData)
    (axisTbl : List (BddPair RingElem)) (Kmax idx : ℕ) (pos : Bool) :
    ℕ → List (BddPair RingElem)
  | 0 => List.replicate (2 * Kmax + 1) (bpOneK ctx)
  | n + 1 =>
    let prev := bpRowTableKLoop ctx rdK axisTbl Kmax idx pos n
    let vPos := bpRowStepK ctx rdK axisTbl prev Kmax idx pos false n
    let tbl1 := listSet prev (Kmax + n) vPos
    let vNeg := bpRowStepK ctx rdK axisTbl tbl1 Kmax idx pos true n
    listSet tbl1 (Kmax - n) vNeg

def bpRowTableK (ctx : RingCtx) (rdK : ConcreteRingData)
    (axisTbl : List (BddPair RingElem)) (Kmax idx : ℕ) (pos : Bool) : List (BddPair RingElem) :=
  bpRowTableKLoop ctx rdK axisTbl Kmax idx pos (Kmax + 1)

def bpCrossK (ctx : RingCtx) (rdK : ConcreteRingData) (idx₁ idx₂ : ℕ) (p₁ p₂ : Bool) :
    BddPair RingElem :=
  let z := rZero ctx.2.length
  let xi := rdK.2.2.2.1.getD idx₁ z
  let xj := rdK.2.2.2.1.getD idx₂ z
  let mS := modSafe ctx.1
  if p₁ then
    if p₂ then bpPolyK ctx (rSub mS xj xi) else bpOneK ctx
  else
    if p₂ then bpNegK ctx (bpOneK ctx) else bpPolyK ctx (rSub mS xi xj)

/-- Lookup `rowTbls[idx][pos][rk]` where `rowTbls` has `m + 1` entries, each `(rowFalse, rowTrue)`. -/
def getRowK (ctx : RingCtx) (rowTbls : List (List (BddPair RingElem) × List (BddPair RingElem)))
    (idx : ℕ) (pos : Bool) (rk : ℕ) : BddPair RingElem :=
  let pair := rowTbls.getD idx ([], [])
  (if pos then pair.2 else pair.1).getD rk (bpOneK ctx)

/-- Concrete `bpPairFromTables` for `k = -(2*m + 6) + kIdx` (`kIdx < 2*m + 13`, `Kmax = 2*m + 7`). -/
def bpPairFromTablesK (ctx : RingCtx) (rdK : ConcreteRingData)
    (axisTbl : List (BddPair RingElem))
    (rowTbls : List (List (BddPair RingElem) × List (BddPair RingElem)))
    (m idx₁ idx₂ : ℕ) (p₁ p₂ : Bool) (kIdx : ℕ) : BddPair RingElem :=
  let d1 := bpOneK ctx
  let aBase := kIdx / 2 + m + 4
  let l := kIdx % 2
  let getR (idx : ℕ) (p : Bool) (rk : ℕ) := getRowK ctx rowTbls idx p rk
  bpWardStepK ctx (bpCrossK ctx rdK idx₁ idx₂ p₁ p₂) (axisTbl.getD (l + 1) d1) d1
    (getR idx₂ p₂ (aBase + 1 + l)) (getR idx₂ p₂ (aBase - 1))
    (getR idx₁ p₁ (aBase + l)) (getR idx₁ p₁ aBase)
    (getR idx₁ p₁ (aBase + 1 + l)) (bpNegK ctx (getR idx₁ p₁ (aBase - 1)))
    (getR idx₂ p₂ (aBase + l)) (getR idx₂ p₂ aBase)

/-- Concrete `bpBlockListRow` computing the `2*m + 13` entries of row `code` (`< 3^m`). -/
def memoKRowFn (ctx : RingCtx) (rdK : ConcreteRingData)
    (axisTbl : List (BddPair RingElem))
    (rowTbls : List (List (BddPair RingElem) × List (BddPair RingElem)))
    (nzGrid : List (List (Bool × Bool)))
    (dpTbl : List (List (BddPair RingElem))) (m code : ℕ) : List (BddPair RingElem) :=
  let d1 := bpOneK ctx
  let kSpan := 2 * m + 13
  let kBaseNat := 2 * m + 6
  let Kmax := 2 * m + 7
  let sp := splitCodeFirstTwoCode code
  let f1 := firstNonzeroCode code
  List.ofFn fun (kIdxFin : Fin kSpan) =>
    let kIdx := kIdxFin.val
    if !sp.1 then
      if !f1.1 then
        if kBaseNat ≤ kIdx then axisTbl.getD (kIdx - kBaseNat) d1
        else bpNegK ctx (axisTbl.getD (kBaseNat - kIdx) d1)
      else
        let idx := min (f1.2.1 + 1) m
        getRowK ctx rowTbls idx f1.2.2.1 (kIdx + 1)
    else
      let idx₁ := min (sp.2.1 + 1) m
      let p₁ := sp.2.2.1
      let idx₂ := min (sp.2.2.2.1 + 1) m
      let p₂ := sp.2.2.2.2.1
      let code₁ := sp.2.2.2.2.2.1
      let code₂ := sp.2.2.2.2.2.2.1
      let code₁₂ := sp.2.2.2.2.2.2.2
      let f12 := firstNonzeroCode code₁₂
      if !f12.1 then
        bpPairFromTablesK ctx rdK axisTbl rowTbls m idx₁ idx₂ p₁ p₂ kIdx
      else
        let tBit := ((nzGrid.getD code₁₂ []).getD kIdx (false, false)).1
        let tNat := if tBit then 1 else 2
        let kSubIdx := kIdx - tNat
        let getCell (c ki : ℕ) := (dpTbl.getD c []).getD ki d1
        bpWardStepK ctx (bpCrossK ctx rdK idx₁ idx₂ p₁ p₂)
          (axisTbl.getD tNat d1)
          (bpNegK ctx (getCell code₁₂ kSubIdx))
          (getRowK ctx rowTbls idx₂ p₂ (Kmax + tNat))
          (getCell code₁ kSubIdx)
          (getCell code₂ kIdx)
          (getRowK ctx rowTbls idx₁ p₁ Kmax)
          (getRowK ctx rowTbls idx₁ p₁ (Kmax + tNat))
          (bpNegK ctx (getCell code₂ kSubIdx))
          (getCell code₁ kIdx)
          (getRowK ctx rowTbls idx₂ p₂ Kmax)

/-! ### Explicit `StackVM` Loop State & Functions for `denomCommonMemoK_VM` -/

abbrev MemoKInput := RingCtx × ℕ × ConcreteRingData × List (List (Bool × Bool))

abbrev MemoKState :=
  MemoKInput ×
  List (BddPair RingElem) ×
  List (List (BddPair RingElem) × List (BddPair RingElem)) ×
  ℕ ×
  List (List (BddPair RingElem))

/-- Effective `m` bounded by `(nzGrid.getD 0 []).length` so it is unconditionally `Small`. -/
def mEffK (inp : MemoKInput) : ℕ :=
  min inp.2.1 (inp.2.2.2.getD 0 []).length

lemma mEffK_eq {ctx : RingCtx} {m : ℕ} {rdK : ConcreteRingData}
    {nzGrid : List (List (Bool × Bool))} (hnz : ValidNzGrid m nzGrid) :
    mEffK (ctx, m, rdK, nzGrid) = m := by
  unfold mEffK
  have hpos : 0 < nzGrid.length := by rw [hnz.1]; exact Nat.pow_pos (by decide)
  have h0 : (nzGrid.getD 0 []).length = 2 * m + 13 := by
    rw [List.getD_eq_getElem _ _ hpos]
    exact hnz.2 _ (List.getElem_mem hpos)
  dsimp only
  omega

/-- Phase 1 (Init): precompute `axisTbl` (`2*m+8`) and `rowTbls` (`(m+1) × 2 × (4*m+15)`),
initialize `code = 0` and empty `dpTbl = []`. -/
def memoKInitFn (inp : MemoKInput) : MemoKState :=
  let ctx := inp.1
  let m := mEffK inp
  let rdK := inp.2.2.1
  let Kmax := 2 * m + 7
  let axisTbl := bpAxisTableK ctx rdK Kmax
  let rowTbls := List.ofFn fun (i : Fin (m + 1)) =>
    (bpRowTableK ctx rdK axisTbl Kmax i.val false,
     bpRowTableK ctx rdK axisTbl Kmax i.val true)
  (inp, axisTbl, rowTbls, 0, [])

/-- Loop guard for the `3^(s-1)`-iteration `StackVM` DP loop. -/
def memoKCondFn (st : MemoKState) : Bool :=
  decide (st.2.2.2.1 < st.1.2.2.2.length)

/-- Phase 2 (Loop body, executed `3^m` times): compute row `code` of `2*m + 13` `BddPair RingElem`s,
append it to `dpTbl`, and increment `code`. -/
def memoKStepFn (st : MemoKState) : MemoKState :=
  let inp := st.1
  let axisTbl := st.2.1
  let rowTbls := st.2.2.1
  let code := st.2.2.2.1
  let dpTbl := st.2.2.2.2
  let m := mEffK inp
  let row := memoKRowFn inp.1 inp.2.2.1 axisTbl rowTbls inp.2.2.2 dpTbl m code
  (inp, axisTbl, rowTbls, code + 1, listSnoc dpTbl row)

/-- Phase 3 (Final product): multiply `p.1 * p.2` (if `pBit`) or `p.1` over `code < 3^m, j < 13`. -/
def memoKFinRowProd (ctx : RingCtx) (m : ℕ) (nzRow : List (Bool × Bool))
    (dpRow : List (BddPair RingElem)) (init : RingElem) : RingElem :=
  (List.range 13).foldl (fun acc j =>
    let kIdx := 2 * m + j
    let p := dpRow.getD kIdx (bpOneK ctx)
    let pBit := (nzRow.getD kIdx (false, false)).2
    let factor := if pBit then rMulSafe ctx.1 ctx.2 p.1 p.2 else p.1
    rMulSafe ctx.1 ctx.2 acc factor) init

def memoKFinFn (st : MemoKState) : RingElem :=
  let inp := st.1
  let ctx := inp.1
  let m := mEffK inp
  let nzGrid := inp.2.2.2
  let dpTbl := st.2.2.2.2
  let init := rOne (modSafe ctx.1) ctx.2.length
  (List.range nzGrid.length).foldl (fun acc code =>
    memoKFinRowProd ctx m (nzGrid.getD code []) (dpTbl.getD code []) acc) init

/-- End-to-end concrete scalar function evaluated by `denomCommonMemoK_VM`. -/
def denomCommonMemoK_fn (inp : MemoKInput) : RingElem :=
  memoKFinFn (memoKStepFn^[inp.2.2.2.length] (memoKInitFn inp))

/-! ### Exact Algebraic Agreement of `denomCommonMemoK_fn` with `ExplicitDenom.denomCommon` -/

lemma bpAxisTableK_spec {ctx : RingCtx} {m : ℕ} {rdK : ConcreteRingData}
    (hM : 0 < ctx.1) (hm : 0 < ctx.2.length) (hrd : ValidRingData ctx m rdK) (Kmax : ℕ) :
    let tbl := bpAxisTableK ctx rdK Kmax
    let fLift := ctxPoly ctx.1 ctx.2
    let rd := evalRingData fLift ctx m rdK
    tbl.length = Kmax + 1 ∧
    (∀ p ∈ tbl, ValidPairElem ctx p) ∧
    (∀ k ≤ Kmax, evalPairElem fLift (tbl.getD k (bpOneK ctx)) =
      (bpAxisTable rd Kmax).getD k bpOne) := by
  let fLift := ctxPoly ctx.1 ctx.2
  let rd := evalRingData fLift ctx m rdK
  have hsmall : ∀ k, ValidPairElem ctx (bpAxisSmallK ctx rdK k) ∧
      evalPairElem fLift (bpAxisSmallK ctx rdK k) = bpAxisSmall rd k := by
    intro k
    unfold bpAxisSmallK bpAxisSmall
    rcases k with _ | _ | _ | _ | k'
    · exact ⟨bpZeroK_valid hM, evalPairElem_bpZeroK hM hm⟩
    · exact ⟨bpOneK_valid hM, evalPairElem_bpOneK hM hm⟩
    · refine ⟨bpPolyK_valid hM _, ?_⟩
      simpa [rd, evalRingData] using evalPairElem_bpPolyK hM hm hrd.1.1
    · refine ⟨bpPolyK_valid hM _, ?_⟩
      change evalPairElem fLift (bpPolyK ctx (rMulSafe ctx.1 ctx.2 rdK.2.2.1 (rMulSafe ctx.1 ctx.2 rdK.1 rdK.1))) =
        bpPoly (rd.s * rd.a ^ 2)
      rw [evalPairElem_bpPolyK hM hm (rMulSafe_valid hM _ _).1,
          evalElem_rMulSafe hM (rMulSafe_valid hM _ _).1,
          evalElem_rMulSafe hM hrd.1.1]
      simp only [rd, evalRingData, sq]; rfl
    · refine ⟨bpPolyK_valid hM _, ?_⟩
      have hsub_len : (rSub (modSafe ctx.1) (rMulSafe ctx.1 ctx.2 rdK.2.1 rdK.2.2.1) rdK.1).length =
          ctx.2.length := by rw [rSub_length, (rMulSafe_valid hM _ _).1]
      have hmul_len : (rMulSafe ctx.1 ctx.2 rdK.2.1 rdK.2.2.1).length = rdK.1.length := by
        rw [(rMulSafe_valid hM _ _).1, hrd.1.1]
      have hne0 : k' + 4 ≠ 0 := by omega
      have hne1 : k' + 4 ≠ 1 := by omega
      have hne2 : k' + 4 ≠ 2 := by omega
      have hne3 : k' + 4 ≠ 3 := by omega
      simp only [hne0, hne1, hne2, hne3, ↓reduceIte]
      change evalPairElem fLift (bpPolyK ctx (rMulSafe ctx.1 ctx.2
          (rMulSafe ctx.1 ctx.2 (rMulSafe ctx.1 ctx.2 rdK.1 rdK.1) (rMulSafe ctx.1 ctx.2 rdK.1 rdK.1))
          (rSub (modSafe ctx.1) (rMulSafe ctx.1 ctx.2 rdK.2.1 rdK.2.2.1) rdK.1))) =
        bpPoly (rd.a ^ 4 * (rd.r * rd.s - rd.a))
      rw [evalPairElem_bpPolyK hM hm (rMulSafe_valid hM _ _).1, evalElem_rMulSafe hM hsub_len,
          modSafe_eq hM, evalElem_rSub hM _ hmul_len,
          evalElem_rMulSafe hM hrd.2.2.1.1,
          evalElem_rMulSafe hM (rMulSafe_valid hM _ _).1,
          evalElem_rMulSafe hM hrd.1.1]
      simp only [rd, evalRingData]
      congr 1; ring
  have hinv : ∀ N,
      let tbl := bpAxisTableKLoop ctx rdK N
      tbl.length = N ∧
      (∀ p ∈ tbl, ValidPairElem ctx p) ∧
      (∀ k < N, evalPairElem fLift (tbl.getD k (bpOneK ctx)) = bpAxisNat rd k) := by
    intro N
    induction N with
    | zero => simp [bpAxisTableKLoop]
    | succ N ih =>
      obtain ⟨hlen, hval, hget⟩ := ih
      set prev := bpAxisTableKLoop ctx rdK N
      have hstep_val : ValidPairElem ctx (bpAxisStepK ctx rdK prev N) := by
        unfold bpAxisStepK
        split_ifs
        · exact (hsmall N).1
        · exact bpPairStepK_valid hM _ _ _ _ _ _ _
      have hget_prev_val : ∀ k, ValidPairElem ctx (prev.getD k (bpOneK ctx)) := fun k => by
        by_cases hk : k < prev.length
        · rw [List.getD_eq_getElem _ _ hk]; exact hval _ (List.getElem_mem hk)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact bpOneK_valid hM
      have hstep_eval : evalPairElem fLift (bpAxisStepK ctx rdK prev N) = bpAxisNat rd N := by
        unfold bpAxisStepK bpAxisNat
        split_ifs with h4
        · exact (hsmall N).2
        · dsimp only
          rw [evalPairElem_bpPairStepK hM (hget_prev_val _) (hget_prev_val _)
                (hget_prev_val _) (hget_prev_val _) (hget_prev_val _),
              hget _ (by omega), hget _ (by omega), hget _ (by omega), hget _ (by omega),
              hget _ (by omega), hget _ (by omega), hget _ (by omega)]
      have hloop_eq : bpAxisTableKLoop ctx rdK (N + 1) = prev ++ [bpAxisStepK ctx rdK prev N] := by
        unfold bpAxisTableKLoop; rw [listSnoc_eq_append]
      rw [hloop_eq]
      refine ⟨by simp [hlen], fun p hp => ?_, fun k hk => ?_⟩
      · rcases List.mem_append.mp hp with hp | hp
        · exact hval p hp
        · simp only [List.mem_singleton] at hp; subst hp; exact hstep_val
      · by_cases hlt : k < N
        · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
              List.getElem_append_left (by omega), ← List.getD_eq_getElem prev _ (by omega)]
          exact hget k hlt
        · have heq : k = N := by omega
          subst heq
          rw [List.getD_eq_getElem _ _ (by simp [hlen]),
              List.getElem_append_right (by omega)]
          simp only [hlen, Nat.sub_self, List.getElem_singleton]
          exact hstep_eval
  obtain ⟨hlen, hval, hget⟩ := hinv (Kmax + 1)
  refine ⟨hlen, hval, fun k hk => ?_⟩
  change evalPairElem fLift ((bpAxisTableKLoop ctx rdK (Kmax + 1)).getD k (bpOneK ctx)) = _
  rw [hget k (by omega), (bpAxisTable_spec rd Kmax).2 k hk]

lemma bpRowTableK_spec {ctx : RingCtx} {m : ℕ} {rdK : ConcreteRingData}
    (hM : 0 < ctx.1) (hm : 0 < ctx.2.length) (hrd : ValidRingData ctx m rdK)
    (i : Fin (m + 1)) (pos : Bool) (Kmax : ℕ) :
    let axisTbl := bpAxisTableK ctx rdK Kmax
    let tbl := bpRowTableK ctx rdK axisTbl Kmax i.val pos
    let fLift := ctxPoly ctx.1 ctx.2
    let rd := evalRingData fLift ctx m rdK
    tbl.length = 2 * Kmax + 1 ∧
    (∀ p ∈ tbl, ValidPairElem ctx p) ∧
    (∀ k : ℤ, k.natAbs ≤ Kmax →
      evalPairElem fLift (tbl.getD (k + Kmax).toNat (bpOneK ctx)) = bpRow rd i pos k) := by
  let fLift := ctxPoly ctx.1 ctx.2
  let rd := evalRingData fLift ctx m rdK
  let axisTbl := bpAxisTableK ctx rdK Kmax
  obtain ⟨_, haxVal, haxGet⟩ := bpAxisTableK_spec hM hm hrd Kmax
  have hax_val : ∀ k, ValidPairElem ctx (axisTbl.getD k (bpOneK ctx)) := fun k => by
    by_cases hk : k < axisTbl.length
    · rw [List.getD_eq_getElem _ _ hk]; exact haxVal _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact bpOneK_valid hM
  have hax_eval : ∀ k ≤ Kmax, evalPairElem fLift (axisTbl.getD k (bpOneK ctx)) = bpAxisNat rd k := by
    intro k hk; rw [haxGet k hk, (bpAxisTable_spec rd Kmax).2 k hk]
  have hxi_val : ValidElem ctx (rdK.2.2.2.1.getD i.val (rZero ctx.2.length)) := by
    rw [List.getD_eq_getElem _ _ (by rw [hrd.2.2.2.1]; exact i.isLt)]
    exact hrd.2.2.2.2.1 _ (List.getElem_mem _)
  have hyi_val : ValidElem ctx (rdK.2.2.2.2.getD i.val (rZero ctx.2.length)) := by
    rw [List.getD_eq_getElem _ _ (by rw [hrd.2.2.2.2.2.1]; exact i.isLt)]
    exact hrd.2.2.2.2.2.2 _ (List.getElem_mem _)
  have hbase_eval : ∀ k : ℤ, k.natAbs ≤ 2 →
      ValidPairElem ctx (bpAxisRowBaseK ctx rdK i.val (k + 2).toNat) ∧
      evalPairElem fLift (bpAxisRowBaseK ctx rdK i.val (k + 2).toNat) = bpAxisRowBase rd i k := by
    intro k hk
    have hcases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · refine ⟨bpPolyK_valid hM _, ?_⟩
      unfold bpAxisRowBaseK bpAxisRowBase
      simp only [show ((-2 : ℤ) + 2).toNat = 0 by decide, ↓reduceIte, modSafe_eq hM]
      have hlen1 : (rNeg ctx.1 (rdK.2.2.2.2.getD i.val (rZero ctx.2.length))).length =
          (rMulSafe ctx.1 ctx.2 rdK.2.1 (rdK.2.2.2.1.getD i.val (rZero ctx.2.length))).length := by
        rw [(rNeg_valid hM hyi_val.1).1, (rMulSafe_valid hM _ _).1]
      have hlen2 : (rSub ctx.1 (rNeg ctx.1 (rdK.2.2.2.2.getD i.val (rZero ctx.2.length)))
          (rMulSafe ctx.1 ctx.2 rdK.2.1 (rdK.2.2.2.1.getD i.val (rZero ctx.2.length)))).length =
          rdK.1.length := by
        rw [rSub_length, (rNeg_valid hM hyi_val.1).1, hrd.1.1]
      have hlen3 : (rSub ctx.1 (rSub ctx.1 (rNeg ctx.1 (rdK.2.2.2.2.getD i.val (rZero ctx.2.length)))
          (rMulSafe ctx.1 ctx.2 rdK.2.1 (rdK.2.2.2.1.getD i.val (rZero ctx.2.length)))) rdK.1).length =
          ctx.2.length := by
        rw [rSub_length, rSub_length, (rNeg_valid hM hyi_val.1).1]
      rw [evalPairElem_bpPolyK hM hm (rMulSafe_valid hM _ _).1, evalElem_rMulSafe hM hlen3,
          evalElem_rSub hM _ hlen2, evalElem_rSub hM _ hlen1, evalElem_rNeg hM,
          evalElem_rMulSafe hM hxi_val.1]
      rfl
    · refine ⟨bpPolyK_valid hM _, ?_⟩
      change evalPairElem fLift (bpPolyK ctx (rNeg (modSafe ctx.1) (rdK.2.2.2.1.getD i.val (rZero ctx.2.length)))) =
        bpPoly (-rd.X i)
      rw [modSafe_eq hM, evalPairElem_bpPolyK hM hm (rNeg_valid hM hxi_val.1).1, evalElem_rNeg hM]; rfl
    · refine ⟨bpOneK_valid hM, ?_⟩
      change evalPairElem fLift (bpOneK ctx) = bpOne
      exact evalPairElem_bpOneK hM hm
    · refine ⟨bpOneK_valid hM, ?_⟩
      change evalPairElem fLift (bpOneK ctx) = bpOne
      exact evalPairElem_bpOneK hM hm
    · refine ⟨⟨rMulSafe_valid hM _ _, rMulSafe_valid hM _ _⟩, ?_⟩
      change evalPairElem (ctxPoly ctx.1 ctx.2) (rMulSafe ctx.1 ctx.2 (rdK.2.2.2.1.getD i.val (rZero ctx.2.length))
          (rdK.2.2.2.1.getD i.val (rZero ctx.2.length)),
        rMulSafe ctx.1 ctx.2 rdK.1 (rdK.2.2.2.2.getD i.val (rZero ctx.2.length))) =
        (rd.X i ^ 2, rd.a * rd.y i)
      unfold evalPairElem
      rw [evalElem_rMulSafe hM hxi_val.1, evalElem_rMulSafe hM hyi_val.1]
      simp only [rd, evalRingData, sq]; rfl
  have hsbase : ∀ k : ℤ, k.natAbs ≤ 2 →
      ValidPairElem ctx (bpSignedRowBaseK ctx rdK i.val pos (k + 2).toNat) ∧
      evalPairElem fLift (bpSignedRowBaseK ctx rdK i.val pos (k + 2).toNat) = bpSignedRowBase rd i pos k := by
    intro k hk
    unfold bpSignedRowBaseK bpSignedRowBase
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsh : 4 - (k + 2).toNat = (-k + 2).toNat := by omega
      rw [hsh]
      obtain ⟨hv, he⟩ := hbase_eval (-k) (by omega)
      exact ⟨bpNegK_valid hM hv, by rw [evalPairElem_bpNegK hM hv.2.1, he]⟩
    · simp only [↓reduceIte]
      exact hbase_eval k hk
  have hinv : ∀ N ≤ Kmax + 1,
      let tbl := bpRowTableKLoop ctx rdK axisTbl Kmax i.val pos N
      tbl.length = 2 * Kmax + 1 ∧
      (∀ p ∈ tbl, ValidPairElem ctx p) ∧
      (∀ k : ℤ, k.natAbs < N →
        evalPairElem fLift (tbl.getD (k + Kmax).toNat (bpOneK ctx)) = bpRow rd i pos k) := by
    intro N hN
    induction N with
    | zero =>
      refine ⟨by simp [bpRowTableKLoop], fun p hp => ?_, fun k hk => by omega⟩
      simp only [bpRowTableKLoop, List.mem_replicate] at hp
      rw [hp.2]; exact bpOneK_valid hM
    | succ N ih =>
      obtain ⟨hlen, hval, hget⟩ := ih (by omega)
      set prev := bpRowTableKLoop ctx rdK axisTbl Kmax i.val pos N
      have htbl_val : ∀ (l : List (BddPair RingElem)), (∀ p ∈ l, ValidPairElem ctx p) →
          ∀ idx, ValidPairElem ctx (l.getD idx (bpOneK ctx)) := fun l hl idx => by
        by_cases h : idx < l.length
        · rw [List.getD_eq_getElem _ _ h]; exact hl _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; exact bpOneK_valid hM
      have hstep_pos : ∀ (tbl : List (BddPair RingElem)),
          tbl.length = 2 * Kmax + 1 → (∀ p ∈ tbl, ValidPairElem ctx p) →
          (∀ k' : ℤ, k'.natAbs < N →
            evalPairElem fLift (tbl.getD (k' + Kmax).toNat (bpOneK ctx)) = bpRow rd i pos k') →
          ValidPairElem ctx (bpRowStepK ctx rdK axisTbl tbl Kmax i.val pos false N) ∧
          evalPairElem fLift (bpRowStepK ctx rdK axisTbl tbl Kmax i.val pos false N) =
            bpRow rd i pos (N : ℤ) := by
        intro tbl _ htv htg
        unfold bpRowStepK bpRow
        by_cases h2 : N ≤ 2
        · have h2z : ((N : ℤ)).natAbs ≤ 2 := by omega
          rw [if_pos h2, dif_pos h2z]
          have hsh : (if false = true then 2 - N else 2 + N) = ((N : ℤ) + 2).toNat := by simp; omega
          rw [hsh]; exact hsbase (N : ℤ) h2z
        · have h2z : ¬((N : ℤ)).natAbs ≤ 2 := by omega
          rw [if_neg h2, dif_neg h2z]
          simp only [Bool.not_false, ↓reduceIte]
          have hsh : (if N % 2 = 0 then 2 else 1) =
              (((if (N : ℤ) < 0 then ((N : ℤ) + 1) / 2 else (N : ℤ) / 2) -
                ((N : ℤ) - (if (N : ℤ) < 0 then ((N : ℤ) + 1) / 2 else (N : ℤ) / 2))) + 2).toNat := by
            split_ifs <;> omega
          have hdb_abs : ((if (N : ℤ) < 0 then ((N : ℤ) + 1) / 2 else (N : ℤ) / 2) -
              ((N : ℤ) - (if (N : ℤ) < 0 then ((N : ℤ) + 1) / 2 else (N : ℤ) / 2))).natAbs ≤ 2 := by
            split_ifs <;> omega
          obtain ⟨hsb_v, hsb_e⟩ := hsbase _ hdb_abs
          rw [← hsh] at hsb_v hsb_e
          refine ⟨bpPairStepK_valid hM _ _ _ _ _ _ _, ?_⟩
          rw [evalPairElem_bpPairStepK hM hsb_v (htbl_val tbl htv _) (htbl_val tbl htv _)
                (hax_val _) (hax_val _), hsb_e]
          have ha_eq : (if (N : ℤ) < 0 then ((N : ℤ) + 1) / 2 else (N : ℤ) / 2) = ((N / 2 : ℕ) : ℤ) := by
            rw [if_neg (by omega)]; omega
          have hb_eq : (N : ℤ) - ((N / 2 : ℕ) : ℤ) = ((N - N / 2 : ℕ) : ℤ) := by omega
          have h1 : Kmax + N / 2 = (((N / 2 : ℕ) : ℤ) + Kmax).toNat := by omega
          have h2' : Kmax + N / 2 + 1 = (((N / 2 : ℕ) : ℤ) + 1 + Kmax).toNat := by omega
          have h3 : Kmax + N / 2 - 1 = (((N / 2 : ℕ) : ℤ) - 1 + Kmax).toNat := by omega
          have hax0 : bpAxis rd ((N - N / 2 : ℕ) : ℤ) = bpAxisNat rd (N - N / 2) := by
            unfold bpAxis; simp
          have hax1 : bpAxis rd (((N - N / 2 : ℕ) : ℤ) + 1) = bpAxisNat rd (N - N / 2 + 1) := by
            unfold bpAxis; rw [if_pos (by omega)]; congr 1
          have hax2 : bpAxis rd (((N - N / 2 : ℕ) : ℤ) - 1) = bpAxisNat rd (N - N / 2 - 1) := by
            unfold bpAxis; rw [if_pos (by omega)]; congr 1; omega
          rw [ha_eq, hb_eq, h2', h3, h1,
              htg _ (by omega), htg _ (by omega), htg _ (by omega),
              hax_eval _ (by omega), hax_eval _ (by omega), hax_eval _ (by omega),
              hax0, hax1, hax2]
      have hstep_neg : ∀ (tbl : List (BddPair RingElem)),
          tbl.length = 2 * Kmax + 1 → (∀ p ∈ tbl, ValidPairElem ctx p) →
          (∀ k' : ℤ, k'.natAbs < N →
            evalPairElem fLift (tbl.getD (k' + Kmax).toNat (bpOneK ctx)) = bpRow rd i pos k') →
          ValidPairElem ctx (bpRowStepK ctx rdK axisTbl tbl Kmax i.val pos true N) ∧
          evalPairElem fLift (bpRowStepK ctx rdK axisTbl tbl Kmax i.val pos true N) =
            bpRow rd i pos (-(N : ℤ)) := by
        intro tbl _ htv htg
        unfold bpRowStepK bpRow
        by_cases h2 : N ≤ 2
        · have h2z : (-(N : ℤ)).natAbs ≤ 2 := by omega
          rw [if_pos h2, dif_pos h2z]
          have hsh : (if true = true then 2 - N else 2 + N) = (-(N : ℤ) + 2).toNat := by simp; omega
          rw [hsh]; exact hsbase (-(N : ℤ)) h2z
        · have h2z : ¬(-(N : ℤ)).natAbs ≤ 2 := by omega
          rw [if_neg h2, dif_neg h2z]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have ha_eq : (if -(N : ℤ) < 0 then (-(N : ℤ) + 1) / 2 else -(N : ℤ) / 2) = -((N / 2 : ℕ) : ℤ) := by
            rw [if_pos (by omega)]; omega
          have hb_eq : -(N : ℤ) - (-((N / 2 : ℕ) : ℤ)) = -((N - N / 2 : ℕ) : ℤ) := by omega
          have hsh : 2 + N % 2 =
              ((-((N / 2 : ℕ) : ℤ) - (-((N - N / 2 : ℕ) : ℤ))) + 2).toNat := by omega
          have hdb_abs : (-((N / 2 : ℕ) : ℤ) - (-((N - N / 2 : ℕ) : ℤ))).natAbs ≤ 2 := by omega
          obtain ⟨hsb_v, hsb_e⟩ := hsbase _ hdb_abs
          rw [← hsh] at hsb_v hsb_e
          refine ⟨bpPairStepK_valid hM _ _ _ _ _ _ _, ?_⟩
          rw [evalPairElem_bpPairStepK hM hsb_v (htbl_val tbl htv _) (htbl_val tbl htv _)
                (bpNegK_valid hM (hax_val _)) (bpNegK_valid hM (hax_val _)),
              hsb_e, evalPairElem_bpNegK hM (hax_val _).2.1,
              evalPairElem_bpNegK hM (hax_val _).2.1, evalPairElem_bpNegK hM (hax_val _).2.1]
          have h1 : Kmax - N / 2 = (-((N / 2 : ℕ) : ℤ) + Kmax).toNat := by omega
          have h2' : Kmax + 1 - N / 2 = (-((N / 2 : ℕ) : ℤ) + 1 + Kmax).toNat := by omega
          have h3 : Kmax - 1 - N / 2 = (-((N / 2 : ℕ) : ℤ) - 1 + Kmax).toNat := by omega
          have hax0 : bpAxis rd (-((N - N / 2 : ℕ) : ℤ)) = bpNeg (bpAxisNat rd (N - N / 2)) := by
            unfold bpAxis; rw [if_neg (by omega)]; congr 2; omega
          have hax1 : bpAxis rd (-((N - N / 2 : ℕ) : ℤ) + 1) = bpNeg (bpAxisNat rd (N - N / 2 - 1)) := by
            unfold bpAxis; rw [if_neg (by omega)]; congr 2; omega
          have hax2 : bpAxis rd (-((N - N / 2 : ℕ) : ℤ) - 1) = bpNeg (bpAxisNat rd (N - N / 2 + 1)) := by
            unfold bpAxis; rw [if_neg (by omega)]; congr 2; omega
          rw [ha_eq, hb_eq, h1, h2', h3,
              htg _ (by omega), htg _ (by omega), htg _ (by omega),
              hax_eval _ (by omega), hax_eval _ (by omega), hax_eval _ (by omega),
              hax0, hax1, hax2]
      obtain ⟨hvp_v, hvp_e⟩ := hstep_pos prev hlen hval hget
      set tbl1 := listSet prev (Kmax + N) (bpRowStepK ctx rdK axisTbl prev Kmax i.val pos false N)
      have hlen1 : tbl1.length = 2 * Kmax + 1 := by simp [tbl1, listSet_length, hlen]
      have hval1 : ∀ p ∈ tbl1, ValidPairElem ctx p := fun p hp => by
        rcases listSet_mem hp with rfl | hp'
        · exact hvp_v
        · exact hval p hp'
      have hget1 : ∀ k' : ℤ, k'.natAbs < N →
          evalPairElem fLift (tbl1.getD (k' + Kmax).toNat (bpOneK ctx)) = bpRow rd i pos k' := by
        intro k' hk'
        rw [listSet_getD prev (Kmax + N) (k' + Kmax).toNat _ _ (by omega), if_neg (by omega)]
        exact hget k' hk'
      obtain ⟨hvn_v, hvn_e⟩ := hstep_neg tbl1 hlen1 hval1 hget1
      have hloop_eq : bpRowTableKLoop ctx rdK axisTbl Kmax i.val pos (N + 1) =
          listSet tbl1 (Kmax - N) (bpRowStepK ctx rdK axisTbl tbl1 Kmax i.val pos true N) := rfl
      dsimp only
      rw [hloop_eq]
      refine ⟨by simp [listSet_length, hlen1], fun p hp => ?_, fun k hk => ?_⟩
      · rcases listSet_mem hp with rfl | hp'
        · exact hvn_v
        · exact hval1 p hp'
      · rw [listSet_getD tbl1 (Kmax - N) (k + Kmax).toNat _ _ (by omega)]
        by_cases hneg : (k + Kmax).toNat = Kmax - N
        · rw [if_pos hneg, hvn_e]; congr 1; omega
        · rw [if_neg hneg, listSet_getD prev (Kmax + N) (k + Kmax).toNat _ _ (by omega)]
          by_cases hpos : (k + Kmax).toNat = Kmax + N
          · rw [if_pos hpos, hvp_e]; congr 1; omega
          · rw [if_neg hpos]; exact hget k (by omega)
  obtain ⟨hlen, hval, hget⟩ := hinv (Kmax + 1) le_rfl
  exact ⟨hlen, hval, fun k hk => hget k (by omega)⟩

/-- Exact algebraic agreement of `denomCommonMemoK_fn` with `ExplicitDenom.denomCommon`! -/
theorem denomCommonMemoK_agrees {ctx : RingCtx} {m : ℕ} {rdK : ConcreteRingData}
    {nz : (Fin (m + 1) → ℤ) → Bool} {nzGrid : List (List (Bool × Bool))}
    (hM : 0 < ctx.1) (hm : 0 < ctx.2.length)
    (hrd : ValidRingData ctx m rdK) (hnz : NzGridMatches m nz nzGrid) :
    evalElem (ctxPoly ctx.1 ctx.2) (denomCommonMemoK_fn (ctx, m, rdK, nzGrid)) =
      ExplicitDenom.denomCommon (evalRingData (ctxPoly ctx.1 ctx.2) ctx m rdK)
        0 (List.finRange (m + 1)) nz := by
  let fLift := ctxPoly ctx.1 ctx.2
  let rd := evalRingData fLift ctx m rdK
  let Kmax := 2 * m + 7
  let axisTblK := bpAxisTableK ctx rdK Kmax
  let rowTblsK := List.ofFn fun (i : Fin (m + 1)) =>
    (bpRowTableK ctx rdK axisTblK Kmax i.val false,
     bpRowTableK ctx rdK axisTblK Kmax i.val true)
  let axisTbl := bpAxisTable rd Kmax
  let rowTbl := fun (idx : Fin (m + 1)) (p : Bool) => bpRowTable rd axisTbl idx p Kmax
  have hvnz : ValidNzGrid m nzGrid := validNzGrid_of_matches hnz
  have hmeff : mEffK (ctx, m, rdK, nzGrid) = m := mEffK_eq hvnz
  obtain ⟨_, haxVal, haxGet⟩ := bpAxisTableK_spec hM hm hrd Kmax
  have hax_val : ∀ k, ValidPairElem ctx (axisTblK.getD k (bpOneK ctx)) := fun k => by
    by_cases hk : k < axisTblK.length
    · rw [List.getD_eq_getElem _ _ hk]; exact haxVal _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact bpOneK_valid hM
  have hrow_spec : ∀ (idx : Fin (m + 1)) (p : Bool),
      let rK := if p then (rowTblsK.getD idx.val ([], [])).2 else (rowTblsK.getD idx.val ([], [])).1
      rK.length = 2 * Kmax + 1 ∧ (∀ q ∈ rK, ValidPairElem ctx q) ∧
      ∀ k : ℤ, k.natAbs ≤ Kmax →
        evalPairElem fLift (rK.getD (k + Kmax).toNat (bpOneK ctx)) =
          (rowTbl idx p).getD (k + Kmax).toNat bpOne := by
    intro idx p
    have hget_r : rowTblsK.getD idx.val ([], []) =
        (bpRowTableK ctx rdK axisTblK Kmax idx.val false,
         bpRowTableK ctx rdK axisTblK Kmax idx.val true) := by
      have hlt : idx.val < rowTblsK.length := by rw [List.length_ofFn]; exact idx.isLt
      rw [List.getD_eq_getElem _ _ hlt]
      simp only [rowTblsK, List.getElem_ofFn]
    obtain ⟨hl, hv, hg⟩ := bpRowTableK_spec hM hm hrd idx p Kmax
    have hrt := (bpRowTable_spec rd idx p Kmax).2
    cases p <;> simp only [hget_r, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨hl, hv, fun k hk => by rw [hg k hk, hrt k hk]⟩
    · exact ⟨hl, hv, fun k hk => by rw [hg k hk, hrt k hk]⟩
  have hgetR_val : ∀ (idx : Fin (m + 1)) (p : Bool) (rk : ℕ),
      ValidPairElem ctx (getRowK ctx rowTblsK idx.val p rk) := fun idx p rk => by
    obtain ⟨_, hv, _⟩ := hrow_spec idx p
    unfold getRowK
    by_cases h : rk < (if p then (rowTblsK.getD idx.val ([], [])).2 else (rowTblsK.getD idx.val ([], [])).1).length
    · rw [List.getD_eq_getElem _ _ h]; exact hv _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; exact bpOneK_valid hM
  have hgetR_eval : ∀ (idx : Fin (m + 1)) (p : Bool) (k : ℤ), k.natAbs ≤ Kmax →
      evalPairElem fLift (getRowK ctx rowTblsK idx.val p (k + Kmax).toNat) =
        (rowTbl idx p).getD (k + Kmax).toNat bpOne := fun idx p k hk =>
    (hrow_spec idx p).2.2 k hk
  have hcross_spec : ∀ (i j : Fin (m + 1)) (p₁ p₂ : Bool),
      ValidPairElem ctx (bpCrossK ctx rdK i.val j.val p₁ p₂) ∧
      evalPairElem fLift (bpCrossK ctx rdK i.val j.val p₁ p₂) = bpCross rd i j p₁ p₂ := by
    intro i j p₁ p₂
    have hxi : ValidElem ctx (rdK.2.2.2.1.getD i.val (rZero ctx.2.length)) := by
      rw [List.getD_eq_getElem _ _ (by rw [hrd.2.2.2.1]; exact i.isLt)]
      exact hrd.2.2.2.2.1 _ (List.getElem_mem _)
    have hxj : ValidElem ctx (rdK.2.2.2.1.getD j.val (rZero ctx.2.length)) := by
      rw [List.getD_eq_getElem _ _ (by rw [hrd.2.2.2.1]; exact j.isLt)]
      exact hrd.2.2.2.2.1 _ (List.getElem_mem _)
    unfold bpCrossK bpCross
    cases p₁ <;> cases p₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, modSafe_eq hM]
    · exact ⟨bpPolyK_valid hM _, by
        rw [evalPairElem_bpPolyK hM hm (rSub_valid hM hxi.1).1,
            evalElem_rSub hM _ (hxi.1.trans hxj.1.symm)]; rfl⟩
    · exact ⟨bpNegK_valid hM (bpOneK_valid hM), by
        rw [evalPairElem_bpNegK hM (bpOneK_valid hM).2.1, evalPairElem_bpOneK hM hm]⟩
    · exact ⟨bpOneK_valid hM, evalPairElem_bpOneK hM hm⟩
    · exact ⟨bpPolyK_valid hM _, by
        rw [evalPairElem_bpPolyK hM hm (rSub_valid hM hxj.1).1,
            evalElem_rSub hM _ (hxj.1.trans hxi.1.symm)]; rfl⟩
  -- Step induction on `memoKStepFn^[N]`, parametric in `axisTblK`, `rowTblsK`, `axisTbl`, `rowTbl`
  -- so `bpAxisTableK` and `bpRowTableK` are never unfolded during `isDefEq`!
  have hiter_gen :
      ∀ (axK : List (BddPair RingElem))
        (rtK : List (List (BddPair RingElem) × List (BddPair RingElem)))
        (axP : List (BddPair (AdjoinRoot fLift)))
        (rtP : Fin (m + 1) → Bool → List (BddPair (AdjoinRoot fLift))),
      (∀ k, ValidPairElem ctx (axK.getD k (bpOneK ctx))) →
      (∀ k ≤ Kmax, evalPairElem fLift (axK.getD k (bpOneK ctx)) = axP.getD k bpOne) →
      (∀ (idx : Fin (m + 1)) (p : Bool) (rk : ℕ), ValidPairElem ctx (getRowK ctx rtK idx.val p rk)) →
      (∀ (idx : Fin (m + 1)) (p : Bool) (k : ℤ), k.natAbs ≤ Kmax →
        evalPairElem fLift (getRowK ctx rtK idx.val p (k + Kmax).toNat) =
          (rtP idx p).getD (k + Kmax).toNat bpOne) →
      let stepPoly : List (List (BddPair (AdjoinRoot fLift))) → ℕ →
          List (List (BddPair (AdjoinRoot fLift))) :=
        fun dpTbl code => dpTbl ++ [bpBlockListRow rd axP rtP nzGrid dpTbl code]
      ∀ N ≤ 3 ^ m,
      let st := memoKStepFn^[N] ((ctx, m, rdK, nzGrid), axK, rtK, 0, [])
      let ref := (List.range N).foldl stepPoly []
      st.1 = (ctx, m, rdK, nzGrid) ∧ st.2.1 = axK ∧ st.2.2.1 = rtK ∧
      st.2.2.2.1 = N ∧ st.2.2.2.2.length = N ∧
      (∀ row ∈ st.2.2.2.2, row.length = 2 * m + 13 ∧ ∀ p ∈ row, ValidPairElem ctx p) ∧
      (∀ c < N, ∀ ki < 2 * m + 13,
        evalPairElem fLift ((st.2.2.2.2.getD c []).getD ki (bpOneK ctx)) =
          (ref.getD c []).getD ki bpOne) := by
    intro axK rtK axP rtP hax_val' haxGet' hgetR_val' hgetR_eval' stepPoly N hN
    induction N with
    | zero =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => by simp at h, fun _ h => by omega⟩
    | succ N ih =>
      obtain ⟨hinp, hax, hrt, hcode, hlen, hrows, hcells⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      generalize hst_def : memoKStepFn^[N] ((ctx, m, rdK, nzGrid), axK, rtK, 0, []) = st at hinp hax hrt hcode hlen hrows hcells ⊢
      set ref := (List.range N).foldl stepPoly []
      have hst_eq : memoKStepFn st =
          ((ctx, m, rdK, nzGrid), axK, rtK, N + 1,
           st.2.2.2.2 ++ [memoKRowFn ctx rdK axK rtK nzGrid st.2.2.2.2 m N]) := by
        unfold memoKStepFn; dsimp only
        rw [hinp, hax, hrt, hcode, hmeff, listSnoc_eq_append]
      have href_eq : (List.range (N + 1)).foldl stepPoly [] = stepPoly ref N := by
        rw [List.range_succ, List.foldl_append]; rfl
      rw [hst_eq, href_eq]
      have hN_lt : N < 3 ^ m := by omega
      have href_len : ref.length = N := by
        have hfl : ∀ k, ((List.range k).foldl stepPoly []).length = k := by
          intro k; induction k with
          | zero => simp
          | succ k ihk => rw [List.range_succ, List.foldl_append]; simp [stepPoly, ihk]
        exact hfl N
      have hcell_val : ∀ c ki, ValidPairElem ctx ((st.2.2.2.2.getD c []).getD ki (bpOneK ctx)) := by
        intro c ki
        by_cases hc : c < st.2.2.2.2.length
        · rw [List.getD_eq_getElem _ _ hc]
          have hrc := hrows _ (List.getElem_mem hc)
          by_cases hki : ki < (st.2.2.2.2[c]'hc).length
          · rw [List.getD_eq_getElem _ _ hki]; exact hrc.2 _ (List.getElem_mem hki)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hki)]; exact bpOneK_valid hM
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hc)]; exact bpOneK_valid hM
      have hnew_row : (memoKRowFn ctx rdK axK rtK nzGrid st.2.2.2.2 m N).length = 2 * m + 13 ∧
          (∀ p ∈ memoKRowFn ctx rdK axK rtK nzGrid st.2.2.2.2 m N, ValidPairElem ctx p) ∧
          (∀ ki < 2 * m + 13,
            evalPairElem fLift ((memoKRowFn ctx rdK axK rtK nzGrid st.2.2.2.2 m N).getD ki (bpOneK ctx)) =
              (bpBlockListRow rd axP rtP nzGrid ref N).getD ki bpOne) := by
        have hlen_m : (memoKRowFn ctx rdK axK rtK nzGrid st.2.2.2.2 m N).length = 2 * m + 13 := by
          unfold memoKRowFn; rw [List.length_ofFn]
        have hlen_p : (bpBlockListRow rd axP rtP nzGrid ref N).length = 2 * m + 13 := by
          unfold bpBlockListRow; simp only [List.length_map, List.length_range]
        refine ⟨hlen_m, fun p hp => ?_, fun ki hki => ?_⟩
        · simp only [memoKRowFn, List.mem_ofFn] at hp
          obtain ⟨kIdxFin, rfl⟩ := hp
          split_ifs
          · exact hax_val' _
          · exact bpNegK_valid hM (hax_val' _)
          · exact hgetR_val' ⟨min _ m, by omega⟩ _ _
          · exact bpWardStepK_valid hM _ _ _ _ _ _ _ _ _ _ _
          · exact bpWardStepK_valid hM _ _ _ _ _ _ _ _ _ _ _
          · exact bpWardStepK_valid hM _ _ _ _ _ _ _ _ _ _ _
        · rw [List.getD_eq_getElem _ _ (by rw [hlen_m]; exact hki),
              List.getD_eq_getElem _ _ (by rw [hlen_p]; exact hki)]
          unfold memoKRowFn bpBlockListRow
          rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
          dsimp only
          obtain ⟨ok, pos₁, p₁, pos₂, p₂, code₁, code₂, code₁₂, hsp_def⟩ :
              ∃ ok pos₁ p₁ pos₂ p₂ code₁ code₂ code₁₂,
                splitCodeFirstTwoCode N = (ok, pos₁, p₁, pos₂, p₂, code₁, code₂, code₁₂) :=
            ⟨_, _, _, _, _, _, _, _, rfl⟩
          simp only [hsp_def]
          cases ok
          · simp only [Bool.not_false, ↓reduceIte]
            obtain ⟨f1ok, f1pos, f1p, f1clr, hf1_def⟩ :
                ∃ f1ok f1pos f1p f1clr, firstNonzeroCode N = (f1ok, f1pos, f1p, f1clr) :=
              ⟨_, _, _, _, rfl⟩
            simp only [hf1_def]
            cases f1ok
            · simp only [Bool.not_false, ↓reduceIte]
              unfold bpAxisFromTable
              by_cases hge : 2 * m + 6 ≤ ki
              · rw [if_pos hge, if_pos (by omega)]
                have hto : (-(2 * (m : ℤ) + 6) + (ki : ℤ)).toNat = ki - (2 * m + 6) := by omega
                rw [hto]
                exact haxGet' _ (by dsimp only [Kmax]; omega)
              · rw [if_neg hge, if_neg (by omega), evalPairElem_bpNegK hM (hax_val' _).2.1]
                have hto : (-(-(2 * (m : ℤ) + 6) + (ki : ℤ))).toNat = 2 * m + 6 - ki := by omega
                rw [hto, haxGet' _ (by dsimp only [Kmax]; omega)]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              let idx : Fin (m + 1) := ⟨min (f1pos + 1) m, by omega⟩
              have hsh : ki + 1 = (-(2 * (m : ℤ) + 6) + (ki : ℤ) + Kmax).toNat := by
                dsimp only [Kmax]; omega
              rw [hsh]
              exact hgetR_eval' idx f1p _ (by dsimp only [Kmax]; omega)
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            let idx₁ : Fin (m + 1) := ⟨min (pos₁ + 1) m, by omega⟩
            let idx₂ : Fin (m + 1) := ⟨min (pos₂ + 1) m, by omega⟩
            have hsp_lt : code₁ < N ∧ code₂ < N ∧ code₁₂ < N := by
              have hs := splitCodeFirstTwoCode_spec hN_lt
              cases h0 : splitCodeFirstTwo (offAxes m) N with
              | none => rw [h0] at hs; rw [hsp_def] at hs; simp at hs
              | some tup =>
                rcases tup with ⟨a1, b1, a2, b2, c1, c2, c12⟩
                rw [h0] at hs
                obtain ⟨_, _, _, _, _, _, heq⟩ := hs
                rw [hsp_def] at heq
                obtain ⟨hl1, hl2, hl12, _, _, _⟩ := splitCodeFirstTwo_spec (offAxes m) N h0
                injection heq with _ h1; injection h1 with _ h2; injection h2 with _ h3
                injection h3 with _ h4; injection h4 with _ h5; injection h5 with hc1 h6
                injection h6 with hc2 hc12
                rw [hc1, hc2, hc12]; exact ⟨hl1, hl2, hl12⟩
            obtain ⟨f12ok, f12pos, f12p, f12clr, hf12_def⟩ :
                ∃ f12ok f12pos f12p f12clr, firstNonzeroCode code₁₂ = (f12ok, f12pos, f12p, f12clr) :=
              ⟨_, _, _, _, rfl⟩
            simp only [hf12_def]
            cases f12ok
            · simp only [Bool.not_false, ↓reduceIte]
              unfold bpPairFromTablesK bpPairFromTables
              dsimp only
              set k : ℤ := -(2 * (m : ℤ) + 6) + (ki : ℤ)
              have hl_eq : k % 2 = ((ki % 2 : ℕ) : ℤ) := by
                have hk_rw : k = (ki : ℤ) + 2 * (-(m : ℤ) - 3) := by dsimp only [k]; ring
                rw [hk_rw, Int.add_mul_emod_self_left]; omega
              have ha_eq : k / 2 = ((ki / 2 : ℕ) : ℤ) - ((m + 3 : ℕ) : ℤ) := by
                have hk_rw : k = (ki : ℤ) + 2 * (-(m : ℤ) - 3) := by dsimp only [k]; ring
                rw [hk_rw, Int.add_mul_ediv_left _ _ (by decide : (2 : ℤ) ≠ 0)]
                omega
              have hax_l : evalPairElem fLift (axK.getD (ki % 2 + 1) (bpOneK ctx)) =
                  bpAxisFromTable axP (k % 2 + 1) := by
                unfold bpAxisFromTable
                rw [hl_eq, if_pos (by omega)]
                have hto : (((ki % 2 : ℕ) : ℤ) + 1).toNat = ki % 2 + 1 := by omega
                rw [hto]
                exact haxGet' (ki % 2 + 1) (by dsimp only [Kmax]; omega)
              have hi1 : ki / 2 + m + 4 + 1 + ki % 2 = (k / 2 + 1 + k % 2 + Kmax).toNat := by
                rw [ha_eq, hl_eq]; dsimp only [Kmax]; omega
              have hi2 : ki / 2 + m + 4 - 1 = (k / 2 - 1 + Kmax).toNat := by
                rw [ha_eq]; dsimp only [Kmax]; omega
              have hi3 : ki / 2 + m + 4 + ki % 2 = (k / 2 + k % 2 + Kmax).toNat := by
                rw [ha_eq, hl_eq]; dsimp only [Kmax]; omega
              have hi4 : ki / 2 + m + 4 = (k / 2 + Kmax).toNat := by
                rw [ha_eq]; dsimp only [Kmax]; omega
              have habs1 : (k / 2 + 1 + k % 2).natAbs ≤ Kmax := by
                rw [ha_eq, hl_eq]; dsimp only [Kmax]; omega
              have habs2 : (k / 2 - 1).natAbs ≤ Kmax := by
                rw [ha_eq]; dsimp only [Kmax]; omega
              have habs3 : (k / 2 + k % 2).natAbs ≤ Kmax := by
                rw [ha_eq, hl_eq]; dsimp only [Kmax]; omega
              have habs4 : (k / 2).natAbs ≤ Kmax := by
                rw [ha_eq]; dsimp only [Kmax]; omega
              rw [evalPairElem_bpWardStepK hM (hcross_spec idx₁ idx₂ p₁ p₂).1 (hax_val' _)
                    (bpOneK_valid hM) (hgetR_val' idx₂ p₂ _) (hgetR_val' idx₁ p₁ _)
                    (hgetR_val' idx₁ p₁ _) (bpNegK_valid hM (hgetR_val' idx₁ p₁ _))
                    (hgetR_val' idx₂ p₂ _) (hgetR_val' idx₂ p₂ _),
                  (hcross_spec idx₁ idx₂ p₁ p₂).2, hax_l, evalPairElem_bpOneK hM hm,
                  evalPairElem_bpNegK hM (hgetR_val' idx₁ p₁ _).2.1, hi1, hi2, hi3, hi4,
                  hgetR_eval' idx₂ p₂ _ habs1, hgetR_eval' idx₂ p₂ _ habs2,
                  hgetR_eval' idx₁ p₁ _ habs3, hgetR_eval' idx₁ p₁ _ habs4,
                  hgetR_eval' idx₁ p₁ _ habs1, hgetR_eval' idx₁ p₁ _ habs2,
                  hgetR_eval' idx₂ p₂ _ habs3, hgetR_eval' idx₂ p₂ _ habs4]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              set tBit := ((nzGrid.getD code₁₂ []).getD ki (false, false)).1
              set tNat := if tBit then 1 else 2
              set t : ℤ := if tBit then 1 else 2
              have ht_abs : t.natAbs ≤ Kmax := by dsimp only [t, Kmax]; split_ifs <;> omega
              have ht_add : 2 * m + 7 + tNat = (t + (2 * m + 7 : ℕ)).toNat := by
                dsimp only [t, tNat]; split_ifs <;> omega
              have h0_add : 2 * m + 7 = ((0 : ℤ) + (2 * m + 7 : ℕ)).toNat := by omega
              have h0_abs : (0 : ℤ).natAbs ≤ Kmax := by simp
              have hax_t : evalPairElem fLift (axK.getD tNat (bpOneK ctx)) =
                  bpAxisFromTable axP t := by
                unfold bpAxisFromTable
                rw [if_pos (by dsimp only [t]; split_ifs <;> omega)]
                have ht_to : t.toNat = tNat := by dsimp only [t, tNat]; split_ifs <;> rfl
                rw [ht_to]
                exact haxGet' tNat (by dsimp only [tNat, Kmax]; split_ifs <;> omega)
              have hr_j_t : evalPairElem fLift (getRowK ctx rtK idx₂.val p₂ (2 * m + 7 + tNat)) =
                  (rtP idx₂ p₂).getD (t + Kmax).toNat bpOne := by
                rw [ht_add]; exact hgetR_eval' idx₂ p₂ t ht_abs
              have hr_i_t : evalPairElem fLift (getRowK ctx rtK idx₁.val p₁ (2 * m + 7 + tNat)) =
                  (rtP idx₁ p₁).getD (t + Kmax).toNat bpOne := by
                rw [ht_add]; exact hgetR_eval' idx₁ p₁ t ht_abs
              have hr_i_0 : evalPairElem fLift (getRowK ctx rtK idx₁.val p₁ (2 * m + 7)) =
                  (rtP idx₁ p₁).getD ((0 : ℤ) + Kmax).toNat bpOne := by
                conv_lhs => rw [h0_add]
                exact hgetR_eval' idx₁ p₁ 0 h0_abs
              have hr_j_0 : evalPairElem fLift (getRowK ctx rtK idx₂.val p₂ (2 * m + 7)) =
                  (rtP idx₂ p₂).getD ((0 : ℤ) + Kmax).toNat bpOne := by
                conv_lhs => rw [h0_add]
                exact hgetR_eval' idx₂ p₂ 0 h0_abs
              rw [evalPairElem_bpWardStepK hM (hcross_spec idx₁ idx₂ p₁ p₂).1 (hax_val' tNat)
                    (bpNegK_valid hM (hcell_val _ _)) (hcell_val _ _) (hcell_val _ _)
                    (hgetR_val' idx₁ p₁ (2 * m + 7)) (bpNegK_valid hM (hcell_val _ _))
                    (hcell_val _ _) (hgetR_val' idx₂ p₂ (2 * m + 7)),
                  (hcross_spec idx₁ idx₂ p₁ p₂).2, hax_t,
                  evalPairElem_bpNegK hM (hcell_val _ _).2.1,
                  evalPairElem_bpNegK hM (hcell_val _ _).2.1,
                  hr_j_t, hr_i_t, hr_i_0, hr_j_0,
                  hcells code₁₂ hsp_lt.2.2 (ki - tNat) (by omega),
                  hcells code₁ hsp_lt.1 (ki - tNat) (by omega),
                  hcells code₂ hsp_lt.2.1 ki hki,
                  hcells code₂ hsp_lt.2.1 (ki - tNat) (by omega),
                  hcells code₁ hsp_lt.1 ki hki]
      refine ⟨rfl, rfl, rfl, rfl, by simp [hlen], fun row hrow => ?_, fun c hc ki hki => ?_⟩
      · rcases List.mem_append.mp hrow with hrow | hrow
        · exact hrows row hrow
        · simp only [List.mem_singleton] at hrow; subst hrow; exact ⟨hnew_row.1, hnew_row.2.1⟩
      · by_cases hlt : c < N
        · rw [List.getD_eq_getElem (st.2.2.2.2 ++ [memoKRowFn ctx rdK axK rtK nzGrid st.2.2.2.2 m N]) [] (by simp [hlen]; omega),
              List.getElem_append_left (by omega), ← List.getD_eq_getElem st.2.2.2.2 [] (by omega),
              List.getD_eq_getElem (stepPoly ref N) [] (by simp [stepPoly, href_len]; omega)]
          dsimp only [stepPoly]
          rw [List.getElem_append_left (by omega), ← List.getD_eq_getElem ref [] (by omega)]
          exact hcells c hlt ki hki
        · have hcN : c = N := by omega
          rw [hcN,
              List.getD_eq_getElem (st.2.2.2.2 ++ [memoKRowFn ctx rdK axK rtK nzGrid st.2.2.2.2 m N]) [] (by simp [hlen]),
              List.getElem_append_right (by omega)]
          simp only [hlen, Nat.sub_self, List.getElem_singleton]
          rw [List.getD_eq_getElem (stepPoly ref N) [] (by simp [stepPoly, href_len])]
          dsimp only [stepPoly]
          rw [List.getElem_append_right (by omega)]
          simp only [href_len, Nat.sub_self, List.getElem_singleton]
          exact hnew_row.2.2 ki hki
  have hinit_eq : memoKInitFn (ctx, m, rdK, nzGrid) =
      ((ctx, m, rdK, nzGrid), axisTblK, rowTblsK, 0, []) := by
    unfold memoKInitFn; dsimp only
    generalize mEffK (ctx, m, rdK, nzGrid) = mm at hmeff ⊢
    subst hmeff; rfl
  obtain ⟨hinpF, _, _, _, hlenF, hrowsF, hcellsF⟩ :=
    hiter_gen axisTblK rowTblsK axisTbl rowTbl hax_val haxGet hgetR_val hgetR_eval (3 ^ m) le_rfl
  rw [← hinit_eq] at hinpF hlenF hrowsF hcellsF
  rw [← denomCommonFromListTable_eq rd hnz]
  unfold denomCommonMemoK_fn memoKFinFn denomCommonFromListTable
  dsimp only
  rw [hnz.1]
  generalize hstF_def : memoKStepFn^[3 ^ m] (memoKInitFn (ctx, m, rdK, nzGrid)) = stF at hinpF hlenF hrowsF hcellsF ⊢
  have hinpF' : stF.1 = (ctx, m, rdK, nzGrid) := hinpF
  rw [hinpF', hmeff, hnz.1, modSafe_eq hM]
  set refF := bpBlockListTable rd nzGrid
  have hcell_valF : ∀ c ki, ValidPairElem ctx ((stF.2.2.2.2.getD c []).getD ki (bpOneK ctx)) := by
    intro c ki
    by_cases hc : c < stF.2.2.2.2.length
    · rw [List.getD_eq_getElem _ _ hc]
      have hrc := hrowsF _ (List.getElem_mem hc)
      by_cases hki : ki < (stF.2.2.2.2[c]'hc).length
      · rw [List.getD_eq_getElem _ _ hki]; exact hrc.2 _ (List.getElem_mem hki)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hki)]; exact bpOneK_valid hM
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hc)]; exact bpOneK_valid hM
  -- Outer foldl invariant comparing `evalElem fLift` of concrete product to `denomCommonFromListTable`
  have hfold_gen : ∀ (l : List ℕ) (fK : RingElem → ℕ → RingElem) (fR : AdjoinRoot fLift → ℕ → AdjoinRoot fLift)
      (initK : RingElem) (initR : AdjoinRoot fLift),
      ValidElem ctx initK → evalElem fLift initK = initR →
      (∀ x ∈ l, ∀ a, ValidElem ctx a → ValidElem ctx (fK a x) ∧ evalElem fLift (fK a x) = fR (evalElem fLift a) x) →
      evalElem fLift (l.foldl fK initK) = l.foldl fR initR := by
    intro l fK fR initK initR hvi heq hstep
    induction l generalizing initK initR with
    | nil => exact heq
    | cons x xs ih =>
      simp only [List.foldl_cons]
      obtain ⟨hvx, hex⟩ := hstep x List.mem_cons_self initK hvi
      exact ih (fK initK x) (fR initR x) hvx (heq ▸ hex)
        (fun y hy a ha => hstep y (List.mem_cons_of_mem x hy) a ha)
  refine hfold_gen (List.range (3 ^ m)) _ _ (rOne ctx.1 ctx.2.length) 1 (rOne_valid hM)
    (evalElem_rOne fLift hm) fun code hcode acc hacc => ?_
  have hc : code < 3 ^ m := List.mem_range.mp hcode
  have hrow_valid : ∀ (l : List ℕ) (initK : RingElem), ValidElem ctx initK →
      ValidElem ctx (l.foldl (fun acc' j =>
        let kIdx := 2 * m + j
        let p := (stF.2.2.2.2.getD code []).getD kIdx (bpOneK ctx)
        let pBit := ((nzGrid.getD code []).getD kIdx (false, false)).2
        let factor := if pBit then rMulSafe ctx.1 ctx.2 p.1 p.2 else p.1
        rMulSafe ctx.1 ctx.2 acc' factor) initK) := by
    intro l initK hi
    induction l generalizing initK with
    | nil => exact hi
    | cons _ _ ih => exact ih _ (rMulSafe_valid hM _ _)
  refine ⟨hrow_valid (List.range 13) acc hacc, ?_⟩
  unfold memoKFinRowProd
  refine hfold_gen (List.range 13) _ _ acc (evalElem fLift acc) hacc rfl fun j hj acc' hacc' => ?_
  have hj_lt : j < 13 := List.mem_range.mp hj
  have hki : 2 * m + j < 2 * m + 13 := by omega
  have hpv := hcell_valF code (2 * m + j)
  have hpe := hcellsF code hc (2 * m + j) hki
  have hp1 : evalElem fLift ((stF.2.2.2.2.getD code []).getD (2 * m + j) (bpOneK ctx)).1 =
      ((refF.getD code []).getD (2 * m + j) bpOne).1 := congrArg Prod.fst hpe
  have hp2 : evalElem fLift ((stF.2.2.2.2.getD code []).getD (2 * m + j) (bpOneK ctx)).2 =
      ((refF.getD code []).getD (2 * m + j) bpOne).2 := congrArg Prod.snd hpe
  refine ⟨rMulSafe_valid hM _ _, ?_⟩
  dsimp only
  by_cases hb : ((nzGrid.getD code []).getD (2 * m + j) (false, false)).2 = true
  · rw [if_pos hb, if_pos hb]
    rw [evalElem_rMulSafe hM (rMulSafe_valid hM _ _).1, evalElem_rMulSafe hM hpv.2.1, hp1, hp2]
  · rw [if_neg hb, if_neg hb]
    rw [evalElem_rMulSafe hM hpv.1.1, hp1]

/-! ### `BinaryPT.P` & Explicit `StackVM` Loop Complexity for `denomCommonMemoK_VM` -/

lemma width_encode_bddPair_le {ctx : RingCtx} {p : BddPair RingElem}
    (hp : ValidPairElem ctx p) :
    (encode p).width ≤ 2 * elemWidthBound ctx + 1 := by
  change (encode p.1).width + (encode p.2).width + 1 ≤ _
  have h1 := width_encode_ringElem_le hp.1
  have h2 := width_encode_ringElem_le hp.2
  omega

lemma width_encode_pair_of_bounds {ctx : RingCtx} {p : BddPair RingElem}
    (h1 : p.1.length = ctx.2.length ∧ ∀ x ∈ p.1, x < modSafe ctx.1)
    (h2 : p.2.length = ctx.2.length ∧ ∀ x ∈ p.2, x < modSafe ctx.1) :
    (encode p).width ≤ 2 * (ctx.2.length * ((modSafe ctx.1).size + 2) + 1) + 1 := by
  change (encode p.1).width + (encode p.2).width + 1 ≤ _
  have hw1 := width_encode_list_le p.1 (w := (modSafe ctx.1).size + 1) (fun x hx => by
    rw [width_encode_nat]; exact Nat.succ_le_succ (Nat.size_le_size (h1.2 x hx).le))
  have hw2 := width_encode_list_le p.2 (w := (modSafe ctx.1).size + 1) (fun x hx => by
    rw [width_encode_nat]; exact Nat.succ_le_succ (Nat.size_le_size (h2.2 x hx).le))
  rw [h1.1] at hw1; rw [h2.1] at hw2
  have h12 : (modSafe ctx.1).size + 1 + 1 = (modSafe ctx.1).size + 2 := by omega
  rw [h12] at hw1 hw2; omega

theorem P_bpAxisSmallK {I : Type} {X : I → Tree} {ctx : I → RingCtx} {rdK : I → ConcreteRingData}
    {k : I → ℕ} (hc : P X ctx) (hrd : P X rdK) (hk : P X k) :
    P X (fun i => bpAxisSmallK (ctx i) (rdK i) (k i)) := by
  have ha := hrd.fst
  have hr := hrd.snd.fst
  have hs := hrd.snd.snd.fst
  have hmS := P_modSafe hc.fst
  have ha2 := P_rMulSafe hc.fst hc.snd ha ha
  have ha4 := P_rMulSafe hc.fst hc.snd ha2 ha2
  have hrs := P_rMulSafe hc.fst hc.snd hr hs
  have h4 := P_bpPolyK hc (P_rMulSafe hc.fst hc.snd ha4 (P.rSub hmS hrs ha))
  have h3 := P_bpPolyK hc (P_rMulSafe hc.fst hc.snd hs ha2)
  have h2 := P_bpPolyK hc ha
  exact (hk.eq (P.const X 0)).ite (P_bpZeroK hc)
    ((hk.eq (P.const X 1)).ite (P_bpOneK hc)
      ((hk.eq (P.const X 2)).ite h2
        ((hk.eq (P.const X 3)).ite h3 h4)))

def SafePair (ctx : RingCtx) (p : BddPair RingElem) : Prop :=
  (p.1.length = ctx.2.length ∧ ∀ x ∈ p.1, x < modSafe ctx.1) ∧
  (p.2.length = ctx.2.length ∧ ∀ x ∈ p.2, x < modSafe ctx.1)

lemma safePair_width_le {ctx : RingCtx} {p : BddPair RingElem} (hp : SafePair ctx p) :
    (encode p).width ≤ 2 * (ctx.2.length * ((modSafe ctx.1).size + 2) + 1) + 1 :=
  width_encode_pair_of_bounds hp.1 hp.2

lemma safePair_bpOneK (ctx : RingCtx) : SafePair ctx (bpOneK ctx) :=
  ⟨rOne_valid (ctx := (modSafe ctx.1, ctx.2)) (modSafe_pos ctx.1),
   rOne_valid (ctx := (modSafe ctx.1, ctx.2)) (modSafe_pos ctx.1)⟩

lemma safePair_bpZeroK (ctx : RingCtx) : SafePair ctx (bpZeroK ctx) :=
  ⟨rOne_valid (ctx := (modSafe ctx.1, ctx.2)) (modSafe_pos ctx.1),
   rZero_valid (ctx := (modSafe ctx.1, ctx.2)) (modSafe_pos ctx.1)⟩

lemma safePair_bpPolyK (ctx : RingCtx) (x : RingElem) : SafePair ctx (bpPolyK ctx x) := by
  unfold bpPolyK
  exact ⟨rOne_valid (ctx := (modSafe ctx.1, ctx.2)) (modSafe_pos ctx.1),
    ⟨by rw [rAdd_length]; simp [rZero], rAdd_mem_lt (modSafe_pos ctx.1) _ _⟩⟩

lemma safePair_bpNegK {ctx : RingCtx} {p : BddPair RingElem} (hp : SafePair ctx p) :
    SafePair ctx (bpNegK ctx p) := by
  unfold bpNegK
  exact ⟨hp.1, ⟨by rw [rSub_length]; simp [rZero], rSub_mem_lt (modSafe_pos ctx.1) _ _⟩⟩

lemma safePair_bpPairStepK (ctx : RingCtx) (hd hp hp₁ hp₂ hq hq₁ hq₂ : BddPair RingElem) :
    SafePair ctx (bpPairStepK ctx hd hp hp₁ hp₂ hq hq₁ hq₂) :=
  ⟨rMulSafe_bounds _ _ _ _, rMulSafe_bounds _ _ _ _⟩

lemma safePair_bpAxisSmallK (ctx : RingCtx) (rdK : ConcreteRingData) (k : ℕ) :
    SafePair ctx (bpAxisSmallK ctx rdK k) := by
  unfold bpAxisSmallK; split_ifs
  · exact safePair_bpZeroK ctx
  · exact safePair_bpOneK ctx
  · exact safePair_bpPolyK ctx _
  · exact safePair_bpPolyK ctx _
  · exact safePair_bpPolyK ctx _

lemma safePair_bpAxisRowBaseK (ctx : RingCtx) (rdK : ConcreteRingData) (idx ks : ℕ) :
    SafePair ctx (bpAxisRowBaseK ctx rdK idx ks) := by
  unfold bpAxisRowBaseK; split_ifs
  · exact safePair_bpPolyK ctx _
  · exact safePair_bpPolyK ctx _
  · exact safePair_bpOneK ctx
  · exact safePair_bpOneK ctx
  · exact ⟨rMulSafe_bounds _ _ _ _, rMulSafe_bounds _ _ _ _⟩

lemma safePair_bpSignedRowBaseK (ctx : RingCtx) (rdK : ConcreteRingData) (idx : ℕ)
    (pos : Bool) (ks : ℕ) : SafePair ctx (bpSignedRowBaseK ctx rdK idx pos ks) := by
  unfold bpSignedRowBaseK; split_ifs
  · exact safePair_bpAxisRowBaseK ctx rdK idx ks
  · exact safePair_bpNegK (safePair_bpAxisRowBaseK ctx rdK idx (4 - ks))

lemma safePair_bpRowStepK (ctx : RingCtx) (rdK : ConcreteRingData)
    (axisTbl rowTbl : List (BddPair RingElem)) (Kmax idx : ℕ) (pos isNeg : Bool) (d : ℕ) :
    SafePair ctx (bpRowStepK ctx rdK axisTbl rowTbl Kmax idx pos isNeg d) := by
  unfold bpRowStepK
  by_cases h2 : d ≤ 2
  · rw [if_pos h2]; exact safePair_bpSignedRowBaseK ctx rdK idx pos _
  · rw [if_neg h2]
    by_cases hn : (!isNeg) = true
    · rw [if_pos hn]; exact safePair_bpPairStepK ctx _ _ _ _ _ _ _
    · rw [if_neg hn]; exact safePair_bpPairStepK ctx _ _ _ _ _ _ _

theorem P_bpAxisTableK {I : Type} {X : I → Tree} {ctx : I → RingCtx} {rdK : I → ConcreteRingData}
    {Kmax : I → ℕ} (hc : P X ctx) (hrd : P X rdK) (hK : P X Kmax) (hKs : BinaryPT.Small X Kmax) :
    P X (fun i => bpAxisTableK (ctx i) (rdK i) (Kmax i)) := by
  unfold bpAxisTableK
  refine (hK.nadd (P.const X 1)).loop hKs.succ (fun i j => bpAxisTableKLoop (ctx i) (rdK i) j) ?_
    (P.nil (A := fun _ => BddPair RingElem)) ?_
  · have hw_item : BinaryPT.Small X (fun i =>
        2 * ((ctx i).2.length * ((modSafe (ctx i).1).size + 2) + 1) + 2) :=
      ((BinaryPT.Small.const X 2).mul
          ((hc.snd.length_small.mul ((P_modSafe hc.fst).bitSize.add (BinaryPT.Small.const X 2))).succ)).add
        (BinaryPT.Small.const X 2)
    have hw_all : BinaryPT.Small X (fun i =>
        (Kmax i + 1) * (2 * ((ctx i).2.length * ((modSafe (ctx i).1).size + 2) + 1) + 2) + 2) :=
      (hKs.succ.mul hw_item).add (BinaryPT.Small.const X 2)
    obtain ⟨k, hk⟩ := hw_all
    refine ⟨k, fun i j hj => ?_⟩
    have hloop_w : ∀ n, (bpAxisTableKLoop (ctx i) (rdK i) n).length = n ∧
        ∀ p ∈ bpAxisTableKLoop (ctx i) (rdK i) n, SafePair (ctx i) p := by
      intro n; induction n with
      | zero => simp [bpAxisTableKLoop]
      | succ n ihn =>
        have heq : bpAxisTableKLoop (ctx i) (rdK i) (n + 1) =
            bpAxisTableKLoop (ctx i) (rdK i) n ++ [bpAxisStepK (ctx i) (rdK i) (bpAxisTableKLoop (ctx i) (rdK i) n) n] := by
          conv_lhs => unfold bpAxisTableKLoop
          rw [listSnoc_eq_append]
        rw [heq]
        refine ⟨by simp [ihn.1], fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact ihn.2 p hp
        · simp only [List.mem_singleton] at hp; subst hp
          unfold bpAxisStepK; split_ifs
          · exact safePair_bpAxisSmallK _ _ _
          · exact safePair_bpPairStepK _ _ _ _ _ _ _ _
    obtain ⟨hl, hsp⟩ := hloop_w j
    have hlist := width_encode_list_le (bpAxisTableKLoop (ctx i) (rdK i) j)
      (fun p hp => safePair_width_le (hsp p hp))
    rw [hl] at hlist
    have hmul : j * (2 * ((ctx i).2.length * ((modSafe (ctx i).1).size + 2) + 1) + 1 + 1) + 1 ≤
        (Kmax i + 1) * (2 * ((ctx i).2.length * ((modSafe (ctx i).1).size + 2) + 1) + 2) + 2 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hj) (by omega)
    exact (hlist.trans hmul).trans (hk i)
  · intro J Y σ hσ j _ hj hv
    have hc' := hc.pull hσ
    have hrd' := hrd.pull hσ
    have hd1 := P_bpOneK hc'
    have hi := (hj.ndiv (P.const Y 2)).nadd (P.const Y 1)
    have hjj := hj.nsub hi
    have hrec := P_bpPairStepK hc'
      (hv.listGetD (hi.nsub hjj) hd1)
      (hv.listGetD hi hd1) (hv.listGetD (hi.nadd (P.const Y 1)) hd1) (hv.listGetD (hi.nsub (P.const Y 1)) hd1)
      (hv.listGetD hjj hd1) (hv.listGetD (hjj.nadd (P.const Y 1)) hd1) (hv.listGetD (hjj.nsub (P.const Y 1)) hd1)
    have hstep := (hj.nle (P.const Y 4)).ite (P_bpAxisSmallK hc' hrd' hj) hrec
    exact (P_listSnoc hv hstep).congr fun t => rfl

theorem P_bpSignedRowBaseK {I : Type} {X : I → Tree} {ctx : I → RingCtx} {rdK : I → ConcreteRingData}
    {idx : I → ℕ} {pos : I → Bool} {kShift : I → ℕ}
    (hc : P X ctx) (hrd : P X rdK) (hidx : P X idx) (hpos : P X pos) (hk : P X kShift) :
    P X (fun i => bpSignedRowBaseK (ctx i) (rdK i) (idx i) (pos i) (kShift i)) := by
  have hbase : ∀ (ks : I → ℕ), P X ks → P X (fun i => bpAxisRowBaseK (ctx i) (rdK i) (idx i) (ks i)) := by
    intro ks hks
    have ha := hrd.fst
    have hr := hrd.snd.fst
    have hz := P_rZero hc.snd.length hc.snd.length_small
    have hxi := hrd.snd.snd.snd.fst.listGetD hidx hz
    have hyi := hrd.snd.snd.snd.snd.listGetD hidx hz
    have hmS := P_modSafe hc.fst
    have h0 := P_bpPolyK hc (P_rMulSafe hc.fst hc.snd ha
      (P.rSub hmS (P.rSub hmS (P_rNeg hmS hyi) (P_rMulSafe hc.fst hc.snd hr hxi)) ha))
    have h1 := P_bpPolyK hc (P_rNeg hmS hxi)
    have h2 := P_bpOneK hc
    have h4 := (P_rMulSafe hc.fst hc.snd hxi hxi).pair (P_rMulSafe hc.fst hc.snd ha hyi)
    exact (hks.eq (P.const X 0)).ite h0
      ((hks.eq (P.const X 1)).ite h1
        ((hks.eq (P.const X 2)).ite h2
          ((hks.eq (P.const X 3)).ite h2 h4)))
  exact (hpos.eq (P.const X true)).ite (hbase kShift hk)
    (P_bpNegK hc (hbase (fun i => 4 - kShift i) ((P.const X 4).nsub hk)))

theorem P_bpRowStepK {I : Type} {X : I → Tree} {ctx : I → RingCtx} {rdK : I → ConcreteRingData}
    {axisTbl rowTbl : I → List (BddPair RingElem)} {Kmax idx d : I → ℕ} {pos isNeg : I → Bool}
    (hc : P X ctx) (hrd : P X rdK) (hax : P X axisTbl) (hrow : P X rowTbl)
    (hK : P X Kmax) (hidx : P X idx) (hpos : P X pos) (hisNeg : P X isNeg) (hd : P X d) :
    P X (fun i => bpRowStepK (ctx i) (rdK i) (axisTbl i) (rowTbl i) (Kmax i) (idx i) (pos i) (isNeg i) (d i)) := by
  have hd1 := P_bpOneK hc
  have hks := (hisNeg.eq (P.const X true)).ite ((P.const X 2).nsub hd) ((P.const X 2).nadd hd)
  have hbase := P_bpSignedRowBaseK hc hrd hidx hpos hks
  have ha := hd.ndiv (P.const X 2)
  have hb := hd.nsub ha
  have hmod2 := hd.nmod (P.const X 2)
  have hdiffP := (hmod2.eq (P.const X 0)).ite (P.const X 2) (P.const X 1)
  have hposBranch := P_bpPairStepK hc
    (P_bpSignedRowBaseK hc hrd hidx hpos hdiffP)
    (hrow.listGetD (hK.nadd ha) hd1)
    (hrow.listGetD ((hK.nadd ha).nadd (P.const X 1)) hd1)
    (hrow.listGetD ((hK.nadd ha).nsub (P.const X 1)) hd1)
    (hax.listGetD hb hd1)
    (hax.listGetD (hb.nadd (P.const X 1)) hd1)
    (hax.listGetD (hb.nsub (P.const X 1)) hd1)
  have hdiffN := (P.const X 2).nadd hmod2
  have hnegBranch := P_bpPairStepK hc
    (P_bpSignedRowBaseK hc hrd hidx hpos hdiffN)
    (hrow.listGetD (hK.nsub ha) hd1)
    (hrow.listGetD ((hK.nadd (P.const X 1)).nsub ha) hd1)
    (hrow.listGetD ((hK.nsub (P.const X 1)).nsub ha) hd1)
    (P_bpNegK hc (hax.listGetD hb hd1))
    (P_bpNegK hc (hax.listGetD (hb.nsub (P.const X 1)) hd1))
    (P_bpNegK hc (hax.listGetD (hb.nadd (P.const X 1)) hd1))
  exact ((hd.nle (P.const X 2)).ite hbase
    ((hisNeg.eq (P.const X false)).ite hposBranch hnegBranch)).congr fun i => by
      unfold bpRowStepK; cases isNeg i <;> simp

theorem P_bpRowTableK {I : Type} {X : I → Tree} {ctx : I → RingCtx} {rdK : I → ConcreteRingData}
    {axisTbl : I → List (BddPair RingElem)} {Kmax idx : I → ℕ} {pos : I → Bool}
    (hc : P X ctx) (hrd : P X rdK) (hax : P X axisTbl)
    (hK : P X Kmax) (hKs : BinaryPT.Small X Kmax) (hidx : P X idx) (hpos : P X pos) :
    P X (fun i => bpRowTableK (ctx i) (rdK i) (axisTbl i) (Kmax i) (idx i) (pos i)) := by
  unfold bpRowTableK
  refine (hK.nadd (P.const X 1)).loop hKs.succ
    (fun i j => bpRowTableKLoop (ctx i) (rdK i) (axisTbl i) (Kmax i) (idx i) (pos i) j) ?_
    (P_listReplicate (((P.const X 2).nmul hK).nadd (P.const X 1))
      (((BinaryPT.Small.const X 2).mul hKs).succ) (P_bpOneK hc)) ?_
  · have hw_item : BinaryPT.Small X (fun i =>
        2 * ((ctx i).2.length * ((modSafe (ctx i).1).size + 2) + 1) + 2) :=
      ((BinaryPT.Small.const X 2).mul
          ((hc.snd.length_small.mul ((P_modSafe hc.fst).bitSize.add (BinaryPT.Small.const X 2))).succ)).add
        (BinaryPT.Small.const X 2)
    have hw_all : BinaryPT.Small X (fun i =>
        (2 * Kmax i + 1) * (2 * ((ctx i).2.length * ((modSafe (ctx i).1).size + 2) + 1) + 2) + 2) :=
      (((BinaryPT.Small.const X 2).mul hKs).succ.mul hw_item).add (BinaryPT.Small.const X 2)
    obtain ⟨k, hk⟩ := hw_all
    refine ⟨k, fun i j _ => ?_⟩
    have hloop_sp : ∀ n,
        (bpRowTableKLoop (ctx i) (rdK i) (axisTbl i) (Kmax i) (idx i) (pos i) n).length = 2 * Kmax i + 1 ∧
        ∀ p ∈ bpRowTableKLoop (ctx i) (rdK i) (axisTbl i) (Kmax i) (idx i) (pos i) n, SafePair (ctx i) p := by
      intro n; induction n with
      | zero =>
        refine ⟨by simp [bpRowTableKLoop], fun p hp => ?_⟩
        simp only [bpRowTableKLoop, List.mem_replicate] at hp
        rw [hp.2]; exact safePair_bpOneK _
      | succ n ihn =>
        unfold bpRowTableKLoop
        refine ⟨by simp [listSet_length, ihn.1], fun p hp => ?_⟩
        rcases listSet_mem hp with rfl | hp1
        · exact safePair_bpRowStepK _ _ _ _ _ _ _ _ _
        · rcases listSet_mem hp1 with rfl | hp2
          · exact safePair_bpRowStepK _ _ _ _ _ _ _ _ _
          · exact ihn.2 p hp2
    obtain ⟨hl, hsp⟩ := hloop_sp j
    have hlist := width_encode_list_le _ (fun p hp => safePair_width_le (hsp p hp))
    rw [hl] at hlist
    have hk' := hk i
    dsimp only at hk'
    have h112 : 2 * ((ctx i).2.length * ((modSafe (ctx i).1).size + 2) + 1) + 1 + 1 =
        2 * ((ctx i).2.length * ((modSafe (ctx i).1).size + 2) + 1) + 2 := by omega
    rw [h112] at hlist
    exact (hlist.trans (by omega)).trans hk'
  · intro J Y σ hσ j _ hj hv
    have hc' := hc.pull hσ
    have hrd' := hrd.pull hσ
    have hax' := hax.pull hσ
    have hK' := hK.pull hσ
    have hidx' := hidx.pull hσ
    have hpos' := hpos.pull hσ
    have hvPos := P_bpRowStepK hc' hrd' hax' hv hK' hidx' hpos' (P.const Y false) hj
    have htbl1 := P_listSet hv (hK'.nadd hj) hvPos
    have hvNeg := P_bpRowStepK hc' hrd' hax' htbl1 hK' hidx' hpos' (P.const Y true) hj
    exact P_listSet htbl1 (hK'.nsub hj) hvNeg

theorem P_bpCrossK {I : Type} {X : I → Tree} {ctx : I → RingCtx} {rdK : I → ConcreteRingData}
    {idx₁ idx₂ : I → ℕ} {p₁ p₂ : I → Bool}
    (hc : P X ctx) (hrd : P X rdK) (hi1 : P X idx₁) (hi2 : P X idx₂)
    (hp1 : P X p₁) (hp2 : P X p₂) :
    P X (fun i => bpCrossK (ctx i) (rdK i) (idx₁ i) (idx₂ i) (p₁ i) (p₂ i)) := by
  have hz := P_rZero hc.snd.length hc.snd.length_small
  have hxi := hrd.snd.snd.snd.fst.listGetD hi1 hz
  have hxj := hrd.snd.snd.snd.fst.listGetD hi2 hz
  have hmS := P_modSafe hc.fst
  have ht := (hp2.eq (P.const X true)).ite (P_bpPolyK hc (P.rSub hmS hxj hxi)) (P_bpOneK hc)
  have hf := (hp2.eq (P.const X true)).ite (P_bpNegK hc (P_bpOneK hc)) (P_bpPolyK hc (P.rSub hmS hxi hxj))
  exact (hp1.eq (P.const X true)).ite ht hf

theorem P_getRowK {I : Type} {X : I → Tree} {ctx : I → RingCtx}
    {rowTbls : I → List (List (BddPair RingElem) × List (BddPair RingElem))}
    {idx : I → ℕ} {pos : I → Bool} {rk : I → ℕ}
    (hc : P X ctx) (hr : P X rowTbls) (hidx : P X idx) (hpos : P X pos) (hrk : P X rk) :
    P X (fun i => getRowK (ctx i) (rowTbls i) (idx i) (pos i) (rk i)) := by
  have hemp : P X (fun _ => (([] : List (BddPair RingElem)), ([] : List (BddPair RingElem)))) :=
    (P.nil (A := fun _ => BddPair RingElem)).pair (P.nil (A := fun _ => BddPair RingElem))
  have hpair := hr.listGetD hidx hemp
  have hlst := (hpos.eq (P.const X true)).ite hpair.snd hpair.fst
  exact hlst.listGetD hrk (P_bpOneK hc)

theorem P_bpPairFromTablesK {I : Type} {X : I → Tree} {ctx : I → RingCtx} {rdK : I → ConcreteRingData}
    {axisTbl : I → List (BddPair RingElem)}
    {rowTbls : I → List (List (BddPair RingElem) × List (BddPair RingElem))}
    {m idx₁ idx₂ kIdx : I → ℕ} {p₁ p₂ : I → Bool}
    (hc : P X ctx) (hrd : P X rdK) (hax : P X axisTbl) (hr : P X rowTbls)
    (hm : P X m) (hi1 : P X idx₁) (hi2 : P X idx₂) (hp1 : P X p₁) (hp2 : P X p₂) (hk : P X kIdx) :
    P X (fun i => bpPairFromTablesK (ctx i) (rdK i) (axisTbl i) (rowTbls i)
      (m i) (idx₁ i) (idx₂ i) (p₁ i) (p₂ i) (kIdx i)) := by
  have hd1 := P_bpOneK hc
  have haBase := ((hk.ndiv (P.const X 2)).nadd hm).nadd (P.const X 4)
  have hl := hk.nmod (P.const X 2)
  exact P_bpWardStepK hc
    (P_bpCrossK hc hrd hi1 hi2 hp1 hp2)
    (hax.listGetD (hl.nadd (P.const X 1)) hd1)
    hd1
    (P_getRowK hc hr hi2 hp2 ((haBase.nadd (P.const X 1)).nadd hl))
    (P_getRowK hc hr hi2 hp2 (haBase.nsub (P.const X 1)))
    (P_getRowK hc hr hi1 hp1 (haBase.nadd hl))
    (P_getRowK hc hr hi1 hp1 haBase)
    (P_getRowK hc hr hi1 hp1 ((haBase.nadd (P.const X 1)).nadd hl))
    (P_bpNegK hc (P_getRowK hc hr hi1 hp1 (haBase.nsub (P.const X 1))))
    (P_getRowK hc hr hi2 hp2 (haBase.nadd hl))
    (P_getRowK hc hr hi2 hp2 haBase)

theorem P_mEffK {I : Type} {X : I → Tree} {inp : I → MemoKInput} (hi : P X inp) :
    P X (fun i => mEffK (inp i)) ∧ BinaryPT.Small X (fun i => mEffK (inp i)) := by
  have hrow0 := hi.snd.snd.snd.listGetD (P.const X 0) (P.nil (A := fun _ => Bool × Bool))
  have hm := hi.snd.fst
  have hlen := hrow0.length
  refine ⟨((hm.nle hlen).ite hm hlen).congr fun i => by unfold mEffK; split_ifs <;> omega, ?_⟩
  exact hrow0.length_small.mono fun i => Nat.min_le_right _ _

theorem P_memoKInitFn : P (fun inp : MemoKInput => encode inp) memoKInitFn := by
  have hi : P (fun inp : MemoKInput => encode inp) (fun inp => inp) := P_self
  have hc := hi.fst
  have hrd := hi.snd.snd.fst
  obtain ⟨hm, hms⟩ := P_mEffK hi
  have hK := ((P.const _ 2).nmul hm).nadd (P.const _ 7)
  have hKs : BinaryPT.Small (fun inp : MemoKInput => encode inp) (fun inp => 2 * mEffK inp + 7) :=
    ((BinaryPT.Small.const _ 2).mul hms).add (BinaryPT.Small.const _ 7)
  have hax := P_bpAxisTableK hc hrd hK hKs
  have hrows : P (fun inp : MemoKInput => encode inp) (fun inp =>
      List.ofFn fun (i : Fin (mEffK inp + 1)) =>
        (bpRowTableK inp.1 inp.2.2.1 (bpAxisTableK inp.1 inp.2.2.1 (2 * mEffK inp + 7))
            (2 * mEffK inp + 7) i.val false,
         bpRowTableK inp.1 inp.2.2.1 (bpAxisTableK inp.1 inp.2.2.1 (2 * mEffK inp + 7))
            (2 * mEffK inp + 7) i.val true)) := by
    refine (hm.nadd (P.const _ 1)).ofFn hms.succ ?_
    intro J Y σ hσ k hk
    exact (P_bpRowTableK (hc.pull hσ) (hrd.pull hσ) (hax.pull hσ) (hK.pull hσ) (hKs.pull hσ)
        hk.finVal (P.const Y false)).pair
      (P_bpRowTableK (hc.pull hσ) (hrd.pull hσ) (hax.pull hσ) (hK.pull hσ) (hKs.pull hσ)
        hk.finVal (P.const Y true))
  exact hi.pair (hax.pair (hrows.pair ((P.const _ 0).pair (P.nil (A := fun _ => List (BddPair RingElem))))))

theorem P_memoKCondFn : P (fun st : MemoKState => encode st) memoKCondFn := by
  have hs : P (fun st : MemoKState => encode st) (fun st => st) := P_self
  exact hs.snd.snd.snd.fst.nlt hs.fst.snd.snd.snd.length

theorem P_memoKStepFn : P (fun st : MemoKState => encode st) memoKStepFn := by
  have hs : P (fun st : MemoKState => encode st) (fun st => st) := P_self
  have hi := hs.fst
  have hc := hi.fst
  have hrd := hi.snd.snd.fst
  have hnz := hi.snd.snd.snd
  have hax := hs.snd.fst
  have hrt := hs.snd.snd.fst
  have hcode := hs.snd.snd.snd.fst
  have hdp := hs.snd.snd.snd.snd
  obtain ⟨hm, hms⟩ := P_mEffK hi
  have hkSpan := ((P.const _ 2).nmul hm).nadd (P.const _ 13)
  have hkSpanS : BinaryPT.Small (fun st : MemoKState => encode st) (fun st => 2 * mEffK st.1 + 13) :=
    ((BinaryPT.Small.const _ 2).mul hms).add (BinaryPT.Small.const _ 13)
  have hrow : P (fun st : MemoKState => encode st) (fun st =>
      memoKRowFn st.1.1 st.1.2.2.1 st.2.1 st.2.2.1 st.1.2.2.2 st.2.2.2.2 (mEffK st.1) st.2.2.2.1) := by
    refine hkSpan.ofFn hkSpanS ?_
    intro J Y σ hσ kFin hkFin
    have hc' := hc.pull hσ
    have hrd' := hrd.pull hσ
    have hnz' := hnz.pull hσ
    have hax' := hax.pull hσ
    have hrt' := hrt.pull hσ
    have hcode' := hcode.pull hσ
    have hdp' := hdp.pull hσ
    have hm' := hm.pull hσ
    have hk := hkFin.finVal
    have hd1 := P_bpOneK hc'
    have hkBase := ((P.const Y 2).nmul hm').nadd (P.const Y 6)
    have hKmax := ((P.const Y 2).nmul hm').nadd (P.const Y 7)
    have hsp := P_splitCodeFirstTwoCode hcode'
    have hf1 := P_firstNonzeroCode hcode'
    have hmin : ∀ (a b : J → ℕ), P Y a → P Y b → P Y (fun t => min (a t) (b t)) := fun a b ha hb =>
      ((ha.nle hb).ite ha hb).congr fun t => by split_ifs <;> omega
    -- Case `!sp.1`
    have haxBranch := (hkBase.nle hk).ite
      (hax'.listGetD (hk.nsub hkBase) hd1)
      (P_bpNegK hc' (hax'.listGetD (hkBase.nsub hk) hd1))
    have hidx1f := hmin _ _ (hf1.snd.fst.nadd (P.const Y 1)) hm'
    have hrowBranch := P_getRowK hc' hrt' hidx1f hf1.snd.snd.fst (hk.nadd (P.const Y 1))
    have hnoSp := (hf1.fst.eq (P.const Y false)).ite haxBranch hrowBranch
    -- Case `sp.1`
    have hi1 := hmin _ _ (hsp.snd.fst.nadd (P.const Y 1)) hm'
    have hp1 := hsp.snd.snd.fst
    have hi2 := hmin _ _ (hsp.snd.snd.snd.fst.nadd (P.const Y 1)) hm'
    have hp2 := hsp.snd.snd.snd.snd.fst
    have hc1 := hsp.snd.snd.snd.snd.snd.fst
    have hc2 := hsp.snd.snd.snd.snd.snd.snd.fst
    have hc12 := hsp.snd.snd.snd.snd.snd.snd.snd
    have hf12 := P_firstNonzeroCode hc12
    have hpairBr := P_bpPairFromTablesK hc' hrd' hax' hrt' hm' hi1 hi2 hp1 hp2 hk
    have hnzRow := hnz'.listGetD hc12 (P.nil (A := fun _ => Bool × Bool))
    have htBit := (hnzRow.listGetD hk ((P.const Y false).pair (P.const Y false))).fst
    have htNat := (htBit.eq (P.const Y true)).ite (P.const Y 1) (P.const Y 2)
    have hkSub := hk.nsub htNat
    have getCellP : ∀ (cc ki : J → ℕ), P Y cc → P Y ki →
        P Y (fun t => ((σ t).2.2.2.2.getD (cc t) []).getD (ki t) (bpOneK (σ t).1.1)) :=
      fun cc ki hcc hki =>
        (hdp'.listGetD hcc (P.nil (A := fun _ => BddPair RingElem))).listGetD hki hd1
    have hward := P_bpWardStepK hc'
      (P_bpCrossK hc' hrd' hi1 hi2 hp1 hp2)
      (hax'.listGetD htNat hd1)
      (P_bpNegK hc' (getCellP _ _ hc12 hkSub))
      (P_getRowK hc' hrt' hi2 hp2 (hKmax.nadd htNat))
      (getCellP _ _ hc1 hkSub)
      (getCellP _ _ hc2 hk)
      (P_getRowK hc' hrt' hi1 hp1 hKmax)
      (P_getRowK hc' hrt' hi1 hp1 (hKmax.nadd htNat))
      (P_bpNegK hc' (getCellP _ _ hc2 hkSub))
      (getCellP _ _ hc1 hk)
      (P_getRowK hc' hrt' hi2 hp2 hKmax)
    have hspBr := (hf12.fst.eq (P.const Y false)).ite hpairBr hward
    exact ((hsp.fst.eq (P.const Y false)).ite hnoSp hspBr).congr fun t => by
      dsimp only
      cases (splitCodeFirstTwoCode (σ t).2.2.2.1).1 <;> simp
  exact hi.pair (hax.pair (hrt.pair ((hcode.nadd (P.const _ 1)).pair (P_listSnoc hdp hrow))))

lemma foldl_range_eq_loop {α : Type*} (f : α → ℕ → α) (init : α) (n : ℕ) :
    (List.range n).foldl f init =
      Nat.rec init (fun k acc => f acc k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]; rfl

theorem P_memoKFinFn : P (fun st : MemoKState => encode st) memoKFinFn := by
  have hs : P (fun st : MemoKState => encode st) (fun st => st) := P_self
  have hi := hs.fst
  have hc := hi.fst
  have hnz := hi.snd.snd.snd
  have hdp := hs.snd.snd.snd.snd
  obtain ⟨hm, _⟩ := P_mEffK hi
  have hinit := P_rOne (P_modSafe hc.fst) hc.snd.length hc.snd.length_small
  let outerStep : MemoKState → RingElem → ℕ → RingElem := fun st acc code =>
    memoKFinRowProd st.1.1 (mEffK st.1) (st.1.2.2.2.getD code []) (st.2.2.2.2.getD code []) acc
  let outerLoop : MemoKState → ℕ → RingElem := fun st n =>
    (List.range n).foldl (outerStep st) (rOne (modSafe st.1.1.1) st.1.1.2.length)
  have hrow_step_P : ∀ {J : Type} {Y : J → Tree} {σ : J → MemoKState} (_hσ : BinaryPT.Sub (fun st : MemoKState => encode st) Y σ)
      {acc : J → RingElem} {code : J → ℕ} (hacc : P Y acc) (hcode : P Y code),
      P Y (fun t => outerStep (σ t) (acc t) (code t)) := by
    intro J Y σ hσ acc code hacc hcode
    have hc' := hc.pull hσ
    have hnz' := hnz.pull hσ
    have hdp' := hdp.pull hσ
    have hm' := hm.pull hσ
    have hnzRow := hnz'.listGetD hcode (P.nil (A := fun _ => Bool × Bool))
    have hdpRow := hdp'.listGetD hcode (P.nil (A := fun _ => BddPair RingElem))
    let innerLoop : J → ℕ → RingElem := fun t n =>
      (List.range n).foldl (fun a j =>
        let kIdx := 2 * mEffK (σ t).1 + j
        let p := ((σ t).2.2.2.2.getD (code t) []).getD kIdx (bpOneK (σ t).1.1)
        let pBit := (((σ t).1.2.2.2.getD (code t) []).getD kIdx (false, false)).2
        let factor := if pBit then rMulSafe (σ t).1.1.1 (σ t).1.1.2 p.1 p.2 else p.1
        rMulSafe (σ t).1.1.1 (σ t).1.1.2 a factor) (acc t)
    refine ((P.const Y 13).loop (BinaryPT.Small.const Y 13) innerLoop ?_ hacc ?_).congr fun t => rfl
    · have hacc_sm : BinaryPT.Small Y (fun t => (encode (acc t)).width) := hacc.width
      have hw : BinaryPT.Small Y (fun t =>
          max (encode (acc t)).width ((σ t).1.1.2.length * ((modSafe (σ t).1.1.1).size + 2) + 1) + 1) :=
        ((hacc_sm.add ((hc'.snd.length_small.mul
          ((P_modSafe hc'.fst).bitSize.add (BinaryPT.Small.const Y 2))).succ)).succ).mono fun t => by
          omega
      obtain ⟨k, hk⟩ := hw
      refine ⟨k, fun t j _ => ?_⟩
      cases j with
      | zero =>
        simp only [innerLoop, List.range_zero, List.foldl_nil]
        exact (le_max_left _ _).trans ((Nat.le_succ _).trans (hk t))
      | succ j' =>
        simp only [innerLoop, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine (width_encode_ringElem_le (ctx := (modSafe (σ t).1.1.1, (σ t).1.1.2))
          (rMulSafe_bounds (σ t).1.1.1 (σ t).1.1.2 _ _)).trans ?_
        unfold elemWidthBound
        have hkt := hk t
        dsimp only at hkt ⊢
        omega
    · intro L Z τ hτ j _ hj hv
      have hc'' := hc'.pull hτ
      have hkIdx := ((P.const Z 2).nmul (hm'.pull hτ)).nadd hj
      have hp := (hdpRow.pull hτ).listGetD hkIdx (P_bpOneK hc'')
      have hpBit := ((hnzRow.pull hτ).listGetD hkIdx ((P.const Z false).pair (P.const Z false))).snd
      have hfac := (hpBit.eq (P.const Z true)).ite
        (P_rMulSafe hc''.fst hc''.snd hp.fst hp.snd) hp.fst
      exact (P_rMulSafe hc''.fst hc''.snd hv hfac).congr fun u => by
        simp only [innerLoop, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine (hnz.length.loop hnz.length_small outerLoop ?_ hinit ?_).congr fun st => rfl
  · have hw : BinaryPT.Small (fun st : MemoKState => encode st) (fun st =>
        st.1.1.2.length * ((modSafe st.1.1.1).size + 2) + 2) :=
      ((hc.snd.length_small.mul ((P_modSafe hc.fst).bitSize.add (BinaryPT.Small.const _ 2))).add
        (BinaryPT.Small.const _ 2))
    obtain ⟨k, hk⟩ := hw
    refine ⟨k, fun st j _ => ?_⟩
    have hinv_b : ∀ n, (outerLoop st n).length = st.1.1.2.length ∧
        ∀ x ∈ outerLoop st n, x < modSafe st.1.1.1 := by
      intro n; induction n with
      | zero =>
        exact rOne_valid (ctx := (modSafe st.1.1.1, st.1.1.2)) (modSafe_pos st.1.1.1)
      | succ n ihn =>
        have hstep : outerLoop st (n + 1) = outerStep st (outerLoop st n) n := by
          simp only [outerLoop, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hstep]
        have h13 : ∀ k (init : RingElem),
            (init.length = st.1.1.2.length ∧ ∀ x ∈ init, x < modSafe st.1.1.1) →
            ((List.range k).foldl (fun acc j =>
              let kIdx := 2 * mEffK st.1 + j
              let p := (st.2.2.2.2.getD n []).getD kIdx (bpOneK st.1.1)
              let pBit := ((st.1.2.2.2.getD n []).getD kIdx (false, false)).2
              let factor := if pBit then rMulSafe st.1.1.1 st.1.1.2 p.1 p.2 else p.1
              rMulSafe st.1.1.1 st.1.1.2 acc factor) init).length = st.1.1.2.length ∧
            ∀ x ∈ (List.range k).foldl (fun acc j =>
              let kIdx := 2 * mEffK st.1 + j
              let p := (st.2.2.2.2.getD n []).getD kIdx (bpOneK st.1.1)
              let pBit := ((st.1.2.2.2.getD n []).getD kIdx (false, false)).2
              let factor := if pBit then rMulSafe st.1.1.1 st.1.1.2 p.1 p.2 else p.1
              rMulSafe st.1.1.1 st.1.1.2 acc factor) init, x < modSafe st.1.1.1 := by
          intro k; induction k with
          | zero => intro init hi; exact hi
          | succ k ihk =>
            intro init hi
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact rMulSafe_bounds _ _ _ _
        exact h13 13 _ ihn
    have hw1 := width_encode_ringElem_le (ctx := (modSafe st.1.1.1, st.1.1.2)) (hinv_b j)
    unfold elemWidthBound at hw1
    have hk' := hk st
    dsimp only at hw1 hk'
    exact (hw1.trans (by omega)).trans hk'
  · intro J Y σ hσ j _ hj hv
    exact (hrow_step_P hσ hv hj).congr fun t => by
      simp only [outerLoop, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ### Bit-Width Bounds on `MemoKState` Along the `3^m` Iterations -/

lemma bpAxisTableK_safe (ctx : RingCtx) (rdK : ConcreteRingData) (Kmax : ℕ) :
    (bpAxisTableK ctx rdK Kmax).length = Kmax + 1 ∧
    ∀ p ∈ bpAxisTableK ctx rdK Kmax, SafePair ctx p := by
  have hloop : ∀ k, (bpAxisTableKLoop ctx rdK k).length = k ∧
      ∀ p ∈ bpAxisTableKLoop ctx rdK k, SafePair ctx p := by
    intro k; induction k with
    | zero => simp [bpAxisTableKLoop]
    | succ k ihk =>
      have heq : bpAxisTableKLoop ctx rdK (k + 1) =
          bpAxisTableKLoop ctx rdK k ++ [bpAxisStepK ctx rdK (bpAxisTableKLoop ctx rdK k) k] := by
        conv_lhs => unfold bpAxisTableKLoop
        rw [listSnoc_eq_append]
      rw [heq]
      refine ⟨by simp [ihk.1], fun p hp => ?_⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact ihk.2 p hp
      · simp only [List.mem_singleton] at hp; subst hp
        unfold bpAxisStepK; split_ifs
        · exact safePair_bpAxisSmallK _ _ _
        · exact safePair_bpPairStepK _ _ _ _ _ _ _ _
  exact hloop (Kmax + 1)

lemma bpRowTableK_safe (ctx : RingCtx) (rdK : ConcreteRingData)
    (ax : List (BddPair RingElem)) (Kmax idx : ℕ) (pos : Bool) :
    (bpRowTableK ctx rdK ax Kmax idx pos).length = 2 * Kmax + 1 ∧
    ∀ p ∈ bpRowTableK ctx rdK ax Kmax idx pos, SafePair ctx p := by
  have hloop : ∀ k, (bpRowTableKLoop ctx rdK ax Kmax idx pos k).length = 2 * Kmax + 1 ∧
      ∀ p ∈ bpRowTableKLoop ctx rdK ax Kmax idx pos k, SafePair ctx p := by
    intro k; induction k with
    | zero =>
      refine ⟨by simp [bpRowTableKLoop], fun p hp => ?_⟩
      simp only [bpRowTableKLoop, List.mem_replicate] at hp
      rw [hp.2]; exact safePair_bpOneK ctx
    | succ k ihk =>
      unfold bpRowTableKLoop
      refine ⟨by simp [listSet_length, ihk.1], fun p hp => ?_⟩
      rcases listSet_mem hp with rfl | hp1
      · exact safePair_bpRowStepK _ _ _ _ _ _ _ _ _
      · rcases listSet_mem hp1 with rfl | hp2
        · exact safePair_bpRowStepK _ _ _ _ _ _ _ _ _
        · exact ihk.2 p hp2
  exact hloop (Kmax + 1)

lemma memoK_state_valid {ctx : RingCtx} {m : ℕ} {rdK : ConcreteRingData}
    {nzGrid : List (List (Bool × Bool))} (hnz : ValidNzGrid m nzGrid) :
    ∀ n ≤ 3 ^ m,
      let sn := memoKStepFn^[n] (memoKInitFn (ctx, m, rdK, nzGrid))
      sn.1 = (ctx, m, rdK, nzGrid) ∧
      sn.2.1.length = 2 * m + 8 ∧ (∀ p ∈ sn.2.1, SafePair ctx p) ∧
      sn.2.2.1.length = m + 1 ∧
      (∀ rp ∈ sn.2.2.1, rp.1.length = 4 * m + 15 ∧ (∀ p ∈ rp.1, SafePair ctx p) ∧
                         rp.2.length = 4 * m + 15 ∧ (∀ p ∈ rp.2, SafePair ctx p)) ∧
      sn.2.2.2.1 = n ∧ sn.2.2.2.2.length = n ∧
      (∀ row ∈ sn.2.2.2.2, row.length = 2 * m + 13 ∧ ∀ p ∈ row, SafePair ctx p) := by
  have hmeff : mEffK (ctx, m, rdK, nzGrid) = m := mEffK_eq hnz
  intro n hn
  induction n with
  | zero =>
    have hinit_eq : memoKInitFn (ctx, m, rdK, nzGrid) =
        ((ctx, m, rdK, nzGrid),
         bpAxisTableK ctx rdK (2 * m + 7),
         List.ofFn (fun i : Fin (m + 1) =>
           (bpRowTableK ctx rdK (bpAxisTableK ctx rdK (2 * m + 7)) (2 * m + 7) i.val false,
            bpRowTableK ctx rdK (bpAxisTableK ctx rdK (2 * m + 7)) (2 * m + 7) i.val true)),
         0, []) := by
      unfold memoKInitFn; dsimp only
      generalize mEffK (ctx, m, rdK, nzGrid) = mm at hmeff ⊢
      subst hmeff; rfl
    rw [Function.iterate_zero, id_eq, hinit_eq]
    dsimp only
    obtain ⟨haxL, haxS⟩ := bpAxisTableK_safe ctx rdK (2 * m + 7)
    refine ⟨rfl, haxL, haxS, List.length_ofFn, fun rp hrp => ?_,
      rfl, rfl, fun _ h => by simp at h⟩
    simp only [List.mem_ofFn] at hrp
    obtain ⟨idx, rfl⟩ := hrp
    dsimp only
    obtain ⟨hlf, hsf⟩ := bpRowTableK_safe ctx rdK (bpAxisTableK ctx rdK (2 * m + 7)) (2 * m + 7) idx.val false
    obtain ⟨hlt, hst⟩ := bpRowTableK_safe ctx rdK (bpAxisTableK ctx rdK (2 * m + 7)) (2 * m + 7) idx.val true
    exact ⟨by rw [hlf]; omega, hsf, by rw [hlt]; omega, hst⟩
  | succ n ihn =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ihn (by omega)
    rw [Function.iterate_succ_apply']
    generalize hsn_def : memoKStepFn^[n] (memoKInitFn (ctx, m, rdK, nzGrid)) = sn at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    have hstep_eq : memoKStepFn sn =
        ((ctx, m, rdK, nzGrid), sn.2.1, sn.2.2.1, n + 1,
         sn.2.2.2.2 ++ [memoKRowFn ctx rdK sn.2.1 sn.2.2.1 nzGrid sn.2.2.2.2 m n]) := by
      unfold memoKStepFn; dsimp only; rw [h1, h6, hmeff, listSnoc_eq_append]
    rw [hstep_eq]
    refine ⟨rfl, h2, h3, h4, h5, rfl, by simp [h7], fun row hrow => ?_⟩
    rcases List.mem_append.mp hrow with hrow | hrow
    · exact h8 row hrow
    · simp only [List.mem_singleton] at hrow; subst hrow
      refine ⟨by unfold memoKRowFn; rw [List.length_ofFn], fun p hp => ?_⟩
      simp only [memoKRowFn, List.mem_ofFn] at hp
      obtain ⟨kFin, rfl⟩ := hp
      have hax_get : ∀ idx, SafePair ctx (sn.2.1.getD idx (bpOneK ctx)) := fun idx => by
        by_cases h : idx < sn.2.1.length
        · rw [List.getD_eq_getElem _ _ h]; exact h3 _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; exact safePair_bpOneK ctx
      have hrt_get : ∀ idx pos rk, SafePair ctx (getRowK ctx sn.2.2.1 idx pos rk) := fun idx pos rk => by
        unfold getRowK
        by_cases h : idx < sn.2.2.1.length
        · rw [List.getD_eq_getElem _ _ h]
          have hmem := h5 _ (List.getElem_mem h)
          cases pos
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hrk : rk < (sn.2.2.1[idx]'h).1.length
            · rw [List.getD_eq_getElem _ _ hrk]; exact hmem.2.1 _ (List.getElem_mem hrk)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hrk)]; exact safePair_bpOneK ctx
          · simp only [↓reduceIte]
            by_cases hrk : rk < (sn.2.2.1[idx]'h).2.length
            · rw [List.getD_eq_getElem _ _ hrk]; exact hmem.2.2.2 _ (List.getElem_mem hrk)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hrk)]; exact safePair_bpOneK ctx
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
          cases pos <;> simp [safePair_bpOneK]
      have hward_sp : ∀ hd he hf a b c d u v w x,
          SafePair ctx (bpWardStepK ctx hd he hf a b c d u v w x) := fun _ _ _ _ _ _ _ _ _ _ _ =>
        ⟨rMulSafe_bounds _ _ _ _, rMulSafe_bounds _ _ _ _⟩
      have hpair_sp : ∀ i1 i2 p1 p2 ki,
          SafePair ctx (bpPairFromTablesK ctx rdK sn.2.1 sn.2.2.1 m i1 i2 p1 p2 ki) :=
        fun _ _ _ _ _ => hward_sp _ _ _ _ _ _ _ _ _ _ _
      split_ifs
      · exact hax_get _
      · exact safePair_bpNegK (hax_get _)
      · exact hrt_get _ _ _
      · exact hpair_sp _ _ _ _ _
      · exact hward_sp _ _ _ _ _ _ _ _ _ _ _
      · exact hward_sp _ _ _ _ _ _ _ _ _ _ _

lemma memoK_width_combine {m D w1 w2 w3 w4 w5 : ℕ}
    (hDR : 3 ≤ D)
    (hw1 : w1 ≤ D + (m + 1) + (2 * m + 8) * D + 3 ^ m * (6 * (2 * m + 13) + 2) + 10)
    (hw2 : w2 ≤ (2 * m + 8) * (3 * D + 1) + 1)
    (hw3 : w3 ≤ (m + 1) * (2 * ((4 * m + 15) * (3 * D + 1) + 1) + 2) + 1)
    (hw4 : w4 ≤ 3 ^ m + 1)
    (hw5 : w5 ≤ 3 ^ m * ((2 * m + 13) * (3 * D + 1) + 2) + 1) :
    w1 + (w2 + (w3 + (w4 + w5 + 1) + 1) + 1) + 1 ≤
      60 * (3 ^ (m + 1) * (2 * (m + 1) + 13) * D) := by
  have hm_pow : m + 1 ≤ 3 ^ m := by
    have haux : ∀ k : ℕ, k + 1 ≤ 3 ^ k := fun k => by
      induction k with
      | zero => simp
      | succ n ih => rw [pow_succ']; omega
    exact haux m
  have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  generalize hS : 2 * (m + 1) + 13 = S
  have hS15 : 15 ≤ S := by omega
  have hS_ge_m : 2 * m + 13 ≤ S := by omega
  have hS_ge_8 : 2 * m + 8 ≤ S := by omega
  have h4m_le : 4 * m + 15 ≤ 2 * S := by omega
  have hD4 : 3 * D + 1 ≤ 4 * D := by omega
  have hSD_ge : 45 ≤ S * D := Nat.mul_le_mul hS15 hDR
  have hD_le : D ≤ S * D := Nat.le_mul_of_pos_left _ (by omega)
  have hmD_le : (2 * m + 8) * D ≤ S * D := Nat.mul_le_mul_right _ hS_ge_8
  have h3S_le : 3 * S ≤ S * D := by
    have := Nat.mul_le_mul_left S hDR; rw [mul_comm] at this; exact this
  have hp1 : (4 * m + 15) * (3 * D + 1) ≤ 8 * (S * D) := by
    calc (4 * m + 15) * (3 * D + 1) ≤ (2 * S) * (4 * D) := Nat.mul_le_mul h4m_le hD4
      _ = 8 * (S * D) := by ring
  have hp2 : (2 * m + 13) * (3 * D + 1) ≤ 4 * (S * D) := by
    calc (2 * m + 13) * (3 * D + 1) ≤ S * (4 * D) := Nat.mul_le_mul hS_ge_m hD4
      _ = 4 * (S * D) := by ring
  have hp3 : (2 * m + 8) * (3 * D + 1) ≤ 4 * (S * D) := by
    calc (2 * m + 8) * (3 * D + 1) ≤ S * (4 * D) := Nat.mul_le_mul hS_ge_8 hD4
      _ = 4 * (S * D) := by ring
  have hrt1 : (m + 1) * (2 * ((4 * m + 15) * (3 * D + 1) + 1) + 2) ≤ 3 ^ m * (20 * (S * D)) :=
    (Nat.mul_le_mul_right _ hm_pow).trans (Nat.mul_le_mul_left _ (by omega))
  have hdp1 : 3 ^ m * ((2 * m + 13) * (3 * D + 1) + 2) ≤ 3 ^ m * (6 * (S * D)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hnz1 : 3 ^ m * (6 * (2 * m + 13) + 2) ≤ 3 ^ m * (4 * (S * D)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3m_le : 3 ^ m ≤ 3 ^ m * (S * D) := Nat.le_mul_of_pos_right _ (by omega)
  have hSD_le : S * D ≤ 3 ^ m * (S * D) := Nat.le_mul_of_pos_left _ h3m_pos
  have hrhs : 60 * (3 ^ (m + 1) * S * D) = 180 * (3 ^ m * (S * D)) := by rw [pow_succ']; ring
  have h1 : 3 ^ m * (20 * (S * D)) = 20 * (3 ^ m * (S * D)) := by ring
  have h2 : 3 ^ m * (6 * (S * D)) = 6 * (3 ^ m * (S * D)) := by ring
  have h3 : 3 ^ m * (4 * (S * D)) = 4 * (3 ^ m * (S * D)) := by ring
  rw [hrhs]; rw [h1] at hrt1; rw [h2] at hdp1; rw [h3] at hnz1
  omega

lemma memoK_state_width_bound {ctx : RingCtx} {m : ℕ} {rdK : ConcreteRingData}
    {nzGrid : List (List (Bool × Bool))}
    (hctx : ValidRingCtx ctx) (hrd : ValidRingData ctx m rdK) (hnz : ValidNzGrid m nzGrid)
    {j : ℕ} (hj : j ≤ 3 ^ m) :
    let st := memoKStepFn^[j] (memoKInitFn (ctx, m, rdK, nzGrid))
    (encode st).width ≤ 60 * (3 ^ (m + 1) * (2 * (m + 1) + 13) * D_ring ctx) := by
  have hM : 0 < ctx.1 := hctx.1
  obtain ⟨hinp, haxL, haxSP, hrtL, hrtSP, hcode, hdpL, hdpSP⟩ := memoK_state_valid hnz j hj
  dsimp only
  generalize memoKStepFn^[j] (memoKInitFn (ctx, m, rdK, nzGrid)) = st at hinp haxL haxSP hrtL hrtSP hcode hdpL hdpSP ⊢
  -- Uniform width bound on any `SafePair ctx`:
  have hsp_w : ∀ p, SafePair ctx p → (encode p).width ≤ 2 * elemWidthBound ctx + 1 := fun p hp => by
    have h := safePair_width_le hp
    rw [modSafe_eq hM] at h
    unfold elemWidthBound; omega
  have hDR : 3 ≤ D_ring ctx := D_ring_ge_three ctx
  have hew_le : elemWidthBound ctx ≤ D_ring ctx := by unfold D_ring; omega
  have hcw_le : ctxWidthBound ctx ≤ D_ring ctx := by unfold D_ring; omega
  have hsp_wD : ∀ p, SafePair ctx p → (encode p).width ≤ 3 * D_ring ctx := fun p hp => by
    have := hsp_w p hp; omega
  have hsize_le : ∀ n : ℕ, n.size ≤ n := fun n => by
    cases n with
    | zero => simp
    | succ k => exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hw_ctx : (encode ctx).width ≤ D_ring ctx := (width_encode_ctx_le hctx).trans hcw_le
  have hw_m : (encode m).width ≤ m + 1 := by
    rw [width_encode_nat]; have := hsize_le m; omega
  have hw_Xs : (encode rdK.2.2.2.1).width ≤ (m + 1) * (elemWidthBound ctx + 1) + 1 := by
    have h := width_encode_list_le rdK.2.2.2.1 (fun e he => width_encode_ringElem_le (hrd.2.2.2.2.1 e he))
    rwa [hrd.2.2.2.1] at h
  have hw_ys : (encode rdK.2.2.2.2).width ≤ (m + 1) * (elemWidthBound ctx + 1) + 1 := by
    have h := width_encode_list_le rdK.2.2.2.2 (fun e he => width_encode_ringElem_le (hrd.2.2.2.2.2.2 e he))
    rwa [hrd.2.2.2.2.2.1] at h
  have hw_rdK : (encode rdK).width ≤ (2 * m + 8) * D_ring ctx := by
    have ha := width_encode_ringElem_le hrd.1
    have hr := width_encode_ringElem_le hrd.2.1
    have hs := width_encode_ringElem_le hrd.2.2.1
    have h1 : (m + 1) * (elemWidthBound ctx + 1) ≤ (m + 1) * D_ring ctx :=
      Nat.mul_le_mul_left _ (by unfold D_ring; omega)
    have h2 : (2 * m + 8) * D_ring ctx = 2 * ((m + 1) * D_ring ctx) + 6 * D_ring ctx := by ring
    change (encode rdK.1).width + ((encode rdK.2.1).width + ((encode rdK.2.2.1).width +
      ((encode rdK.2.2.2.1).width + (encode rdK.2.2.2.2).width + 1) + 1) + 1) + 1 ≤ _
    omega
  have hw_nz : (encode nzGrid).width ≤ 3 ^ m * (6 * (2 * m + 13) + 2) + 1 := by
    have hrow : ∀ row ∈ nzGrid, (encode row).width ≤ 6 * (2 * m + 13) + 1 := fun row hrow => by
      have h := width_encode_list_le row (w := 5) (fun p _ => by
        change (encode p.1).width + (encode p.2).width + 1 ≤ 5
        rcases p with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> decide)
      rw [hnz.2 row hrow] at h; omega
    have h := width_encode_list_le nzGrid hrow
    rw [hnz.1] at h; exact h
  have hw_ax : (encode st.2.1).width ≤ (2 * m + 8) * (3 * D_ring ctx + 1) + 1 := by
    have h := width_encode_list_le st.2.1 (fun p hp => hsp_wD p (haxSP p hp))
    rwa [haxL] at h
  have hw_rt : (encode st.2.2.1).width ≤ (m + 1) * (2 * ((4 * m + 15) * (3 * D_ring ctx + 1) + 1) + 2) + 1 := by
    have hitem : ∀ rp ∈ st.2.2.1,
        (encode rp).width ≤ 2 * ((4 * m + 15) * (3 * D_ring ctx + 1) + 1) + 1 := fun rp hrp => by
      obtain ⟨l1, s1, l2, s2⟩ := hrtSP rp hrp
      change (encode rp.1).width + (encode rp.2).width + 1 ≤ _
      have h1 := width_encode_list_le rp.1 (fun p hp => hsp_wD p (s1 p hp))
      have h2 := width_encode_list_le rp.2 (fun p hp => hsp_wD p (s2 p hp))
      rw [l1] at h1; rw [l2] at h2; omega
    have h := width_encode_list_le st.2.2.1 hitem
    rwa [hrtL] at h
  have hw_code : (encode st.2.2.2.1).width ≤ 3 ^ m + 1 := by
    rw [hcode, width_encode_nat]
    have := hsize_le j; omega
  have hw_dp : (encode st.2.2.2.2).width ≤ 3 ^ m * ((2 * m + 13) * (3 * D_ring ctx + 1) + 2) + 1 := by
    have hrow : ∀ row ∈ st.2.2.2.2,
        (encode row).width ≤ (2 * m + 13) * (3 * D_ring ctx + 1) + 1 := fun row hrow => by
      obtain ⟨lr, sr⟩ := hdpSP row hrow
      have h := width_encode_list_le row (fun p hp => hsp_wD p (sr p hp))
      rwa [lr] at h
    have h := width_encode_list_le st.2.2.2.2 hrow
    rw [hdpL] at h
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) 1)
  have hw_inp : (encode st.1).width ≤
      D_ring ctx + (m + 1) + (2 * m + 8) * D_ring ctx + 3 ^ m * (6 * (2 * m + 13) + 2) + 10 := by
    rw [hinp]
    change (encode ctx).width + ((encode m).width + ((encode rdK).width + (encode nzGrid).width + 1) + 1) + 1 ≤ _
    omega
  exact memoK_width_combine hDR hw_inp hw_ax hw_rt hw_code hw_dp

/-- **Part 4 (`denomCommonMemoK_VM`) Space-Bounded `StackVM` Realization**:
runs an explicit `StackVM` loop (`ctrlWhile`) of `3^(s - 1)` iterations storing the
`3^(s - 1) * (2 * s + 13)` DP table of `BddPair RingElem`s, in
`poly(3^s * (2 * s + 13) * D_R)` time and space (ZERO `Y` factor!). -/
theorem denomCommonMemoK_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ (ctx : RingCtx) (m : ℕ) (rdK : ConcreteRingData)
        (nzGrid : List (List (Bool × Bool))) (s u : Word),
        ValidRingCtx ctx → ValidRingData ctx m rdK → ValidNzGrid m nzGrid →
        let N := 3 ^ (m + 1) * (2 * (m + 1) + 13) * D_ring ctx
        SpaceRuns M
          (io ((encode (ctx, m, rdK, nzGrid)).bits ++ s) u)
          (io ((encode (denomCommonMemoK_fn (ctx, m, rdK, nzGrid))).bits ++ s) u)
          (C * N ^ k)
          (C * N ^ k + max s.length u.length) := by
  obtain ⟨M_init, k_i, hM_init⟩ := P_spaceRuns_tight P_memoKInitFn
  have hcond_pair : P (fun st : MemoKState => encode st) (fun st => (memoKCondFn st, st)) :=
    P_memoKCondFn.pair P_self
  obtain ⟨M_cond, k_c, hM_cond⟩ := P_spaceRuns_tight hcond_pair
  obtain ⟨M_step, k_s, hM_step⟩ := P_spaceRuns_tight P_memoKStepFn
  obtain ⟨M_fin, k_f, hM_fin⟩ := P_spaceRuns_tight P_memoKFinFn
  let M : StackVM.Machine := M_init.seq ((ArrayScanVM.ctrlWhile M_cond M_step).seq M_fin)
  let k0 := max (max k_i k_c) (max k_s k_f)
  let k := k0 + 2
  let C := 300 * 62 ^ k0 + 300
  refine ⟨M, C, k, fun ctx m rdK nzGrid s u hctx hrd hnz => ?_⟩
  set N := 3 ^ (m + 1) * (2 * (m + 1) + 13) * D_ring ctx
  have hN_ge : 45 ≤ N := by
    have hD : 3 ≤ D_ring ctx := D_ring_ge_three ctx
    have h3 : 3 ≤ 3 ^ (m + 1) := by rw [pow_succ']; have := Nat.one_le_pow m 3 (by decide); omega
    have h15 : 15 ≤ 2 * (m + 1) + 13 := by omega
    have hmul : 3 * 15 * 3 ≤ N := Nat.mul_le_mul (Nat.mul_le_mul h3 h15) hD
    omega
  have hN_ge2 : 2 ≤ N := by omega
  let cs : ℕ → MemoKState := fun j => memoKStepFn^[j] (memoKInitFn (ctx, m, rdK, nzGrid))
  have hst_w : ∀ j ≤ 3 ^ m, (encode (cs j)).width + 2 ≤ 62 * N := fun j hj => by
    have h := memoK_state_width_bound hctx hrd hnz hj
    dsimp only [cs, N] at h ⊢; omega
  have hinp_w : (encode (ctx, m, rdK, nzGrid)).width + 2 ≤ 62 * N := by
    have h0 := hst_w 0 (Nat.zero_le _)
    have hle : (encode (ctx, m, rdK, nzGrid)).width ≤ (encode (cs 0)).width := by
      change (encode (ctx, m, rdK, nzGrid)).width ≤ (encode (cs 0).1).width + (encode (cs 0).2).width + 1
      have : (cs 0).1 = (ctx, m, rdK, nzGrid) := rfl
      rw [this]; omega
    omega
  have hpow_le : ∀ e ≤ k0, (62 * N) ^ e ≤ 62 ^ k0 * N ^ k0 := fun e he => by
    calc (62 * N) ^ e ≤ (62 * N) ^ k0 := Nat.pow_le_pow_right (by omega) he
      _ = 62 ^ k0 * N ^ k0 := mul_pow 62 N k0
  set P0 := 62 ^ k0 * N ^ k0
  have hP0_ge : 1 ≤ P0 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  have hN_le_P0 : N ≤ P0 * N := Nat.le_mul_of_pos_left N hP0_ge
  let W_all := (10 * P0 + 200 * N) + max s.length u.length
  -- Phase 1: init
  have hrun_init : SpaceRuns M_init
      (io ((encode (ctx, m, rdK, nzGrid)).bits ++ s) u)
      (io ((encode (cs 0)).bits ++ s) u) P0 W_all := by
    refine (hM_init (ctx, m, rdK, nzGrid) s u).mono
      ((Nat.pow_le_pow_left hinp_w k_i).trans (hpow_le k_i (le_trans (le_max_left _ _) (le_max_left _ _)))) ?_
    have h1 := (Nat.pow_le_pow_left hinp_w k_i).trans (hpow_le k_i (le_trans (le_max_left _ _) (le_max_left _ _)))
    dsimp only [W_all]; omega
  -- Phase 2: `ctrlWhile` loop of `3 ^ m` iterations
  have hcode_eq : ∀ j ≤ 3 ^ m, (cs j).2.2.2.1 = j ∧ (cs j).1 = (ctx, m, rdK, nzGrid) := by
    intro j hj; induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      obtain ⟨hcj, hinj⟩ := ih (by omega)
      have hcs : cs (j + 1) = memoKStepFn (cs j) := by
        dsimp only [cs]; rw [Function.iterate_succ_apply']
      rw [hcs]
      have h1 : ∀ s : MemoKState, (memoKStepFn s).2.2.2.1 = s.2.2.2.1 + 1 ∧ (memoKStepFn s).1 = s.1 :=
        fun _ => ⟨rfl, rfl⟩
      rw [(h1 (cs j)).1, (h1 (cs j)).2, hcj, hinj]
      exact ⟨rfl, rfl⟩
  have hrun_loop : SpaceRuns (ArrayScanVM.ctrlWhile M_cond M_step)
      (io ((encode (cs 0)).bits ++ s) u)
      (io ((encode (cs (3 ^ m))).bits ++ s) u)
      (3 ^ m * (P0 + P0 + 6) + P0 + 4) (W_all + 4) := by
    refine ctrlWhile_space M_cond M_step memoKCondFn cs (fun _ => s) u (3 ^ m) P0 P0 W_all ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hcj, hinj⟩ := hcode_eq j (by omega)
      unfold memoKCondFn; rw [hcj, hinj]; simp [hnz.1, hj]
    · obtain ⟨hcN, hinN⟩ := hcode_eq (3 ^ m) le_rfl
      unfold memoKCondFn; rw [hcN, hinN]; simp [hnz.1]
    · intro j hj
      have hw := hst_w j hj
      refine (hM_cond (cs j) s u).mono
        ((Nat.pow_le_pow_left hw k_c).trans (hpow_le k_c (le_trans (le_max_right _ _) (le_max_left _ _)))) ?_
      have h1 := (Nat.pow_le_pow_left hw k_c).trans (hpow_le k_c (le_trans (le_max_right _ _) (le_max_left _ _)))
      dsimp only [W_all]; omega
    · intro j hj
      have hw := hst_w j (by omega)
      have hnext : memoKStepFn (cs j) = cs (j + 1) := by
        dsimp only [cs]; rw [Function.iterate_succ_apply']
      rw [← hnext]
      refine (hM_step (cs j) s u).mono
        ((Nat.pow_le_pow_left hw k_s).trans (hpow_le k_s (le_trans (le_max_left _ _) (le_max_right _ _)))) ?_
      have h1 := (Nat.pow_le_pow_left hw k_s).trans (hpow_le k_s (le_trans (le_max_left _ _) (le_max_right _ _)))
      dsimp only [W_all]; omega
  -- Phase 3: final product
  have hfin_eq : memoKFinFn (cs (3 ^ m)) = denomCommonMemoK_fn (ctx, m, rdK, nzGrid) := by
    unfold denomCommonMemoK_fn; dsimp only [cs]; rw [hnz.1]
  have hrun_fin : SpaceRuns M_fin
      (io ((encode (cs (3 ^ m))).bits ++ s) u)
      (io ((encode (denomCommonMemoK_fn (ctx, m, rdK, nzGrid))).bits ++ s) u) P0 W_all := by
    rw [← hfin_eq]
    have hw := hst_w (3 ^ m) le_rfl
    refine (hM_fin (cs (3 ^ m)) s u).mono
      ((Nat.pow_le_pow_left hw k_f).trans (hpow_le k_f (le_trans (le_max_right _ _) (le_max_right _ _)))) ?_
    have h1 := (Nat.pow_le_pow_left hw k_f).trans (hpow_le k_f (le_trans (le_max_right _ _) (le_max_right _ _)))
    dsimp only [W_all]; omega
  have hseq := seq_space hrun_init (seq_space hrun_loop hrun_fin)
  have h3m_le_N : 3 ^ m ≤ N := by
    have h1 : 3 ^ m ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
    have h2 : 1 ≤ (2 * (m + 1) + 13) * D_ring ctx := by
      have := D_ring_ge_three ctx; nlinarith
    have h3 : 3 ^ (m + 1) ≤ 3 ^ (m + 1) * ((2 * (m + 1) + 13) * D_ring ctx) :=
      Nat.le_mul_of_pos_right _ h2
    calc 3 ^ m ≤ 3 ^ (m + 1) := h1
      _ ≤ 3 ^ (m + 1) * ((2 * (m + 1) + 13) * D_ring ctx) := h3
      _ = N := by dsimp only [N]; ring
  have hNk_eq : N ^ k = N ^ k0 * N * N := by
    dsimp only [k]; rw [pow_add, pow_two]; ring
  have hN_le_Nk : N ≤ N ^ k := Nat.le_self_pow (by dsimp only [k]; omega) N
  have hP0_le : P0 ≤ 62 ^ k0 * N ^ k :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp only [k]; omega))
  have hNP0_le : 3 ^ m * P0 ≤ 62 ^ k0 * N ^ k := by
    calc 3 ^ m * P0 ≤ N * (62 ^ k0 * N ^ k0) := Nat.mul_le_mul_right _ h3m_le_N
      _ = 62 ^ k0 * (N ^ k0 * N) := by ring
      _ ≤ 62 ^ k0 * (N ^ k0 * N * N) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = 62 ^ k0 * N ^ k := by rw [← hNk_eq]
  refine hseq.mono ?_ ?_
  · dsimp only [C]; nlinarith
  · have hmax : max W_all (max (W_all + 4) W_all) = W_all + 4 := by omega
    rw [hmax]
    dsimp only [W_all, C]
    nlinarith

/-- **Part 4 Combined Specification (`denomCommonMemoK_VM_spec`)**:
packages the single universal `StackVM.Machine` `M`, polynomial `SpaceRuns` in
`3^s * (2*s + 13) * D_R` (ZERO `Y` factor!), and exact algebraic agreement with
`ExplicitDenom.denomCommon` over ANY `RingCtx` (including the finite field `M₀ = p`)! -/
theorem denomCommonMemoK_VM_spec :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      (∀ (ctx : RingCtx) (m : ℕ) (rdK : ConcreteRingData)
         (nzGrid : List (List (Bool × Bool))) (s u : Word),
        ValidRingCtx ctx → ValidRingData ctx m rdK → ValidNzGrid m nzGrid →
        let N := 3 ^ (m + 1) * (2 * (m + 1) + 13) * D_ring ctx
        SpaceRuns M
          (io ((encode (ctx, m, rdK, nzGrid)).bits ++ s) u)
          (io ((encode (denomCommonMemoK_fn (ctx, m, rdK, nzGrid))).bits ++ s) u)
          (C * N ^ k)
          (C * N ^ k + max s.length u.length)) ∧
      (∀ (ctx : RingCtx) (m : ℕ) (rdK : ConcreteRingData)
         (nz : (Fin (m + 1) → ℤ) → Bool) (nzGrid : List (List (Bool × Bool))),
        ValidRingCtx ctx → 0 < ctx.2.length → ValidRingData ctx m rdK →
        NzGridMatches m nz nzGrid →
        evalElem (ctxPoly ctx.1 ctx.2) (denomCommonMemoK_fn (ctx, m, rdK, nzGrid)) =
          ExplicitDenom.denomCommon (evalRingData (ctxPoly ctx.1 ctx.2) ctx m rdK)
            0 (List.finRange (m + 1)) nz) := by
  obtain ⟨M, C, k, hM⟩ := denomCommonMemoK_spaceRuns
  exact ⟨M, C, k, hM, fun ctx m rdK nz nzGrid hctx hm hrd hnz =>
    denomCommonMemoK_agrees hctx.1 hm hrd hnz⟩

end DenomMemoKVM


end Sqrt12.DenomMemoVM
