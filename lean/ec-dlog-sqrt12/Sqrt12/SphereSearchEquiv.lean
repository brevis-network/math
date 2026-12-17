import Sqrt12.SphereSearchPT

/-!
# Exact Equivalence Between the Query-Driven `SearchState` Machine and `SphereSearch.sphereOdd`

Proves:
1. `P.smallLog`: `SphereSearch.smallLog D.P D.Q r` is in `BinaryPT.P` when `Small X r`.
2. `runSearch_extract`: `runSearch` from `startExtract` executes `SphereSearch.extract`
   exactly, preserving invariants (`kCur, extK, kScale ≤ a`) in `≤ extractQueries` steps.
3. `runSearch_orderScan` & `runSearch_residueScan`: `runSearch` executes `largeOrder`
   and `largeLog` identically, terminating with `mode = 4` in `≤ queryLimit a B` steps!
-/

namespace Sqrt12.SphereSearchEquiv

open ECSolve.Primary ECSolve.TraceCRT.BinaryPT ECIdentity.Shell SqrtTwelveRate
open Sqrt12.SphereSearch Sqrt12.SphereSearchPT Sqrt12.PTKit

/-! ## Section 1: `P.smallLog` -/

theorem P.smallLog {I : Type} {X : I → Tree} {D : I → CurveInput} {r : I → ℕ}
    (hD : P X D) (hr : P X r) (hsr : Small X r) :
    P X (fun i => SphereSearch.smallLog (D i).P (D i).Q (r i)) := by
  let hF := InputBits.presentation hD
  let hW := InputBits.curve hD
  let grp := Program.group (InputBits.field hF) hW
  let stFn : ∀ i, ℕ → (D i).W.Point × Option ℕ := fun i j =>
    (j • (D i).P, SphereSearch.smallLog (D i).P (D i).Q j)
  have hloop : P X (fun i => stFn i (r i)) := by
    refine hr.loop hsr stFn ?_ ((grp.zero).pair (P.none X (fun _ => ℕ))) ?_
    · obtain ⟨k1, hk1⟩ := grp.bounded
      obtain ⟨k2, hk2⟩ := hr.succ.width
      refine ⟨k1 + k2 + 3, fun i j hj => ?_⟩
      have h1 : (encode (j • (D i).P)).width ≤ ((X i).width + 2) ^ k1 := hk1 i _
      have h2 : (encode (SphereSearch.smallLog (D i).P (D i).Q j)).width ≤ ((X i).width + 2) ^ k2 + 2 := by
        cases hso : SphereSearch.smallLog (D i).P (D i).Q j with
        | none =>
          rw [width_encode_none]
          have : 1 ≤ ((X i).width + 2) ^ k2 := Nat.one_le_pow _ _ (by omega)
          omega
        | some v =>
          rw [width_encode_some]
          -- `v < j` since `smallLog` scans `List.range j`!
          have hv_lt : v < j := by
            unfold SphereSearch.smallLog at hso
            obtain ⟨l₁, x, l₂, heq, hfx, _⟩ := List.findSome?_eq_some_iff.mp hso
            have hx_mem : x ∈ List.range j := by rw [heq]; simp
            have hx_lt : x < j := List.mem_range.mp hx_mem
            split_ifs at hfx
            · have : x = v := Option.some.inj hfx
              omega
          have hvw : (encode v).width ≤ (encode (r i + 1)).width := by
            rw [width_encode_nat, width_encode_nat]
            exact Nat.succ_le_succ (Nat.size_le_size (by omega))
          exact Nat.add_le_add_right (hvw.trans (hk2 i)) 2
      rw [width_encode_prod]
      change (encode (j • (D i).P)).width + (encode (SphereSearch.smallLog (D i).P (D i).Q j)).width + 1 ≤ _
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
      have hQ' := InputBits.target (hD.pull hσ)
      have hnextPt := ECSolve.Normalize.Bits.point_add (InputBits.field hF') hW' hcur.fst hP'
      have heqQ : P Y (fun t => decide ((stFn (σ t) (j t)).1 = (D (σ t)).Q)) := by
        have hFgrp := Program.group (InputBits.field hF') hW'
        haveI := hFgrp.faithful
        exact hcur.fst.eq hQ'
      have hfound := hcur.snd.isSome.bite hcur.snd (heqQ.bite hjp.some (P.none Y (fun _ => ℕ)))
      exact (hnextPt.pair hfound).congr fun t => by
        dsimp only [stFn]
        refine Prod.ext (by rw [succ_nsmul]) ?_
        dsimp only
        unfold SphereSearch.smallLog
        rw [List.range_succ, List.findSome?_append]
        have hor : ∀ (o₁ o₂ : Option ℕ), (if o₁.isSome = true then o₁ else o₂) = o₁.or o₂ := by
          rintro (_ | _) _ <;> rfl
        refine (hor _ _).trans ?_
        congr 1
        simp only [List.findSome?_cons, List.findSome?_nil]
        by_cases h0 : (j t) • (D (σ t)).P = (D (σ t)).Q
        · simp [h0]
        · simp [h0]
  exact hloop.snd

/-! ## Section 2: `runSearch` Composition & Exact Simulation of `extract`, `largeOrder`, `largeLog` -/

section Simulation

theorem runSearch_add (a : ℕ) (B : ℤ) (hOrd hLog : ℕ → ℤ → ℤ → Bool)
    (t₁ t₂ : ℕ) (st : SearchState) :
    runSearch a B hOrd hLog (t₁ + t₂) st =
      runSearch a B hOrd hLog t₂ (runSearch a B hOrd hLog t₁ st) := by
  induction t₁ generalizing st with
  | zero => simp [runSearch]
  | succ t₁ ih =>
    rw [Nat.succ_add, runSearch, runSearch]
    split_ifs with hm
    · clear ih
      induction t₂ with
      | zero => rfl
      | succ t₂ ih2 => rw [runSearch, if_pos hm]
    · exact ih _

theorem runSearch_zero (a : ℕ) (B : ℤ) (hOrd hLog : ℕ → ℤ → ℤ → Bool) (st : SearchState) :
    runSearch a B hOrd hLog 0 st = st := rfl

theorem runSearch_one (a : ℕ) (B : ℤ) (hOrd hLog : ℕ → ℤ → ℤ → Bool)
    {st : SearchState} (hne : st.mode ≠ 4) :
    let q := currentQuery B st
    let hit := if q.1 then hLog q.2.1 q.2.2.1 q.2.2.2 else hOrd q.2.1 q.2.2.1 q.2.2.2
    runSearch a B hOrd hLog 1 st = searchStep a B st hit := by
  simp [runSearch, hne]

/-- Helper: scanning `intRange u hi` for the first `hit` starting from `extU = u`, `extRLim = hi`
finds the exact same element as `(intRange u hi).find? p`! -/
theorem runSearch_extScan {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a : ℕ) (B : ℤ) (S_ord S_log : ℕ → ℤ → ℤ → G)
    (extMode : ℕ) (hext : extMode = 1 ∨ extMode = 3)
    (st : SearchState) (k : ℕ) (C H u hi : ℤ)
    (hle : u ≤ hi) :
    let hOrd : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_ord k C H ≠ 0)
    let hLog : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_log k C H ≠ 0)
    let S := if extMode = 1 then S_ord else S_log
    let st0 : SearchState :=
      { st with mode := extMode, extK := k + 1, extC := C, extH := H, extU := u, extRLim := hi }
    ∃ t ≤ (hi - u).toNat + 1,
      runSearch a B hOrd hLog t st0 =
        match (intRange u hi).find? (fun v => decide (S k (C + v * B ^ k) (H - v ^ 2) ≠ 0)) with
        | some v => startExtract a B { st0 with extU := v } extMode k (C + v * B ^ k) (H - v ^ 2)
        | none => recordWitness a B { st0 with extU := hi } C := by
  intro hOrd hLog S st0
  -- Induct on `n = (hi - u).toNat`:
  suffices ∀ (n : ℕ) (u : ℤ), u ≤ hi → (hi - u).toNat = n →
      let stU : SearchState :=
        { st with mode := extMode, extK := k + 1, extC := C, extH := H, extU := u, extRLim := hi }
      ∃ t ≤ n + 1,
        runSearch a B hOrd hLog t stU =
          match (intRange u hi).find? (fun v => decide (S k (C + v * B ^ k) (H - v ^ 2) ≠ 0)) with
          | some v => startExtract a B { stU with extU := v } extMode k (C + v * B ^ k) (H - v ^ 2)
          | none => recordWitness a B { stU with extU := hi } C by
    exact this (hi - u).toNat u hle rfl
  intro n
  induction n with
  | zero =>
    intro u hle hn
    have hu_eq : u = hi := by omega
    rw [hu_eq]
    intro stU
    have hrng : intRange hi hi = [hi] := by
      unfold intRange; rw [if_pos le_rfl]; simp
    refine ⟨1, le_rfl, ?_⟩
    have hne4 : stU.mode ≠ 4 := by rcases hext with h | h <;> simp [stU, h]
    rw [runSearch_one a B hOrd hLog hne4, hrng, List.find?_cons]
    have hq_eq : currentQuery B stU = (if extMode = 1 then false else true, k, C + hi * B ^ k, H - hi ^ 2) := by
      rcases hext with rfl | rfl <;> simp [currentQuery, stU]
    have hhit_eq : (if (currentQuery B stU).1 then hLog (currentQuery B stU).2.1 (currentQuery B stU).2.2.1 (currentQuery B stU).2.2.2
        else hOrd (currentQuery B stU).2.1 (currentQuery B stU).2.2.1 (currentQuery B stU).2.2.2) =
        decide (S k (C + hi * B ^ k) (H - hi ^ 2) ≠ 0) := by
      rw [hq_eq]
      rcases hext with rfl | rfl <;> simp [hOrd, hLog, S]
    rw [hhit_eq]
    by_cases hhit : decide (S k (C + hi * B ^ k) (H - hi ^ 2) ≠ 0) = true
    · rw [hhit]
      rcases hext with rfl | rfl <;> simp [searchStep, stU]
    · have hfalse : decide (S k (C + hi * B ^ k) (H - hi ^ 2) ≠ 0) = false :=
        Bool.eq_false_iff.mpr hhit
      rw [hfalse]
      rcases hext with rfl | rfl <;> simp [searchStep, stU]
  | succ n ih =>
    intro u hle hn stU
    have hlt : u < hi := by omega
    have hrng : intRange u hi = u :: intRange (u + 1) hi := by
      unfold intRange
      rw [if_pos hle, if_pos (by omega : u + 1 ≤ hi)]
      have hsz : (hi - u).toNat + 1 = ((hi - (u + 1)).toNat + 1) + 1 := by omega
      rw [hsz, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.cast_zero, add_zero, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro x _; omega
    have hne4 : stU.mode ≠ 4 := by rcases hext with h | h <;> simp [stU, h]
    have hq_eq : currentQuery B stU = (if extMode = 1 then false else true, k, C + u * B ^ k, H - u ^ 2) := by
      rcases hext with rfl | rfl <;> simp [currentQuery, stU]
    have hhit_eq : (if (currentQuery B stU).1 then hLog (currentQuery B stU).2.1 (currentQuery B stU).2.2.1 (currentQuery B stU).2.2.2
        else hOrd (currentQuery B stU).2.1 (currentQuery B stU).2.2.1 (currentQuery B stU).2.2.2) =
        decide (S k (C + u * B ^ k) (H - u ^ 2) ≠ 0) := by
      rw [hq_eq]
      rcases hext with rfl | rfl <;> simp [hOrd, hLog, S]
    by_cases hhit : decide (S k (C + u * B ^ k) (H - u ^ 2) ≠ 0) = true
    · refine ⟨1, by omega, ?_⟩
      rw [runSearch_one a B hOrd hLog hne4, hrng, List.find?_cons]
      rw [hhit_eq, hhit]
      rcases hext with rfl | rfl <;> simp [searchStep, stU]
    · have hfalse : decide (S k (C + u * B ^ k) (H - u ^ 2) ≠ 0) = false :=
        Bool.eq_false_iff.mpr hhit
      obtain ⟨t, ht, hrun⟩ := ih (u + 1) (by omega) (by omega)
      refine ⟨1 + t, by omega, ?_⟩
      rw [runSearch_add, runSearch_one a B hOrd hLog hne4, hrng, List.find?_cons]
      rw [hhit_eq, hfalse]
      have hstep : searchStep a B stU false = { stU with extU := u + 1 } := by
        rcases hext with rfl | rfl <;> simp [searchStep, stU, hlt]
      rw [hstep]
      simpa [stU] using hrun

/-- Equivalence modulo scratch extraction fields `extK..extRLim` (and dead `bestVal` when `hasBest = false`). -/
def stateBest (st : SearchState) : Option ℤ :=
  if st.hasBest then some st.bestVal else none

def sameOuter (s₁ s₂ : SearchState) : Prop :=
  s₁.mode = s₂.mode ∧ s₁.kCur = s₂.kCur ∧ s₁.ACur = s₂.ACur ∧ s₁.HCur = s₂.HCur ∧
  stateBest s₁ = stateBest s₂ ∧ s₁.ordRes = s₂.ordRes ∧
  s₁.kScale = s₂.kScale ∧ s₁.lastC = s₂.lastC ∧ s₁.hasLog = s₂.hasLog ∧ s₁.logVal = s₂.logVal

theorem sameOuter_refl (s : SearchState) : sameOuter s s := by
  simp [sameOuter]

theorem sameOuter_trans {s₁ s₂ s₃ : SearchState} (h1 : sameOuter s₁ s₂) (h2 : sameOuter s₂ s₃) :
    sameOuter s₁ s₃ := by
  rcases h1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  rcases h2 with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6,
    a7.trans b7, a8.trans b8, a9.trans b9, a10.trans b10⟩

theorem nextOrderCursor_sameOuter (a : ℕ) (B : ℤ) {s₁ s₂ : SearchState}
    (h2 : s₁.kCur = s₂.kCur) (h3 : s₁.ACur = s₂.ACur) (h4 : s₁.HCur = s₂.HCur)
    (h5 : stateBest s₁ = stateBest s₂) (h6 : s₁.ordRes = s₂.ordRes)
    (h7 : s₁.kScale = s₂.kScale) (h8 : s₁.lastC = s₂.lastC)
    (h9 : s₁.hasLog = s₂.hasLog) (h10 : s₁.logVal = s₂.logVal) :
    sameOuter (nextOrderCursor a B s₁) (nextOrderCursor a B s₂) := by
  have hrb : (if s₁.hasBest then s₁.bestVal.toNat else 0) = (if s₂.hasBest then s₂.bestVal.toNat else 0) := by
    cases hb1 : s₁.hasBest <;> cases hb2 : s₂.hasBest <;> simp [stateBest, hb1, hb2] at h5 ⊢
    rw [h5]
  unfold nextOrderCursor; dsimp only
  rw [h2, h3, h4]
  by_cases c1 : s₂.HCur < budget a B
  · rw [if_pos c1, if_pos c1]; exact ⟨rfl, rfl, rfl, rfl, h5, h6, h7, h8, h9, h10⟩
  · rw [if_neg c1, if_neg c1]
    by_cases c2 : s₂.ACur < 8 * (a : ℤ) * B + 1
    · rw [if_pos c2, if_pos c2]; exact ⟨rfl, rfl, rfl, rfl, h5, h6, h7, h8, h9, h10⟩
    · rw [if_neg c2, if_neg c2]
      by_cases c3 : s₂.kCur < a
      · rw [if_pos c3, if_pos c3]; exact ⟨rfl, rfl, rfl, rfl, h5, h6, h7, h8, h9, h10⟩
      · rw [if_neg c3, if_neg c3]
        refine ⟨rfl, rfl, rfl, rfl, rfl, hrb, ?_, ?_, h9, h10⟩
        · change findScale a B ↑(if s₁.hasBest then s₁.bestVal.toNat else 0) =
            findScale a B ↑(if s₂.hasBest then s₂.bestVal.toNat else 0)
          rw [hrb]
        · change lastCenter ↑(if s₁.hasBest then s₁.bestVal.toNat else 0) B
              (findScale a B ↑(if s₁.hasBest then s₁.bestVal.toNat else 0)) =
            lastCenter ↑(if s₂.hasBest then s₂.bestVal.toNat else 0) B
              (findScale a B ↑(if s₂.hasBest then s₂.bestVal.toNat else 0))
          rw [hrb]

theorem nextResidueCursor_sameOuter (a : ℕ) (B : ℤ) {s₁ s₂ : SearchState}
    (h2 : s₁.kCur = s₂.kCur) (h3 : s₁.ACur = s₂.ACur) (h4 : s₁.HCur = s₂.HCur)
    (h5 : stateBest s₁ = stateBest s₂) (h6 : s₁.ordRes = s₂.ordRes)
    (h7 : s₁.kScale = s₂.kScale) (h8 : s₁.lastC = s₂.lastC)
    (h9 : s₁.hasLog = s₂.hasLog) (h10 : s₁.logVal = s₂.logVal) :
    sameOuter (nextResidueCursor a B s₁) (nextResidueCursor a B s₂) := by
  have hhb : s₁.hasBest = s₂.hasBest := by
    cases hb1 : s₁.hasBest <;> cases hb2 : s₂.hasBest <;> simp [stateBest, hb1, hb2] at h5 ⊢
  have hlv : (if s₁.hasBest then s₁.bestVal.toNat else 0) = (if s₂.hasBest then s₂.bestVal.toNat else 0) := by
    cases hb1 : s₁.hasBest <;> cases hb2 : s₂.hasBest <;> simp [stateBest, hb1, hb2] at h5 ⊢
    rw [h5]
  unfold nextResidueCursor; dsimp only
  rw [h3, h4, h8]
  by_cases c1 : s₂.HCur < budget a B
  · rw [if_pos c1, if_pos c1]; exact ⟨rfl, h2, rfl, rfl, h5, h6, h7, rfl, h9, h10⟩
  · rw [if_neg c1, if_neg c1]
    by_cases c2 : s₂.ACur < s₂.lastC
    · rw [if_pos c2, if_pos c2]; exact ⟨rfl, h2, rfl, rfl, h5, h6, h7, rfl, h9, h10⟩
    · rw [if_neg c2, if_neg c2]; exact ⟨rfl, h2, rfl, rfl, h5, h6, h7, rfl, hhb, hlv⟩

theorem recordWitness_sameOuter (a : ℕ) (B : ℤ) {s₁ s₂ : SearchState} (h : sameOuter s₁ s₂) (w : ℤ) :
    sameOuter (recordWitness a B s₁ w) (recordWitness a B s₂ w) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  unfold recordWitness
  by_cases hm : s₂.mode = 1
  · have hm1 : s₁.mode = 1 := h1.trans hm
    rw [if_pos hm1, if_pos hm]
    exact nextOrderCursor_sameOuter a B
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h2)
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h3)
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h4)
      (by cases hb1 : s₁.hasBest <;> cases hb2 : s₂.hasBest <;> simp [stateBest, hb1, hb2] at h5 ⊢; rw [h5])
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h6)
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h7)
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h8)
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h9)
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h10)
  · have hm1 : s₁.mode ≠ 1 := fun hc => hm (h1.symm.trans hc)
    rw [if_neg hm1, if_neg hm]
    exact nextResidueCursor_sameOuter a B
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h2)
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h3)
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h4)
      (by cases hb1 : s₁.hasBest <;> cases hb2 : s₂.hasBest <;> simp [stateBest, hb1, hb2, h6] at h5 ⊢; rw [h5])
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h6)
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h7)
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h8)
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h9)
      (by cases s₁.hasBest <;> cases s₂.hasBest <;> exact h10)

theorem runSearch_extract {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a : ℕ) (B : ℤ) (S_ord S_log : ℕ → ℤ → ℤ → G)
    (extMode : ℕ) (hext : extMode = 1 ∨ extMode = 3)
    (k : ℕ) :
    ∀ (st : SearchState) (C H : ℤ),
      let hOrd : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_ord k C H ≠ 0)
      let hLog : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_log k C H ≠ 0)
      let S := if extMode = 1 then S_ord else S_log
      ∃ t ≤ k * (2 * Nat.sqrt H.toNat + 1),
        sameOuter
          (runSearch a B hOrd hLog t (startExtract a B st extMode k C H))
          (recordWitness a B { st with mode := extMode } (extract S B k C H)) := by
  induction k with
  | zero =>
    intro st C H hOrd hLog S
    refine ⟨0, Nat.zero_le _, ?_⟩
    simp [runSearch, startExtract, extract]
    exact sameOuter_refl _
  | succ k ih =>
    intro st C H hOrd hLog S
    set r : ℤ := (Nat.sqrt H.toNat : ℤ)
    have hle : -r ≤ r := by omega
    obtain ⟨t₁, ht₁, hrun₁⟩ := runSearch_extScan a B S_ord S_log extMode hext st k C H (-r) r hle
    have hcard : (r - (-r)).toNat + 1 = 2 * Nat.sqrt H.toNat + 1 := by omega
    rw [hcard] at ht₁
    have hstart : startExtract a B st extMode (k + 1) C H =
        { st with mode := extMode, extK := k + 1, extC := C, extH := H, extU := -r, extRLim := r } := by
      simp [startExtract, r]
    rw [hstart]
    unfold extract
    dsimp only
    cases hfind : (intRange (-r) r).find?
        (fun v => decide (S k (C + v * B ^ k) (H - v ^ 2) ≠ 0)) with
    | none =>
      refine ⟨t₁, ht₁.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)), ?_⟩
      rw [hrun₁, hfind]
      apply recordWitness_sameOuter
      simp [sameOuter, stateBest]
    | some v =>
      have hv_mem : v ∈ intRange (-r) r := List.mem_of_find?_eq_some hfind
      have hv_bounds := mem_intRange.mp hv_mem
      have hH_le : (H - v ^ 2).toNat ≤ H.toNat := by
        have : 0 ≤ v ^ 2 := sq_nonneg v
        omega
      have hsqrt_le : Nat.sqrt (H - v ^ 2).toNat ≤ Nat.sqrt H.toNat :=
        Nat.sqrt_le_sqrt hH_le
      obtain ⟨t₂, ht₂, hrun₂⟩ := ih
        { st with mode := extMode, extK := k + 1, extC := C, extH := H, extU := v, extRLim := r }
        (C + v * B ^ k) (H - v ^ 2)
      refine ⟨t₁ + t₂, ?_, ?_⟩
      · have hmul : k * (2 * Nat.sqrt (H - v ^ 2).toNat + 1) ≤ k * (2 * Nat.sqrt H.toNat + 1) :=
          Nat.mul_le_mul_left k (by omega)
        calc
          t₁ + t₂ ≤ (2 * Nat.sqrt H.toNat + 1) + k * (2 * Nat.sqrt H.toNat + 1) :=
            Nat.add_le_add ht₁ (ht₂.trans hmul)
          _ = (k + 1) * (2 * Nat.sqrt H.toNat + 1) := by ring
      · rw [runSearch_add, hrun₁, hfind]
        exact sameOuter_trans hrun₂ (recordWitness_sameOuter a B (by simp [sameOuter, stateBest]) _)

/-- Option-valued running minimum helper matching `(hasBest, bestVal)` in `SearchState`. -/
def optMinInt : Option ℤ → ℤ → Option ℤ
  | none, w => some w
  | some m, w => some (min m w)

theorem foldl_optMinInt_eq_listMinInt (init : Option ℤ) (l : List ℤ) :
    l.foldl optMinInt init =
      match init, listMinInt l with
      | none, m => m
      | some a, none => some a
      | some a, some b => some (min a b) := by
  induction l generalizing init with
  | nil => cases init <;> simp [listMinInt]
  | cons x xs ih =>
    simp only [List.foldl_cons, listMinInt]
    rw [ih]
    cases init with
    | none =>
      cases h : listMinInt xs with
      | none => simp [optMinInt]
      | some b => simp [optMinInt]
    | some a =>
      cases h : listMinInt xs with
      | none => simp [optMinInt]
      | some b => simp [optMinInt, min_assoc]

/-- Process one `(k, A, H)` step in `mode = 0`, returning `sameOuter` to the state after
`nextOrderCursor` with `stateBest` updated by `optMinInt` if `S_ord ≠ 0`! -/
theorem runSearch_oneOrderItem {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a : ℕ) (B : ℤ) (S_ord S_log : ℕ → ℤ → ℤ → G)
    (st : SearchState) (hm : st.mode = 0) (hk_le : st.kCur ≤ a)
    (hH_le : 0 ≤ st.HCur) (hH_bud : st.HCur ≤ budget a B) (hB : 2 ≤ B) :
    let hOrd : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_ord k C H ≠ 0)
    let hLog : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_log k C H ≠ 0)
    let C := st.ACur * B ^ st.kCur
    let nextBest :=
      if S_ord st.kCur C st.HCur ≠ 0 then optMinInt (stateBest st) (extract S_ord B st.kCur C st.HCur)
      else stateBest st
    let target := nextOrderCursor a B
      { st with hasBest := nextBest.isSome, bestVal := nextBest.getD 0 }
    ∃ t ≤ extractQueries a B.toNat + 1,
      sameOuter (runSearch a B hOrd hLog t st) target := by
  intro hOrd hLog C nextBest target
  have hne4 : st.mode ≠ 4 := by omega
  have hq : currentQuery B st = (false, st.kCur, C, st.HCur) := by
    simp [currentQuery, hm, C]
  by_cases hhit : S_ord st.kCur C st.HCur = 0
  · refine ⟨1, by omega, ?_⟩
    rw [runSearch_one a B hOrd hLog hne4]
    have hf : (if (currentQuery B st).1 then hLog (currentQuery B st).2.1 (currentQuery B st).2.2.1 (currentQuery B st).2.2.2
        else hOrd (currentQuery B st).2.1 (currentQuery B st).2.2.1 (currentQuery B st).2.2.2) = false := by
      rw [hq]; simp [hOrd, hhit]
    rw [hf]
    have hstep : searchStep a B st false = nextOrderCursor a B st := by
      simp [searchStep, hm]
    rw [hstep]
    have hnb : nextBest = stateBest st := by simp [nextBest, hhit]
    exact nextOrderCursor_sameOuter a B rfl rfl rfl
      (by rw [hnb]; cases hb : st.hasBest <;> simp [stateBest, hb]) rfl rfl rfl rfl rfl
  · have ht : (if (currentQuery B st).1 then hLog (currentQuery B st).2.1 (currentQuery B st).2.2.1 (currentQuery B st).2.2.2
        else hOrd (currentQuery B st).2.1 (currentQuery B st).2.2.1 (currentQuery B st).2.2.2) = true := by
      rw [hq]; simp [hOrd, hhit]
    obtain ⟨t₂, ht₂, hrun₂⟩ := runSearch_extract a B S_ord S_log 1 (Or.inl rfl) st.kCur st C st.HCur
    refine ⟨1 + t₂, ?_, ?_⟩
    · have hH_nat : st.HCur.toNat ≤ a * ((B.toNat - 1) / 2) ^ 2 := by
        unfold budget at hH_bud
        have hBpos : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by omega)
        have hbud_eq : ((a * ((B.toNat - 1) / 2) ^ 2 : ℕ) : ℤ) = (a : ℤ) * ((B - 1) / 2) ^ 2 := by
          have hhalf : (((B.toNat - 1) / 2 : ℕ) : ℤ) = (B - 1) / 2 := by omega
          rw [Nat.cast_mul, Nat.cast_pow, hhalf]
        have h1 : (st.HCur.toNat : ℤ) = st.HCur := Int.toNat_of_nonneg hH_le
        have h2 : (st.HCur.toNat : ℤ) ≤ ((a * ((B.toNat - 1) / 2) ^ 2 : ℕ) : ℤ) := by
          rw [h1, hbud_eq]; exact hH_bud
        exact_mod_cast h2
      have hsq_le : Nat.sqrt st.HCur.toNat ≤ Nat.sqrt (a * ((B.toNat - 1) / 2) ^ 2) :=
        Nat.sqrt_le_sqrt hH_nat
      have hmul : st.kCur * (2 * Nat.sqrt st.HCur.toNat + 1) ≤ extractQueries a B.toNat := by
        unfold extractQueries
        have h1 := Nat.mul_le_mul hk_le (show 2 * Nat.sqrt st.HCur.toNat + 1 ≤
          2 * Nat.sqrt (a * ((B.toNat - 1) / 2) ^ 2) + 1 by omega)
        omega
      omega
    · rw [runSearch_add, runSearch_one a B hOrd hLog hne4]
      rw [ht]
      have hstep : searchStep a B st true = startExtract a B st 1 st.kCur C st.HCur := by
        simp [searchStep, hm, C]
      rw [hstep]
      have hrec : sameOuter (recordWitness a B { st with mode := 1 } (extract S_ord B st.kCur C st.HCur)) target := by
        unfold target recordWitness
        simp only [↓reduceIte]
        have hnb : nextBest = optMinInt (stateBest st) (extract S_ord B st.kCur C st.HCur) :=
          if_pos hhit
        rw [hnb]
        exact nextOrderCursor_sameOuter a B
          (by cases st.hasBest <;> rfl)
          (by cases st.hasBest <;> rfl)
          (by cases st.hasBest <;> rfl)
          (by cases hb : st.hasBest <;> simp [stateBest, optMinInt, hb])
          (by cases st.hasBest <;> rfl)
          (by cases st.hasBest <;> rfl)
          (by cases st.hasBest <;> rfl)
          (by cases st.hasBest <;> rfl)
          (by cases st.hasBest <;> rfl)
      have hrun₂' : sameOuter (runSearch a B hOrd hLog t₂ (startExtract a B st 1 st.kCur C st.HCur))
          (recordWitness a B { st with mode := 1 } (extract S_ord B st.kCur C st.HCur)) := hrun₂
      exact sameOuter_trans hrun₂' hrec

/-- Process one `(A, H)` step in `mode = 2`, returning `sameOuter` to the state after
`nextResidueCursor` with `stateBest` updated by `optMinInt` if `S_log ≠ 0`! -/
theorem runSearch_oneResidueItem {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a : ℕ) (B : ℤ) (S_ord S_log : ℕ → ℤ → ℤ → G)
    (st : SearchState) (hm : st.mode = 2) (hk_le : st.kScale ≤ a)
    (hH_le : 0 ≤ st.HCur) (hH_bud : st.HCur ≤ budget a B) (hB : 2 ≤ B) :
    let hOrd : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_ord k C H ≠ 0)
    let hLog : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_log k C H ≠ 0)
    let C := st.ACur * B ^ st.kScale
    let nextBest :=
      if S_log st.kScale C st.HCur ≠ 0 then
        optMinInt (stateBest st) ((extract S_log B st.kScale C st.HCur) % (st.ordRes : ℤ))
      else stateBest st
    let target := nextResidueCursor a B
      { st with hasBest := nextBest.isSome, bestVal := nextBest.getD 0 }
    ∃ t ≤ extractQueries a B.toNat + 1,
      sameOuter (runSearch a B hOrd hLog t st) target := by
  intro hOrd hLog C nextBest target
  have hne4 : st.mode ≠ 4 := by omega
  have hq : currentQuery B st = (true, st.kScale, C, st.HCur) := by
    simp [currentQuery, hm, C]
  by_cases hhit : S_log st.kScale C st.HCur = 0
  · refine ⟨1, by omega, ?_⟩
    rw [runSearch_one a B hOrd hLog hne4]
    have hf : (if (currentQuery B st).1 then hLog (currentQuery B st).2.1 (currentQuery B st).2.2.1 (currentQuery B st).2.2.2
        else hOrd (currentQuery B st).2.1 (currentQuery B st).2.2.1 (currentQuery B st).2.2.2) = false := by
      rw [hq]; simp [hLog, hhit]
    rw [hf]
    have hstep : searchStep a B st false = nextResidueCursor a B st := by
      simp [searchStep, hm]
    rw [hstep]
    have hnb : nextBest = stateBest st := by simp [nextBest, hhit]
    exact nextResidueCursor_sameOuter a B rfl rfl rfl
      (by rw [hnb]; cases hb : st.hasBest <;> simp [stateBest, hb]) rfl rfl rfl rfl rfl
  · have ht : (if (currentQuery B st).1 then hLog (currentQuery B st).2.1 (currentQuery B st).2.2.1 (currentQuery B st).2.2.2
        else hOrd (currentQuery B st).2.1 (currentQuery B st).2.2.1 (currentQuery B st).2.2.2) = true := by
      rw [hq]; simp [hLog, hhit]
    obtain ⟨t₂, ht₂, hrun₂⟩ := runSearch_extract a B S_ord S_log 3 (Or.inr rfl) st.kScale st C st.HCur
    refine ⟨1 + t₂, ?_, ?_⟩
    · have hH_nat : st.HCur.toNat ≤ a * ((B.toNat - 1) / 2) ^ 2 := by
        unfold budget at hH_bud
        have hBpos : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by omega)
        have hbud_eq : ((a * ((B.toNat - 1) / 2) ^ 2 : ℕ) : ℤ) = (a : ℤ) * ((B - 1) / 2) ^ 2 := by
          have hhalf : (((B.toNat - 1) / 2 : ℕ) : ℤ) = (B - 1) / 2 := by omega
          rw [Nat.cast_mul, Nat.cast_pow, hhalf]
        have h1 : (st.HCur.toNat : ℤ) = st.HCur := Int.toNat_of_nonneg hH_le
        have h2 : (st.HCur.toNat : ℤ) ≤ ((a * ((B.toNat - 1) / 2) ^ 2 : ℕ) : ℤ) := by
          rw [h1, hbud_eq]; exact hH_bud
        exact_mod_cast h2
      have hsq_le : Nat.sqrt st.HCur.toNat ≤ Nat.sqrt (a * ((B.toNat - 1) / 2) ^ 2) :=
        Nat.sqrt_le_sqrt hH_nat
      have hmul : st.kScale * (2 * Nat.sqrt st.HCur.toNat + 1) ≤ extractQueries a B.toNat := by
        unfold extractQueries
        have h1 := Nat.mul_le_mul hk_le (show 2 * Nat.sqrt st.HCur.toNat + 1 ≤
          2 * Nat.sqrt (a * ((B.toNat - 1) / 2) ^ 2) + 1 by omega)
        omega
      omega
    · rw [runSearch_add, runSearch_one a B hOrd hLog hne4]
      rw [ht]
      have hstep : searchStep a B st true = startExtract a B st 3 st.kScale C st.HCur := by
        simp [searchStep, hm, C]
      rw [hstep]
      have hrec : sameOuter (recordWitness a B { st with mode := 3 } (extract S_log B st.kScale C st.HCur)) target := by
        unfold target recordWitness
        simp only [Nat.reduceEqDiff, ↓reduceIte]
        have hnb : nextBest = optMinInt (stateBest st) (extract S_log B st.kScale C st.HCur % (st.ordRes : ℤ)) :=
          if_pos hhit
        rw [hnb]
        exact nextResidueCursor_sameOuter a B
          (by cases st.hasBest <;> rfl)
          (by cases st.hasBest <;> rfl)
          (by cases st.hasBest <;> rfl)
          (by cases hb : st.hasBest <;> simp [stateBest, optMinInt, hb])
          (by cases st.hasBest <;> rfl)
          (by cases st.hasBest <;> rfl)
          (by cases st.hasBest <;> rfl)
          (by cases st.hasBest <;> rfl)
          (by cases st.hasBest <;> rfl)
      have hrun₂' : sameOuter (runSearch a B hOrd hLog t₂ (startExtract a B st 3 st.kScale C st.HCur))
          (recordWitness a B { st with mode := 3 } (extract S_log B st.kScale C st.HCur)) := hrun₂
      exact sameOuter_trans hrun₂' hrec

/-- Helper: folding `optMinInt` over a list `l` matches updating `optMinInt` with `listMinInt` of
filtered/mapped values. -/
theorem foldl_optMinInt_append (init : Option ℤ) (l₁ l₂ : List ℤ) :
    (l₁ ++ l₂).foldl optMinInt init = l₂.foldl optMinInt (l₁.foldl optMinInt init) :=
  List.foldl_append

/-- Helper: extracting hits and mapping `f` over an interval `intRange lo hi`. -/
def orderHitsMap {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : ℕ → ℤ → ℤ → G) (B : ℤ) (l : List (ℕ × ℤ × ℤ)) : List ℤ :=
  (l.filter (fun q => decide (S q.1 (q.2.1 * B ^ q.1) q.2.2 ≠ 0))).map
    (fun q => extract S B q.1 (q.2.1 * B ^ q.1) q.2.2)

theorem orderHitsMap_append {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : ℕ → ℤ → ℤ → G) (B : ℤ) (l₁ l₂ : List (ℕ × ℤ × ℤ)) :
    orderHitsMap S B (l₁ ++ l₂) = orderHitsMap S B l₁ ++ orderHitsMap S B l₂ := by
  simp [orderHitsMap, List.filter_append, List.map_append]

theorem orderHitsMap_cons {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : ℕ → ℤ → ℤ → G) (B : ℤ) (q : ℕ × ℤ × ℤ) (l : List (ℕ × ℤ × ℤ)) :
    (orderHitsMap S B (q :: l)).foldl optMinInt init =
      (orderHitsMap S B l).foldl optMinInt
        (if S q.1 (q.2.1 * B ^ q.1) q.2.2 ≠ 0 then
          optMinInt init (extract S B q.1 (q.2.1 * B ^ q.1) q.2.2)
         else init) := by
  unfold orderHitsMap
  by_cases h : S q.1 (q.2.1 * B ^ q.1) q.2.2 = 0
  · simp [h]
  · simp [h]

def residueHitsMap {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : ℕ → ℤ → ℤ → G) (B : ℤ) (r k : ℕ) (l : List (ℤ × ℤ)) : List ℤ :=
  (l.filter (fun q => decide (S k (q.1 * B ^ k) q.2 ≠ 0))).map
    (fun q => (extract S B k (q.1 * B ^ k) q.2) % (r : ℤ))

theorem residueHitsMap_append {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : ℕ → ℤ → ℤ → G) (B : ℤ) (r k : ℕ) (l₁ l₂ : List (ℤ × ℤ)) :
    residueHitsMap S B r k (l₁ ++ l₂) = residueHitsMap S B r k l₁ ++ residueHitsMap S B r k l₂ := by
  simp [residueHitsMap, List.filter_append, List.map_append]

theorem residueHitsMap_cons {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : ℕ → ℤ → ℤ → G) (B : ℤ) (r k : ℕ) (q : ℤ × ℤ) (l : List (ℤ × ℤ)) (init : Option ℤ) :
    (residueHitsMap S B r k (q :: l)).foldl optMinInt init =
      (residueHitsMap S B r k l).foldl optMinInt
        (if S k (q.1 * B ^ k) q.2 ≠ 0 then
          optMinInt init ((extract S B k (q.1 * B ^ k) q.2) % (r : ℤ))
         else init) := by
  unfold residueHitsMap
  by_cases h : S k (q.1 * B ^ k) q.2 = 0
  · simp [h]
  · simp [h]

theorem intRange_cons_of_lt {lo hi : ℤ} (hlt : lo < hi) :
    intRange lo hi = lo :: intRange (lo + 1) hi := by
  unfold intRange
  rw [if_pos (le_of_lt hlt), if_pos (by omega : lo + 1 ≤ hi)]
  have hsz : (hi - lo).toNat + 1 = ((hi - (lo + 1)).toNat + 1) + 1 := by omega
  rw [hsz, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.cast_zero, add_zero, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro x _; omega

theorem intRange_self (x : ℤ) : intRange x x = [x] := by
  unfold intRange; rw [if_pos le_rfl]; simp

theorem budget_nonneg (a : ℕ) (B : ℤ) : 0 ≤ budget a B := by
  unfold budget
  exact mul_nonneg (Nat.cast_nonneg a) (sq_nonneg _)

/-- Scan `H' ∈ intRange st.HCur (budget a B)` in `mode = 0`. -/
theorem runSearch_orderH {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a : ℕ) (B : ℤ) (S_ord S_log : ℕ → ℤ → ℤ → G) (hB : 2 ≤ B) :
    ∀ (n : ℕ) (st : SearchState),
      st.mode = 0 → st.kCur ≤ a → 0 ≤ st.HCur → st.HCur ≤ budget a B →
      (budget a B - st.HCur).toNat = n →
      let hOrd : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_ord k C H ≠ 0)
      let hLog : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_log k C H ≠ 0)
      let items := (intRange st.HCur (budget a B)).map (fun H => (st.kCur, st.ACur, H))
      let finalBest := (orderHitsMap S_ord B items).foldl optMinInt (stateBest st)
      let target := nextOrderCursor a B
        { st with HCur := budget a B, hasBest := finalBest.isSome, bestVal := finalBest.getD 0 }
      ∃ t ≤ (n + 1) * (extractQueries a B.toNat + 1),
        sameOuter (runSearch a B hOrd hLog t st) target := by
  intro n
  induction n with
  | zero =>
    intro st hm hk hH0 hHbud hn
    have hHeq : st.HCur = budget a B := by omega
    obtain ⟨t, ht, hrun⟩ := runSearch_oneOrderItem a B S_ord S_log st hm hk hH0 hHbud hB
    refine ⟨t, by simpa using ht, ?_⟩
    refine sameOuter_trans hrun ?_
    rw [hHeq, intRange_self]
    simp only [List.map_cons, List.map_nil]
    rw [orderHitsMap_cons]
    simp only [orderHitsMap, List.filter_nil, List.map_nil, List.foldl_nil]
    exact sameOuter_refl _
  | succ n ih =>
    intro st hm hk hH0 hHbud hn
    have hHlt : st.HCur < budget a B := by omega
    obtain ⟨t₁, ht₁, hrun₁⟩ := runSearch_oneOrderItem a B S_ord S_log st hm hk hH0 hHbud hB
    set st₁ := runSearch a B (fun k C H => decide (S_ord k C H ≠ 0))
      (fun k C H => decide (S_log k C H ≠ 0)) t₁ st
    set nb := if S_ord st.kCur (st.ACur * B ^ st.kCur) st.HCur ≠ 0 then
        optMinInt (stateBest st) (extract S_ord B st.kCur (st.ACur * B ^ st.kCur) st.HCur)
      else stateBest st
    have htgt₁ : nextOrderCursor a B { st with hasBest := nb.isSome, bestVal := nb.getD 0 } =
        { st with mode := 0, HCur := st.HCur + 1, hasBest := nb.isSome, bestVal := nb.getD 0 } := by
      unfold nextOrderCursor; dsimp only; rw [if_pos hHlt]
    rw [htgt₁] at hrun₁
    rcases hrun₁ with ⟨hm1, hk1, hA1, hH1, hb1, ho1, hs1, hl1, hhl1, hlv1⟩
    simp only [] at hm1 hk1 hA1 hH1 hb1 ho1 hs1 hl1 hhl1 hlv1
    obtain ⟨t₂, ht₂, hrun₂⟩ := ih st₁ hm1 (by omega) (by omega) (by omega) (by omega)
    refine ⟨t₁ + t₂, ?_, ?_⟩
    · have : (n + 1 + 1) * (extractQueries a B.toNat + 1) =
          (extractQueries a B.toNat + 1) + (n + 1) * (extractQueries a B.toNat + 1) := by ring
      omega
    · rw [runSearch_add]
      refine sameOuter_trans hrun₂ ?_
      have hb_eq : stateBest st₁ = nb := by
        rw [hb1]; cases nb <;> simp [stateBest]
      have hrng : intRange st.HCur (budget a B) = st.HCur :: intRange (st.HCur + 1) (budget a B) :=
        intRange_cons_of_lt hHlt
      have hfold :
          (orderHitsMap S_ord B ((intRange st₁.HCur (budget a B)).map (fun H => (st₁.kCur, st₁.ACur, H)))).foldl
            optMinInt (stateBest st₁) =
          (orderHitsMap S_ord B ((intRange st.HCur (budget a B)).map (fun H => (st.kCur, st.ACur, H)))).foldl
            optMinInt (stateBest st) := by
        rw [hrng, List.map_cons, orderHitsMap_cons, hk1, hA1, hH1, hb_eq]
      set fb := (orderHitsMap S_ord B ((intRange st.HCur (budget a B)).map (fun H => (st.kCur, st.ACur, H)))).foldl
            optMinInt (stateBest st)
      exact nextOrderCursor_sameOuter a B hk1 hA1 rfl
        (by rw [hfold]; cases fb <;> simp [stateBest])
        ho1 hs1 hl1 hhl1 hlv1

/-- Scan `A' ∈ intRange st.ACur (8*a*B + 1)` and `H' ∈ intRange 0 (budget a B)` in `mode = 0`. -/
theorem runSearch_orderA {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a : ℕ) (B : ℤ) (S_ord S_log : ℕ → ℤ → ℤ → G) (hB : 2 ≤ B) :
    ∀ (n : ℕ) (st : SearchState),
      st.mode = 0 → st.kCur ≤ a → st.HCur = 0 →
      st.ACur ≤ 8 * (a : ℤ) * B + 1 →
      (8 * (a : ℤ) * B + 1 - st.ACur).toNat = n →
      let hOrd : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_ord k C H ≠ 0)
      let hLog : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_log k C H ≠ 0)
      let items := (intRange st.ACur (8 * (a : ℤ) * B + 1)).flatMap fun A =>
        (intRange 0 (budget a B)).map (fun H => (st.kCur, A, H))
      let finalBest := (orderHitsMap S_ord B items).foldl optMinInt (stateBest st)
      let target := nextOrderCursor a B
        { st with ACur := 8 * (a : ℤ) * B + 1, HCur := budget a B,
                  hasBest := finalBest.isSome, bestVal := finalBest.getD 0 }
      ∃ t ≤ (n + 1) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1),
        sameOuter (runSearch a B hOrd hLog t st) target := by
  intro n
  induction n with
  | zero =>
    intro st hm hk hH0 hAle hn
    have hAeq : st.ACur = 8 * (a : ℤ) * B + 1 := by omega
    have hbud0 : 0 ≤ budget a B := budget_nonneg a B
    obtain ⟨t, ht, hrun⟩ := runSearch_orderH a B S_ord S_log hB (budget a B).toNat st hm hk
      (by omega) (by omega) (by simp [hH0])
    refine ⟨t, by simpa using ht, ?_⟩
    refine sameOuter_trans hrun ?_
    rw [hH0, hAeq, intRange_self]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact sameOuter_refl _
  | succ n ih =>
    intro st hm hk hH0 hAle hn
    have hAlt : st.ACur < 8 * (a : ℤ) * B + 1 := by omega
    have hbud0 : 0 ≤ budget a B := budget_nonneg a B
    obtain ⟨t₁, ht₁, hrun₁⟩ := runSearch_orderH a B S_ord S_log hB (budget a B).toNat st hm hk
      (by omega) (by omega) (by simp [hH0])
    set st₁ := runSearch a B (fun k C H => decide (S_ord k C H ≠ 0))
      (fun k C H => decide (S_log k C H ≠ 0)) t₁ st
    set midBest := (orderHitsMap S_ord B ((intRange 0 (budget a B)).map (fun H => (st.kCur, st.ACur, H)))).foldl
      optMinInt (stateBest st)
    have htgt₁ : nextOrderCursor a B
        { st with HCur := budget a B, hasBest := midBest.isSome, bestVal := midBest.getD 0 } =
        { st with mode := 0, ACur := st.ACur + 1, HCur := 0,
                  hasBest := midBest.isSome, bestVal := midBest.getD 0 } := by
      unfold nextOrderCursor; dsimp only; rw [if_neg (lt_irrefl _), if_pos hAlt]
    rw [hH0] at hrun₁
    rw [htgt₁] at hrun₁
    rcases hrun₁ with ⟨hm1, hk1, hA1, hH1, hb1, ho1, hs1, hl1, hhl1, hlv1⟩
    simp only [] at hm1 hk1 hA1 hH1 hb1 ho1 hs1 hl1 hhl1 hlv1
    obtain ⟨t₂, ht₂, hrun₂⟩ := ih st₁ hm1 (by omega) hH1 (by omega) (by omega)
    refine ⟨t₁ + t₂, ?_, ?_⟩
    · have : (n + 1 + 1) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) =
          ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) +
          (n + 1) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) := by ring
      omega
    · rw [runSearch_add]
      refine sameOuter_trans hrun₂ ?_
      have hb_eq : stateBest st₁ = midBest := by
        rw [hb1]; cases midBest <;> simp [stateBest]
      have hrng : intRange st.ACur (8 * (a : ℤ) * B + 1) =
          st.ACur :: intRange (st.ACur + 1) (8 * (a : ℤ) * B + 1) :=
        intRange_cons_of_lt hAlt
      have hfold :
          (orderHitsMap S_ord B ((intRange st₁.ACur (8 * (a : ℤ) * B + 1)).flatMap fun A =>
              (intRange 0 (budget a B)).map (fun H => (st₁.kCur, A, H)))).foldl
            optMinInt (stateBest st₁) =
          (orderHitsMap S_ord B ((intRange st.ACur (8 * (a : ℤ) * B + 1)).flatMap fun A =>
              (intRange 0 (budget a B)).map (fun H => (st.kCur, A, H)))).foldl
            optMinInt (stateBest st) := by
        rw [hrng, List.flatMap_cons, orderHitsMap_append, foldl_optMinInt_append, hk1, hA1, hb_eq]
      set fb := (orderHitsMap S_ord B ((intRange st.ACur (8 * (a : ℤ) * B + 1)).flatMap fun A =>
              (intRange 0 (budget a B)).map (fun H => (st.kCur, A, H)))).foldl
            optMinInt (stateBest st)
      exact nextOrderCursor_sameOuter a B hk1 rfl rfl
        (by rw [hfold]; cases fb <;> simp [stateBest])
        ho1 hs1 hl1 hhl1 hlv1

/-- Scan `k' ∈ [st.kCur, a]` in `mode = 0`, transitioning to `mode = 2`! -/
theorem runSearch_orderK {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a : ℕ) (B : ℤ) (S_ord S_log : ℕ → ℤ → ℤ → G) (ha : 1 ≤ a) (hB : 2 ≤ B) :
    ∀ (n : ℕ) (st : SearchState),
      st.mode = 0 → 1 ≤ st.kCur → st.kCur ≤ a → a - st.kCur = n →
      st.ACur = 4 * (a : ℤ) → st.HCur = 0 →
      let hOrd : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_ord k C H ≠ 0)
      let hLog : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_log k C H ≠ 0)
      let ks := (List.range (n + 1)).map (fun j => st.kCur + j)
      let items := ks.flatMap fun k =>
        (intRange (4 * (a : ℤ)) (8 * (a : ℤ) * B + 1)).flatMap fun A =>
          (intRange 0 (budget a B)).map (fun H => (k, A, H))
      let finalBest := (orderHitsMap S_ord B items).foldl optMinInt (stateBest st)
      let r : ℕ := match finalBest with | some v => v.toNat | none => 0
      let kS : ℕ := findScale a B (r : ℤ)
      let lC : ℤ := lastCenter (r : ℤ) B kS
      let target : SearchState :=
        { st with mode := 2, kCur := a, ACur := 0, HCur := 0, hasBest := false, bestVal := 0,
                  ordRes := r, kScale := kS, lastC := lC }
      ∃ t ≤ (n + 1) * (8 * a * B.toNat + 2) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1),
        sameOuter (runSearch a B hOrd hLog t st) target := by
  intro n
  have hBnat : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by omega)
  have hAle4 : 4 * (a : ℤ) ≤ 8 * (a : ℤ) * B + 1 := by nlinarith
  have hAcnt : (8 * (a : ℤ) * B + 1 - 4 * (a : ℤ)).toNat + 1 ≤ 8 * a * B.toNat + 2 := by
    have hmul : (8 * (a : ℤ) * B) = ((8 * a * B.toNat : ℕ) : ℤ) := by
      push_cast; rw [hBnat]
    omega
  induction n with
  | zero =>
    intro st hm hk1 hka hn hA hH
    have hkeq : st.kCur = a := by omega
    obtain ⟨t, ht, hrun⟩ := runSearch_orderA a B S_ord S_log hB
      (8 * (a : ℤ) * B + 1 - 4 * (a : ℤ)).toNat st hm hka hH (by omega) (by rw [hA])
    refine ⟨t, ?_, ?_⟩
    · have hmul : ((8 * (a : ℤ) * B + 1 - 4 * (a : ℤ)).toNat + 1) *
          ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) ≤
          1 * (8 * a * B.toNat + 2) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) := by
        simp only [one_mul]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hAcnt)
      exact ht.trans hmul
    · refine sameOuter_trans hrun ?_
      rw [hA, hkeq]
      have hlist1 : (((List.range 1).map (fun j => a + j)).flatMap fun k =>
          (intRange (4 * (a : ℤ)) (8 * (a : ℤ) * B + 1)).flatMap fun A =>
            (intRange 0 (budget a B)).map (fun H => (k, A, H))) =
          ((intRange (4 * (a : ℤ)) (8 * (a : ℤ) * B + 1)).flatMap fun A =>
            (intRange 0 (budget a B)).map (fun H => (a, A, H))) := by
        simp
      rw [hlist1]
      unfold nextOrderCursor; dsimp only
      rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
      set fb := (orderHitsMap S_ord B ((intRange (4 * (a : ℤ)) (8 * (a : ℤ) * B + 1)).flatMap fun A =>
        (intRange 0 (budget a B)).map (fun H => (a, A, H)))).foldl optMinInt (stateBest st)
      have hrb : (if fb.isSome = true then (fb.getD 0).toNat else 0) =
          match fb with | some v => v.toNat | none => 0 := by cases fb <;> rfl
      refine ⟨rfl, rfl, rfl, rfl, rfl, hrb, ?_, ?_, rfl, rfl⟩
      · rw [hrb]
      · rw [hrb]
  | succ n ih =>
    intro st hm hk1 hka hn hA hH
    have hklt : st.kCur < a := by omega
    obtain ⟨t₁, ht₁, hrun₁⟩ := runSearch_orderA a B S_ord S_log hB
      (8 * (a : ℤ) * B + 1 - 4 * (a : ℤ)).toNat st hm hka hH (by omega) (by rw [hA])
    set st₁ := runSearch a B (fun k C H => decide (S_ord k C H ≠ 0))
      (fun k C H => decide (S_log k C H ≠ 0)) t₁ st
    set midBest := (orderHitsMap S_ord B ((intRange (4 * (a : ℤ)) (8 * (a : ℤ) * B + 1)).flatMap fun A =>
      (intRange 0 (budget a B)).map (fun H => (st.kCur, A, H)))).foldl optMinInt (stateBest st)
    have htgt₁ : nextOrderCursor a B
        { st with ACur := 8 * (a : ℤ) * B + 1, HCur := budget a B,
                  hasBest := midBest.isSome, bestVal := midBest.getD 0 } =
        { st with mode := 0, kCur := st.kCur + 1, ACur := 4 * (a : ℤ), HCur := 0,
                  hasBest := midBest.isSome, bestVal := midBest.getD 0 } := by
      unfold nextOrderCursor; dsimp only
      rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_pos hklt]
    rw [hA] at hrun₁
    rw [htgt₁] at hrun₁
    rcases hrun₁ with ⟨hm1, hk1', hA1, hH1, hb1, ho1, hs1, hl1, hhl1, hlv1⟩
    simp only [] at hm1 hk1' hA1 hH1 hb1 ho1 hs1 hl1 hhl1 hlv1
    obtain ⟨t₂, ht₂, hrun₂⟩ := ih st₁ hm1 (by omega) (by omega) (by omega) hA1 hH1
    refine ⟨t₁ + t₂, ?_, ?_⟩
    · have ht1' : t₁ ≤ (8 * a * B.toNat + 2) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) :=
        ht₁.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hAcnt))
      have hsum : (n + 1 + 1) * (8 * a * B.toNat + 2) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) =
          (8 * a * B.toNat + 2) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) +
          (n + 1) * (8 * a * B.toNat + 2) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) := by ring
      omega
    · rw [runSearch_add]
      refine sameOuter_trans hrun₂ ?_
      have hb_eq : stateBest st₁ = midBest := by
        rw [hb1]; cases midBest <;> simp [stateBest]
      have hks : (List.range (n + 1 + 1)).map (fun j => st.kCur + j) =
          st.kCur :: (List.range (n + 1)).map (fun j => st₁.kCur + j) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [add_zero, Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro j _; omega
      have hfold :
          (orderHitsMap S_ord B (((List.range (n + 1)).map (fun j => st₁.kCur + j)).flatMap fun k =>
            (intRange (4 * (a : ℤ)) (8 * (a : ℤ) * B + 1)).flatMap fun A =>
              (intRange 0 (budget a B)).map (fun H => (k, A, H)))).foldl optMinInt (stateBest st₁) =
          (orderHitsMap S_ord B (((List.range (n + 1 + 1)).map (fun j => st.kCur + j)).flatMap fun k =>
            (intRange (4 * (a : ℤ)) (8 * (a : ℤ) * B + 1)).flatMap fun A =>
              (intRange 0 (budget a B)).map (fun H => (k, A, H)))).foldl optMinInt (stateBest st) := by
        rw [hks, List.flatMap_cons, orderHitsMap_append, foldl_optMinInt_append, hb_eq]
      change sameOuter
        { st₁ with mode := 2, kCur := a, ACur := 0, HCur := 0, hasBest := false, bestVal := 0,
                   ordRes := _, kScale := _, lastC := _ }
        { st with mode := 2, kCur := a, ACur := 0, HCur := 0, hasBest := false, bestVal := 0,
                  ordRes := _, kScale := _, lastC := _ }
      rw [hfold]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hhl1, hlv1⟩

/-- Full order scan from `initLargeState a` reaches `mode = 2` with `ordRes = largeOrder S_ord a B`! -/
theorem runSearch_orderScan {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a : ℕ) (B : ℤ) (S_ord S_log : ℕ → ℤ → ℤ → G) (ha : 1 ≤ a) (hB : 2 ≤ B) :
    let hOrd : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_ord k C H ≠ 0)
    let hLog : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_log k C H ≠ 0)
    let r := largeOrder S_ord a B
    let kS := findScale a B (r : ℤ)
    let lC := lastCenter (r : ℤ) B kS
    let s0 := initLargeState a
    let target : SearchState :=
      { s0 with
        mode := 2
        kCur := a
        ACur := 0
        HCur := 0
        hasBest := false
        bestVal := 0
        ordRes := r
        kScale := kS
        lastC := lC }
    ∃ t ≤ a * (8 * a * B.toNat + 2) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1),
      sameOuter (runSearch a B hOrd hLog t (initLargeState a)) target := by
  obtain ⟨t, ht, hrun⟩ := runSearch_orderK a B S_ord S_log ha hB (a - 1) (initLargeState a)
    rfl le_rfl ha rfl rfl rfl
  have ha1 : a - 1 + 1 = a := by omega
  rw [ha1] at ht hrun
  refine ⟨t, ht, ?_⟩
  refine sameOuter_trans hrun ?_
  have hord_list : ((List.range a).map (fun j => 1 + j)).flatMap (fun k =>
      (intRange (4 * (a : ℤ)) (8 * (a : ℤ) * B + 1)).flatMap fun A =>
        (intRange 0 (budget a B)).map (fun H => (k, A, H))) = orderList a B := by
    unfold orderList
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro j _
    have : 1 + j = j + 1 := by omega
    rw [this]
  have hst0 : stateBest (initLargeState a) = none := rfl
  have hfold_eq : (orderHitsMap S_ord B (orderList a B)).foldl optMinInt none =
      listMinInt (orderHitsMap S_ord B (orderList a B)) :=
    foldl_optMinInt_eq_listMinInt none _
  have h1 : (initLargeState a).kCur = 1 := rfl
  change sameOuter
    { (initLargeState a) with
      mode := 2, kCur := a, ACur := 0, HCur := 0, hasBest := false, bestVal := 0,
      ordRes := _, kScale := _, lastC := _ }
    { (initLargeState a) with
      mode := 2, kCur := a, ACur := 0, HCur := 0, hasBest := false, bestVal := 0,
      ordRes := largeOrder S_ord a B, kScale := findScale a B ↑(largeOrder S_ord a B),
      lastC := lastCenter (↑(largeOrder S_ord a B)) B (findScale a B ↑(largeOrder S_ord a B)) }
  rw [h1, hord_list, hst0, hfold_eq]
  exact sameOuter_refl _

/-- Scan `H' ∈ intRange st.HCur (budget a B)` in `mode = 2`. -/
theorem runSearch_residueH {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a : ℕ) (B : ℤ) (S_ord S_log : ℕ → ℤ → ℤ → G) (hB : 2 ≤ B) :
    ∀ (n : ℕ) (st : SearchState),
      st.mode = 2 → st.kScale ≤ a → 0 ≤ st.HCur → st.HCur ≤ budget a B →
      (budget a B - st.HCur).toNat = n →
      let hOrd : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_ord k C H ≠ 0)
      let hLog : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_log k C H ≠ 0)
      let items := (intRange st.HCur (budget a B)).map (fun H => (st.ACur, H))
      let finalBest := (residueHitsMap S_log B st.ordRes st.kScale items).foldl optMinInt (stateBest st)
      let target := nextResidueCursor a B
        { st with HCur := budget a B, hasBest := finalBest.isSome, bestVal := finalBest.getD 0 }
      ∃ t ≤ (n + 1) * (extractQueries a B.toNat + 1),
        sameOuter (runSearch a B hOrd hLog t st) target := by
  intro n
  induction n with
  | zero =>
    intro st hm hk hH0 hHbud hn
    have hHeq : st.HCur = budget a B := by omega
    obtain ⟨t, ht, hrun⟩ := runSearch_oneResidueItem a B S_ord S_log st hm hk hH0 hHbud hB
    refine ⟨t, by simpa using ht, ?_⟩
    refine sameOuter_trans hrun ?_
    rw [hHeq, intRange_self]
    simp only [List.map_cons, List.map_nil]
    rw [residueHitsMap_cons]
    simp only [residueHitsMap, List.filter_nil, List.map_nil, List.foldl_nil]
    exact sameOuter_refl _
  | succ n ih =>
    intro st hm hk hH0 hHbud hn
    have hHlt : st.HCur < budget a B := by omega
    obtain ⟨t₁, ht₁, hrun₁⟩ := runSearch_oneResidueItem a B S_ord S_log st hm hk hH0 hHbud hB
    set st₁ := runSearch a B (fun k C H => decide (S_ord k C H ≠ 0))
      (fun k C H => decide (S_log k C H ≠ 0)) t₁ st
    set nb := if S_log st.kScale (st.ACur * B ^ st.kScale) st.HCur ≠ 0 then
        optMinInt (stateBest st) ((extract S_log B st.kScale (st.ACur * B ^ st.kScale) st.HCur) % (st.ordRes : ℤ))
      else stateBest st
    have htgt₁ : nextResidueCursor a B { st with hasBest := nb.isSome, bestVal := nb.getD 0 } =
        { st with mode := 2, HCur := st.HCur + 1, hasBest := nb.isSome, bestVal := nb.getD 0 } := by
      unfold nextResidueCursor; dsimp only; rw [if_pos hHlt]
    rw [htgt₁] at hrun₁
    rcases hrun₁ with ⟨hm1, hk1, hA1, hH1, hb1, ho1, hs1, hl1, hhl1, hlv1⟩
    simp only [] at hm1 hk1 hA1 hH1 hb1 ho1 hs1 hl1 hhl1 hlv1
    obtain ⟨t₂, ht₂, hrun₂⟩ := ih st₁ hm1 (by omega) (by omega) (by omega) (by omega)
    refine ⟨t₁ + t₂, ?_, ?_⟩
    · have : (n + 1 + 1) * (extractQueries a B.toNat + 1) =
          (extractQueries a B.toNat + 1) + (n + 1) * (extractQueries a B.toNat + 1) := by ring
      omega
    · rw [runSearch_add]
      refine sameOuter_trans hrun₂ ?_
      have hb_eq : stateBest st₁ = nb := by
        rw [hb1]; cases nb <;> simp [stateBest]
      have hrng : intRange st.HCur (budget a B) = st.HCur :: intRange (st.HCur + 1) (budget a B) :=
        intRange_cons_of_lt hHlt
      have hfold :
          (residueHitsMap S_log B st₁.ordRes st₁.kScale
              ((intRange st₁.HCur (budget a B)).map (fun H => (st₁.ACur, H)))).foldl
            optMinInt (stateBest st₁) =
          (residueHitsMap S_log B st.ordRes st.kScale
              ((intRange st.HCur (budget a B)).map (fun H => (st.ACur, H)))).foldl
            optMinInt (stateBest st) := by
        rw [hrng, List.map_cons, residueHitsMap_cons, hA1, hH1, ho1, hs1, hb_eq]
      set fb := (residueHitsMap S_log B st.ordRes st.kScale
              ((intRange st.HCur (budget a B)).map (fun H => (st.ACur, H)))).foldl
            optMinInt (stateBest st)
      exact nextResidueCursor_sameOuter a B hk1 hA1 rfl
        (by rw [hfold]; cases fb <;> simp [stateBest])
        ho1 hs1 hl1 hhl1 hlv1

/-- Scan `A' ∈ intRange st.ACur st.lastC` in `mode = 2`, terminating in `mode = 4`! -/
theorem runSearch_residueA {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a : ℕ) (B : ℤ) (S_ord S_log : ℕ → ℤ → ℤ → G) (hB : 2 ≤ B) :
    ∀ (n : ℕ) (st : SearchState),
      st.mode = 2 → st.kScale ≤ a → st.HCur = 0 → st.ACur ≤ st.lastC →
      (st.lastC - st.ACur).toNat = n →
      let hOrd : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_ord k C H ≠ 0)
      let hLog : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_log k C H ≠ 0)
      let items := (intRange st.ACur st.lastC).flatMap fun A =>
        (intRange 0 (budget a B)).map (fun H => (A, H))
      let finalBest := (residueHitsMap S_log B st.ordRes st.kScale items).foldl optMinInt (stateBest st)
      let target : SearchState :=
        { st with
          mode := 4
          ACur := st.lastC
          HCur := budget a B
          hasBest := finalBest.isSome
          bestVal := finalBest.getD 0
          hasLog := finalBest.isSome
          logVal := if finalBest.isSome then (finalBest.getD 0).toNat else 0 }
      ∃ t ≤ (n + 1) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1),
        sameOuter (runSearch a B hOrd hLog t st) target := by
  intro n
  induction n with
  | zero =>
    intro st hm hk hH0 hAle hn
    have hAeq : st.ACur = st.lastC := by omega
    have hbud0 : 0 ≤ budget a B := budget_nonneg a B
    obtain ⟨t, ht, hrun⟩ := runSearch_residueH a B S_ord S_log hB (budget a B).toNat st hm hk
      (by omega) (by omega) (by simp [hH0])
    refine ⟨t, by simpa using ht, ?_⟩
    refine sameOuter_trans hrun ?_
    rw [hH0, hAeq, intRange_self]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold nextResidueCursor; dsimp only
    rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
    exact sameOuter_refl _
  | succ n ih =>
    intro st hm hk hH0 hAle hn
    have hAlt : st.ACur < st.lastC := by omega
    have hbud0 : 0 ≤ budget a B := budget_nonneg a B
    obtain ⟨t₁, ht₁, hrun₁⟩ := runSearch_residueH a B S_ord S_log hB (budget a B).toNat st hm hk
      (by omega) (by omega) (by simp [hH0])
    set st₁ := runSearch a B (fun k C H => decide (S_ord k C H ≠ 0))
      (fun k C H => decide (S_log k C H ≠ 0)) t₁ st
    set midBest := (residueHitsMap S_log B st.ordRes st.kScale
      ((intRange 0 (budget a B)).map (fun H => (st.ACur, H)))).foldl optMinInt (stateBest st)
    have htgt₁ : nextResidueCursor a B
        { st with HCur := budget a B, hasBest := midBest.isSome, bestVal := midBest.getD 0 } =
        { st with mode := 2, ACur := st.ACur + 1, HCur := 0,
                  hasBest := midBest.isSome, bestVal := midBest.getD 0 } := by
      unfold nextResidueCursor; dsimp only; rw [if_neg (lt_irrefl _), if_pos hAlt]
    rw [hH0] at hrun₁
    rw [htgt₁] at hrun₁
    rcases hrun₁ with ⟨hm1, hk1, hA1, hH1, hb1, ho1, hs1, hl1, hhl1, hlv1⟩
    simp only [] at hm1 hk1 hA1 hH1 hb1 ho1 hs1 hl1 hhl1 hlv1
    obtain ⟨t₂, ht₂, hrun₂⟩ := ih st₁ hm1 (by omega) hH1 (by omega) (by omega)
    refine ⟨t₁ + t₂, ?_, ?_⟩
    · have : (n + 1 + 1) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) =
          ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) +
          (n + 1) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) := by ring
      omega
    · rw [runSearch_add]
      refine sameOuter_trans hrun₂ ?_
      have hb_eq : stateBest st₁ = midBest := by
        rw [hb1]; cases midBest <;> simp [stateBest]
      have hrng : intRange st.ACur st.lastC = st.ACur :: intRange (st.ACur + 1) st.lastC :=
        intRange_cons_of_lt hAlt
      have hfold :
          (residueHitsMap S_log B st₁.ordRes st₁.kScale
              ((intRange st₁.ACur st₁.lastC).flatMap fun A =>
                (intRange 0 (budget a B)).map (fun H => (A, H)))).foldl
            optMinInt (stateBest st₁) =
          (residueHitsMap S_log B st.ordRes st.kScale
              ((intRange st.ACur st.lastC).flatMap fun A =>
                (intRange 0 (budget a B)).map (fun H => (A, H)))).foldl
            optMinInt (stateBest st) := by
        rw [hrng, List.flatMap_cons, residueHitsMap_append, foldl_optMinInt_append,
          hA1, ho1, hs1, hl1, hb_eq]
      change sameOuter
        { st₁ with
          mode := 4, ACur := st₁.lastC, HCur := budget a B,
          hasBest := _, bestVal := _, hasLog := _, logVal := _ }
        { st with
          mode := 4, ACur := st.lastC, HCur := budget a B,
          hasBest := _, bestVal := _, hasLog := _, logVal := _ }
      rw [hfold]
      exact ⟨rfl, hk1, hl1, rfl, rfl, ho1, hs1, hl1, rfl, rfl⟩

theorem runSearch_of_mode4 (a : ℕ) (B : ℤ) (hOrd hLog : ℕ → ℤ → ℤ → Bool)
    {st : SearchState} (hm : st.mode = 4) (t : ℕ) :
    runSearch a B hOrd hLog t st = st := by
  cases t with
  | zero => rfl
  | succ t => simp [runSearch, hm]

theorem findScale_le_a (a : ℕ) (B r : ℤ) (ha : 1 ≤ a) : findScale a B r ≤ a := by
  unfold findScale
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
  · dsimp only; rw [h1]; exact ha
  · simp only [List.mem_filter, List.mem_map, List.mem_range] at hm
    obtain ⟨⟨u, hu, hu_eq⟩, _⟩ := hm
    dsimp only
    omega

/-- **Master Equivalence Theorem (`runSearch_eq_large`)**:
Running the query-driven state machine `runSearch` for `queryLimit a B.toNat` steps from
`initLargeState a` terminates in `mode = 4` and extracts `(largeOrder S_ord a B, largeLog S_log a B r kScale)`,
matching `SphereSearch.sphereOdd` on the large-order branch! -/
theorem runSearch_eq_large {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (a : ℕ) (B : ℤ) (S_ord S_log : ℕ → ℤ → ℤ → G)
    (ha : 1 ≤ a) (hB : 2 ≤ B)
    (hord_bound : (largeOrder S_ord a B : ℤ) < 8 * (a : ℤ) * B ^ a) :
    let hOrd : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_ord k C H ≠ 0)
    let hLog : ℕ → ℤ → ℤ → Bool := fun k C H => decide (S_log k C H ≠ 0)
    let r := largeOrder S_ord a B
    let kS := findScale a B (r : ℤ)
    let stFinal := runSearch a B hOrd hLog (queryLimit a B.toNat) (initLargeState a)
    stFinal.mode = 4 ∧ extractAnswer stFinal = (r, largeLog S_log a B r kS) := by
  intro hOrd hLog r kS stFinal
  obtain ⟨t₁, ht₁, hrun₁⟩ := runSearch_orderScan a B S_ord S_log ha hB
  set st₁ := runSearch a B hOrd hLog t₁ (initLargeState a)
  rcases hrun₁ with ⟨hm1, hk1, hA1, hH1, hb1, ho1, hs1, hl1, hhl1, hlv1⟩
  simp only [] at hm1 hk1 hA1 hH1 hb1 ho1 hs1 hl1 hhl1 hlv1
  change st₁.ordRes = r at ho1
  change st₁.kScale = kS at hs1
  change st₁.lastC = lastCenter (r : ℤ) B kS at hl1
  change stateBest st₁ = none at hb1
  have hkS_le : kS ≤ a := findScale_le_a a B (r : ℤ) ha
  have hBk_pos : 0 < B ^ kS := pow_pos (by omega) kS
  have hlC_nonneg : 0 ≤ lastCenter (r : ℤ) B kS := by
    unfold lastCenter
    exact Int.ediv_nonneg (by omega) hBk_pos.le
  -- Also prove `lastCenter (r : ℤ) B kS ≤ 8 * a * B`:
  have hlC_le : lastCenter (r : ℤ) B kS ≤ 8 * (a : ℤ) * B := by
    have hr_lt : (r : ℤ) < 8 * (a : ℤ) * B ^ (kS + 1) := by
      by_cases hka : kS < a
      · by_contra hge
        push Not at hge
        -- Then `kS + 1` is in the filtered list of `findScale`, contradicting `findScale = kS`!
        let ks := ((List.range a).map (· + 1)).filter (fun k => decide (8 * (a : ℤ) * B ^ k ≤ (r : ℤ)))
        have hmem1 : kS + 1 ∈ ks := by
          simp only [ks, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
          exact ⟨⟨kS, hka, rfl⟩, hge⟩
        have hmax : ∀ (l : List ℕ) (init : ℕ), ∀ x ∈ l, x ≤ l.foldl max init := by
          intro l
          induction l with
          | nil => intro _ _ hx; cases hx
          | cons y ys ih =>
            intro init x hx
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp hx with rfl | hys
            · have hinit_le : ∀ (m : List ℕ) (u : ℕ), u ≤ m.foldl max u := by
                intro m; induction m with
                | nil => intro u; exact le_rfl
                | cons z zs ih2 => intro u; simp only [List.foldl_cons]; exact (le_max_left _ _).trans (ih2 _)
              exact (le_max_right init x).trans (hinit_le ys _)
            · exact ih _ x hys
        have hle := hmax ks 1 (kS + 1) hmem1
        change kS + 1 ≤ kS at hle
        omega
      · have hkeq : kS = a := by omega
        rw [hkeq]
        have hB1 : B ^ a ≤ B ^ (a + 1) := by
          rw [pow_succ]; nlinarith [pow_pos (by omega : (0 : ℤ) < B) a]
        nlinarith
    unfold lastCenter
    rw [Int.ediv_le_iff_le_mul hBk_pos]
    have hmul : 8 * (a : ℤ) * B * B ^ kS = 8 * (a : ℤ) * B ^ (kS + 1) := by
      rw [pow_succ]; ring
    linarith
  obtain ⟨t₂, ht₂, hrun₂⟩ := runSearch_residueA a B S_ord S_log hB (lastCenter (r : ℤ) B kS).toNat
    st₁ hm1 (by omega) hH1 (by omega) (by rw [hA1, hl1, sub_zero])
  -- Bound `t₁ + t₂ ≤ queryLimit a B.toNat`:
  have hBnat : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by omega)
  have hbud_eq : (budget a B).toNat = a * ((B.toNat - 1) / 2) ^ 2 := by
    unfold budget
    have hhalf : (((B.toNat - 1) / 2 : ℕ) : ℤ) = (B - 1) / 2 := by omega
    have hcast : ((a * ((B.toNat - 1) / 2) ^ 2 : ℕ) : ℤ) = (a : ℤ) * ((B - 1) / 2) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_pow, hhalf]
    omega
  have hlC_nat : (lastCenter (r : ℤ) B kS).toNat + 1 ≤ 8 * a * B.toNat + 2 := by
    have hmul : 8 * (a : ℤ) * B = ((8 * a * B.toNat : ℕ) : ℤ) := by push_cast; rw [hBnat]
    omega
  have ht_le : t₁ + t₂ ≤ queryLimit a B.toNat := by
    unfold queryLimit
    dsimp only
    rw [← hbud_eq]
    have ht₂' : t₂ ≤ (8 * a * B.toNat + 2) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) :=
      ht₂.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlC_nat))
    have hsum : a * (8 * a * B.toNat + 2) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) +
        (8 * a * B.toNat + 2) * ((budget a B).toNat + 1) * (extractQueries a B.toNat + 1) =
        (a * (8 * a * B.toNat + 2) * ((budget a B).toNat + 1) +
          (8 * a * B.toNat + 2) * ((budget a B).toNat + 1)) * (extractQueries a B.toNat + 1) := by ring
    omega
  have hstFinal : stFinal = runSearch a B hOrd hLog (t₁ + t₂) (initLargeState a) := by
    have hsplit : queryLimit a B.toNat = (t₁ + t₂) + (queryLimit a B.toNat - (t₁ + t₂)) := by omega
    conv_lhs => unfold stFinal; rw [hsplit, runSearch_add]
    have hm4 : (runSearch a B hOrd hLog (t₁ + t₂) (initLargeState a)).mode = 4 := by
      rw [runSearch_add]
      exact hrun₂.1
    exact runSearch_of_mode4 a B hOrd hLog hm4 _
  rw [hstFinal, runSearch_add]
  rcases hrun₂ with ⟨hm4, _, _, _, _, ho4, _, _, hhl4, hlv4⟩
  refine ⟨hm4, ?_⟩
  unfold extractAnswer largeLog
  rw [ho4, ho1, hhl4, hlv4]
  dsimp only
  have hres_eq : (intRange st₁.ACur st₁.lastC).flatMap (fun A =>
      (intRange 0 (budget a B)).map (fun H => (A, H))) = residueList a B (r : ℤ) kS := by
    rw [hA1, hl1]; rfl
  rw [hres_eq, ho1, hs1, hb1]
  have hfold_res : (residueHitsMap S_log B r kS (residueList a B (↑r) kS)).foldl optMinInt none =
      listMinInt (residueHitsMap S_log B r kS (residueList a B (↑r) kS)) :=
    foldl_optMinInt_eq_listMinInt none _
  rw [hfold_res]
  change (r, if (listMinInt (residueHitsMap S_log B r kS (residueList a B (↑r) kS))).isSome = true then
      some (if (listMinInt (residueHitsMap S_log B r kS (residueList a B (↑r) kS))).isSome = true then
          ((listMinInt (residueHitsMap S_log B r kS (residueList a B (↑r) kS))).getD 0).toNat
        else 0)
    else none) =
    (r, match listMinInt (residueHitsMap S_log B r kS (residueList a B (↑r) kS)) with
        | some v => some v.toNat | none => none)
  cases listMinInt (residueHitsMap S_log B r kS (residueList a B (↑r) kS)) <;> rfl

/-! ## Section 3: Universal Invariant & State-Width Bound Along `searchStep` -/

/-- Phase-1 magnitude bound `M₁` (covers `order` scan, `ordRes`, and `lastC`). -/
def stateM1 (a B : ℕ) : ℕ :=
  (8 * a * B + 1 + a * (a * B)) * B ^ a + 4

/-- Phase-2 magnitude bound `M₂` (covers all fields in all modes). -/
def stateM2 (a B : ℕ) : ℕ :=
  (stateM1 a B + 1 + a * (a * B)) * B ^ a + 4

/-- Uniform invariant maintained by EVERY `searchStep` (for ANY sequence of Boolean oracle answers!).
Guarantees `kCur, extK, kScale ≤ a` AND polynomial bit-width `O(a * B.size)`! -/
structure ValidState (a : ℕ) (B : ℤ) (st : SearchState) : Prop where
  mode_le : st.mode ≤ 4
  kCur_le : st.kCur ≤ a
  extK_le : st.extK ≤ a
  extK_pos : (st.mode = 1 ∨ st.mode = 3) → 1 ≤ st.extK
  kScale_le : st.kScale ≤ a
  HCur_nonneg : 0 ≤ st.HCur
  HCur_le : st.HCur ≤ budget a B
  extH_nonneg : 0 ≤ st.extH
  extH_le : st.extH ≤ budget a B
  extRLim_nonneg : 0 ≤ st.extRLim
  extRLim_sq : st.extRLim ^ 2 ≤ st.extH
  extU_lo : -st.extRLim ≤ st.extU
  extU_hi : st.extU ≤ st.extRLim
  ordRes_bound : st.ordRes ≤ stateM1 a B.toNat
  lastC_nonneg : 0 ≤ st.lastC
  lastC_bound : st.lastC.natAbs ≤ stateM1 a B.toNat
  logVal_bound : st.logVal ≤ stateM2 a B.toNat
  -- Phase-dependent bounds:
  ACur_p1 : (st.mode = 0 ∨ st.mode = 1) → st.ACur.natAbs ≤ 8 * a * B.toNat + 1
  ACur_p2 : (st.mode = 2 ∨ st.mode = 3 ∨ st.mode = 4) → st.ACur.natAbs ≤ stateM1 a B.toNat
  bestVal_p1 : (st.mode = 0 ∨ st.mode = 1) → st.bestVal.natAbs ≤ stateM1 a B.toNat
  bestVal_p2 : (st.mode = 2 ∨ st.mode = 3 ∨ st.mode = 4) → st.bestVal.natAbs ≤ stateM2 a B.toNat
  extC_p1 : st.mode = 1 →
    st.extC.natAbs ≤ (8 * a * B.toNat + 1 + (a - st.extK) * (a * B.toNat)) * B.toNat ^ a
  extC_p2 : st.mode = 3 →
    st.extC.natAbs ≤ (stateM1 a B.toNat + (a - st.extK) * (a * B.toNat)) * B.toNat ^ a
  extC_all : st.extC.natAbs ≤ stateM2 a B.toNat

private theorem stateM1_le_stateM2 (a B : ℕ) (hB : 2 ≤ B) : stateM1 a B ≤ stateM2 a B := by
  unfold stateM2
  have h1 : 1 ≤ B ^ a := Nat.one_le_pow a B (by omega)
  have h2 : stateM1 a B * 1 ≤ (stateM1 a B + 1 + a * (a * B)) * B ^ a :=
    Nat.mul_le_mul (by omega) h1
  omega

private theorem sqrt_budget_le (a : ℕ) {B : ℤ} (hB : 2 ≤ B) (H : ℤ) (hH0 : 0 ≤ H) (hH : H ≤ budget a B) :
    Nat.sqrt H.toNat ≤ a * B.toNat := by
  have hBcast : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by omega)
  have hhalf : (B - 1) / 2 ≤ B := by omega
  have hhalf0 : 0 ≤ (B - 1) / 2 := by omega
  have hsq : ((B - 1) / 2) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hhalf0 hhalf 2
  have hH_le : H.toNat ≤ (a * B.toNat) * (a * B.toNat) := by
    have h1 : (H.toNat : ℤ) ≤ (a : ℤ) * B ^ 2 := by
      have : H ≤ (a : ℤ) * B ^ 2 := hH.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg a))
      omega
    have h2 : (a : ℤ) * B ^ 2 ≤ ((a * B.toNat) * (a * B.toNat) : ℕ) := by
      have ha2 : a ≤ a * a := Nat.le_mul_self a
      have hB2 : B ^ 2 = ((B.toNat ^ 2 : ℕ) : ℤ) := by rw [Nat.cast_pow, hBcast]
      rw [hB2]
      have hnat : a * B.toNat ^ 2 ≤ (a * B.toNat) * (a * B.toNat) := by
        calc a * B.toNat ^ 2 ≤ (a * a) * B.toNat ^ 2 := Nat.mul_le_mul_right _ ha2
          _ = (a * B.toNat) * (a * B.toNat) := by ring
      exact_mod_cast hnat
    exact_mod_cast h1.trans h2
  exact (Nat.sqrt_le_sqrt hH_le).trans (by rw [Nat.sqrt_eq])

theorem validState_init (a : ℕ) (B : ℤ) (ha : 1 ≤ a) (hB : 2 ≤ B) :
    ValidState a B (initLargeState a) := by
  have hbud0 : 0 ≤ budget a B := budget_nonneg a B
  refine ⟨by simp [initLargeState], ha, by simp [initLargeState], by simp [initLargeState], ha,
    by simp [initLargeState], hbud0, by simp [initLargeState], hbud0,
    by simp [initLargeState], by simp [initLargeState],
    by simp [initLargeState], by simp [initLargeState],
    by simp [initLargeState], by simp [initLargeState], by simp [initLargeState],
    by simp [initLargeState], ?_, by simp [initLargeState],
    by simp [initLargeState], by simp [initLargeState],
    by simp [initLargeState], by simp [initLargeState], by simp [initLargeState]⟩
  intro _
  simp only [initLargeState]
  have h4a : (4 * (a : ℤ)).natAbs = 4 * a := by omega
  rw [h4a]
  have hBnat : 2 ≤ B.toNat := by omega
  nlinarith

private theorem validState_nextOrderCursor (a : ℕ) (B : ℤ) (ha : 1 ≤ a) (hB : 2 ≤ B)
    {st : SearchState} (hv : ValidState a B st) (hm : st.mode = 0 ∨ st.mode = 1) :
    ValidState a B (nextOrderCursor a B st) := by
  have hbud0 : 0 ≤ budget a B := budget_nonneg a B
  have hBnat : 2 ≤ B.toNat := by omega
  have hBcast : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by omega)
  have hM12 := stateM1_le_stateM2 a B.toNat hBnat
  unfold nextOrderCursor; dsimp only
  by_cases h1 : st.HCur < budget a B
  · rw [if_pos h1]
    exact ⟨by dsimp only; omega, hv.kCur_le, hv.extK_le, by simp, hv.kScale_le,
      by dsimp only; have := hv.HCur_nonneg; omega, by dsimp only; omega,
      hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
      hv.extU_lo, hv.extU_hi, hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
      fun _ => hv.ACur_p1 hm, by simp, fun _ => hv.bestVal_p1 hm, by simp, by simp, by simp, hv.extC_all⟩
  · rw [if_neg h1]
    by_cases h2 : st.ACur < 8 * (a : ℤ) * B + 1
    · rw [if_pos h2]
      have hA1 : (st.ACur + 1).natAbs ≤ 8 * a * B.toNat + 1 := by
        have hAmax : 8 * (a : ℤ) * B + 1 = ((8 * a * B.toNat + 1 : ℕ) : ℤ) := by
          push_cast; rw [hBcast]
        have := hv.ACur_p1 hm
        omega
      exact ⟨by dsimp only; omega, hv.kCur_le, hv.extK_le, by simp, hv.kScale_le,
        le_rfl, hbud0, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
        hv.extU_lo, hv.extU_hi, hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
        fun _ => hA1, by simp, fun _ => hv.bestVal_p1 hm, by simp, by simp, by simp, hv.extC_all⟩
    · rw [if_neg h2]
      by_cases h3 : st.kCur < a
      · rw [if_pos h3]
        have h4a : (4 * (a : ℤ)).natAbs ≤ 8 * a * B.toNat + 1 := by
          have : (4 * (a : ℤ)).natAbs = 4 * a := by omega
          rw [this]; nlinarith
        exact ⟨by dsimp only; omega, by dsimp only; omega, hv.extK_le, by simp, hv.kScale_le,
          le_rfl, hbud0, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
          hv.extU_lo, hv.extU_hi, hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
          fun _ => h4a, by simp, fun _ => hv.bestVal_p1 hm, by simp, by simp, by simp, hv.extC_all⟩
      · rw [if_neg h3]
        set r : ℕ := if st.hasBest then st.bestVal.toNat else 0
        have hr_le : r ≤ stateM1 a B.toNat := by
          dsimp only [r]; split_ifs
          · have := hv.bestVal_p1 hm; omega
          · exact Nat.zero_le _
        set kS := findScale a B (r : ℤ)
        have hkS_le : kS ≤ a := findScale_le_a a B (r : ℤ) ha
        have hBk_pos : 0 < B ^ kS := pow_pos (by omega) kS
        have hlC_nn : 0 ≤ lastCenter (r : ℤ) B kS :=
          Int.ediv_nonneg (by omega) hBk_pos.le
        have hlC_le : (lastCenter (r : ℤ) B kS).natAbs ≤ stateM1 a B.toNat := by
          have hle_r : lastCenter (r : ℤ) B kS ≤ (r : ℤ) := by
            unfold lastCenter
            rw [Int.ediv_le_iff_le_mul hBk_pos]
            have : 1 ≤ B ^ kS := hBk_pos
            nlinarith
          omega
        exact ⟨by dsimp only; omega, hv.kCur_le, hv.extK_le, by simp, hkS_le,
          le_rfl, hbud0, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
          hv.extU_lo, hv.extU_hi, hr_le, hlC_nn, hlC_le, hv.logVal_bound,
          by simp, fun _ => Nat.zero_le _, by simp, fun _ => Nat.zero_le _, by simp, by simp, hv.extC_all⟩

private theorem validState_nextResidueCursor (a : ℕ) (B : ℤ) (_hB : 2 ≤ B)
    {st : SearchState} (hv : ValidState a B st) (hm : st.mode = 2 ∨ st.mode = 3) :
    ValidState a B (nextResidueCursor a B st) := by
  have hbud0 : 0 ≤ budget a B := budget_nonneg a B
  have hm2 : st.mode = 2 ∨ st.mode = 3 ∨ st.mode = 4 := by rcases hm with h | h <;> simp [h]
  unfold nextResidueCursor; dsimp only
  by_cases h1 : st.HCur < budget a B
  · rw [if_pos h1]
    exact ⟨by dsimp only; omega, hv.kCur_le, hv.extK_le, by simp, hv.kScale_le,
      by dsimp only; have := hv.HCur_nonneg; omega, by dsimp only; omega,
      hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
      hv.extU_lo, hv.extU_hi, hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
      by simp, fun _ => hv.ACur_p2 hm2, by simp, fun _ => hv.bestVal_p2 hm2, by simp, by simp, hv.extC_all⟩
  · rw [if_neg h1]
    by_cases h2 : st.ACur < st.lastC
    · rw [if_pos h2]
      have hA1 : (st.ACur + 1).natAbs ≤ stateM1 a B.toNat := by
        have := hv.ACur_p2 hm2; have := hv.lastC_nonneg; have := hv.lastC_bound; omega
      exact ⟨by dsimp only; omega, hv.kCur_le, hv.extK_le, by simp, hv.kScale_le,
        le_rfl, hbud0, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
        hv.extU_lo, hv.extU_hi, hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
        by simp, fun _ => hA1, by simp, fun _ => hv.bestVal_p2 hm2, by simp, by simp, hv.extC_all⟩
    · rw [if_neg h2]
      have hlv : (if st.hasBest then st.bestVal.toNat else 0) ≤ stateM2 a B.toNat := by
        split_ifs
        · have := hv.bestVal_p2 hm2; omega
        · exact Nat.zero_le _
      exact ⟨by dsimp only; omega, hv.kCur_le, hv.extK_le, by simp, hv.kScale_le,
        hv.HCur_nonneg, hv.HCur_le, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
        hv.extU_lo, hv.extU_hi, hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hlv,
        by simp, fun _ => hv.ACur_p2 hm2, by simp, fun _ => hv.bestVal_p2 hm2, by simp, by simp, hv.extC_all⟩

private theorem natAbs_min_le {x y : ℤ} {M : ℕ} (hx : x.natAbs ≤ M) (hy : y.natAbs ≤ M) :
    (min x y).natAbs ≤ M := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; exact hx
  · rw [min_eq_right h]; exact hy

private theorem natAbs_emod_le {w : ℤ} {r M : ℕ} (hw : w.natAbs ≤ M) (hr : r ≤ M) :
    (w % (r : ℤ)).natAbs ≤ M := by
  by_cases hr0 : r = 0
  · subst hr0; simpa using hw
  · have hpos : (0 : ℤ) < (r : ℤ) := by omega
    have h1 := Int.emod_nonneg w (ne_of_gt hpos)
    have h2 := Int.emod_lt_of_pos w hpos
    omega

private theorem validState_recordWitness (a : ℕ) (B : ℤ) (ha : 1 ≤ a) (hB : 2 ≤ B)
    {st : SearchState} (hv : ValidState a B st) (w : ℤ)
    (hm : st.mode = 1 ∨ st.mode = 3)
    (hw1 : st.mode = 1 → w.natAbs ≤ stateM1 a B.toNat)
    (hw2 : st.mode = 3 → w.natAbs ≤ stateM2 a B.toNat) :
    ValidState a B (recordWitness a B st w) := by
  have hBnat : 2 ≤ B.toNat := by omega
  have hM12 := stateM1_le_stateM2 a B.toNat hBnat
  unfold recordWitness
  by_cases hm1 : st.mode = 1
  · rw [if_pos hm1]
    have hw := hw1 hm1
    have hst' : ValidState a B (if st.hasBest then { st with bestVal := min st.bestVal w }
        else { st with hasBest := true, bestVal := w }) := by
      split_ifs
      · exact ⟨hv.mode_le, hv.kCur_le, hv.extK_le, hv.extK_pos, hv.kScale_le,
          hv.HCur_nonneg, hv.HCur_le, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
          hv.extU_lo, hv.extU_hi, hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
          hv.ACur_p1, hv.ACur_p2, fun h => natAbs_min_le (hv.bestVal_p1 h) hw,
          by intro h; simp [hm1] at h, hv.extC_p1, hv.extC_p2, hv.extC_all⟩
      · exact ⟨hv.mode_le, hv.kCur_le, hv.extK_le, hv.extK_pos, hv.kScale_le,
          hv.HCur_nonneg, hv.HCur_le, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
          hv.extU_lo, hv.extU_hi, hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
          hv.ACur_p1, hv.ACur_p2, fun _ => hw,
          by intro h; simp [hm1] at h, hv.extC_p1, hv.extC_p2, hv.extC_all⟩
    exact validState_nextOrderCursor a B ha hB hst' (by split_ifs <;> exact Or.inr hm1)
  · rw [if_neg hm1]
    have hm3 : st.mode = 3 := by rcases hm with h | h; exact (hm1 h).elim; exact h
    have hw := hw2 hm3
    have hwm : (w % (st.ordRes : ℤ)).natAbs ≤ stateM2 a B.toNat :=
      natAbs_emod_le hw (hv.ordRes_bound.trans hM12)
    have hst' : ValidState a B (if st.hasBest then { st with bestVal := min st.bestVal (w % (st.ordRes : ℤ)) }
        else { st with hasBest := true, bestVal := w % (st.ordRes : ℤ) }) := by
      split_ifs
      · exact ⟨hv.mode_le, hv.kCur_le, hv.extK_le, hv.extK_pos, hv.kScale_le,
          hv.HCur_nonneg, hv.HCur_le, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
          hv.extU_lo, hv.extU_hi, hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
          hv.ACur_p1, hv.ACur_p2, by intro h; simp [hm3] at h,
          fun h => natAbs_min_le (hv.bestVal_p2 h) hwm, hv.extC_p1, hv.extC_p2, hv.extC_all⟩
      · exact ⟨hv.mode_le, hv.kCur_le, hv.extK_le, hv.extK_pos, hv.kScale_le,
          hv.HCur_nonneg, hv.HCur_le, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
          hv.extU_lo, hv.extU_hi, hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
          hv.ACur_p1, hv.ACur_p2, by intro h; simp [hm3] at h,
          fun _ => hwm, hv.extC_p1, hv.extC_p2, hv.extC_all⟩
    exact validState_nextResidueCursor a B hB hst' (by split_ifs <;> exact Or.inr hm3)

private theorem validState_startExtract (a : ℕ) (B : ℤ) (ha : 1 ≤ a) (hB : 2 ≤ B)
    {st : SearchState} (hv : ValidState a B st) (extMode k : ℕ) (C H : ℤ)
    (heM : extMode = 1 ∨ extMode = 3)
    (hphase1 : extMode = 1 → (st.mode = 0 ∨ st.mode = 1))
    (hphase2 : extMode = 3 → (st.mode = 2 ∨ st.mode = 3))
    (hk : k ≤ a) (hH0 : 0 ≤ H) (hH : H ≤ budget a B)
    (hC1 : extMode = 1 → C.natAbs ≤ (8 * a * B.toNat + 1 + (a - k) * (a * B.toNat)) * B.toNat ^ a)
    (hC2 : extMode = 3 → C.natAbs ≤ (stateM1 a B.toNat + (a - k) * (a * B.toNat)) * B.toNat ^ a) :
    ValidState a B (startExtract a B st extMode k C H) := by
  have hBnat : 2 ≤ B.toNat := by omega
  have hM12 := stateM1_le_stateM2 a B.toNat hBnat
  have hC1_M1 : extMode = 1 → C.natAbs ≤ stateM1 a B.toNat := fun h1 => by
    have hle := hC1 h1
    have hsub : a - k ≤ a := Nat.sub_le a k
    have hmul : (8 * a * B.toNat + 1 + (a - k) * (a * B.toNat)) * B.toNat ^ a ≤
        (8 * a * B.toNat + 1 + a * (a * B.toNat)) * B.toNat ^ a :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsub) _)
    unfold stateM1; omega
  have hC2_M2 : extMode = 3 → C.natAbs ≤ stateM2 a B.toNat := fun h3 => by
    have hle := hC2 h3
    have hsub : a - k ≤ a := Nat.sub_le a k
    have hmul : (stateM1 a B.toNat + (a - k) * (a * B.toNat)) * B.toNat ^ a ≤
        (stateM1 a B.toNat + 1 + a * (a * B.toNat)) * B.toNat ^ a :=
      Nat.mul_le_mul_right _ (by
        have := Nat.mul_le_mul_right (a * B.toNat) hsub
        omega)
    unfold stateM2; omega
  have hCall : C.natAbs ≤ stateM2 a B.toNat := by
    rcases heM with h1 | h3
    · exact (hC1_M1 h1).trans hM12
    · exact hC2_M2 h3
  unfold startExtract
  by_cases hk0 : k = 0
  · rw [if_pos hk0]
    unfold recordWitness; dsimp only
    rcases heM with rfl | rfl
    · rw [if_pos rfl]
      have hC1' := hC1_M1 rfl
      by_cases hb : st.hasBest = true
      · rw [if_pos hb]
        have hstep : nextOrderCursor a B { st with mode := 1, bestVal := min st.bestVal C } =
            nextOrderCursor a B { st with mode := 0, bestVal := min st.bestVal C } := rfl
        rw [hstep]
        refine validState_nextOrderCursor a B ha hB
          ⟨by dsimp only; omega, hv.kCur_le, hv.extK_le, by simp, hv.kScale_le,
            hv.HCur_nonneg, hv.HCur_le, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
            hv.extU_lo, hv.extU_hi, hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
            fun _ => hv.ACur_p1 (hphase1 rfl), by simp,
            fun _ => natAbs_min_le (hv.bestVal_p1 (hphase1 rfl)) hC1', by simp,
            by simp, by simp, hv.extC_all⟩ (Or.inl rfl)
      · rw [if_neg hb]
        have hstep : nextOrderCursor a B { st with mode := 1, hasBest := true, bestVal := C } =
            nextOrderCursor a B { st with mode := 0, hasBest := true, bestVal := C } := rfl
        rw [hstep]
        refine validState_nextOrderCursor a B ha hB
          ⟨by dsimp only; omega, hv.kCur_le, hv.extK_le, by simp, hv.kScale_le,
            hv.HCur_nonneg, hv.HCur_le, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
            hv.extU_lo, hv.extU_hi, hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
            fun _ => hv.ACur_p1 (hphase1 rfl), by simp,
            fun _ => hC1', by simp, by simp, by simp, hv.extC_all⟩ (Or.inl rfl)
    · rw [if_neg (by decide)]
      have hC2' := hC2_M2 rfl
      have hwm : (C % (st.ordRes : ℤ)).natAbs ≤ stateM2 a B.toNat :=
        natAbs_emod_le hC2' (hv.ordRes_bound.trans hM12)
      have hp2 : st.mode = 2 ∨ st.mode = 3 ∨ st.mode = 4 := by
        rcases hphase2 rfl with h2 | h3
        · exact Or.inl h2
        · exact Or.inr (Or.inl h3)
      by_cases hb : st.hasBest = true
      · rw [if_pos hb]
        have hstep : nextResidueCursor a B { st with mode := 3, bestVal := min st.bestVal (C % (st.ordRes : ℤ)) } =
            nextResidueCursor a B { st with mode := 2, bestVal := min st.bestVal (C % (st.ordRes : ℤ)) } := rfl
        rw [hstep]
        refine validState_nextResidueCursor a B hB
          ⟨by dsimp only; omega, hv.kCur_le, hv.extK_le, by simp, hv.kScale_le,
            hv.HCur_nonneg, hv.HCur_le, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
            hv.extU_lo, hv.extU_hi, hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
            by simp, fun _ => hv.ACur_p2 hp2, by simp,
            fun _ => natAbs_min_le (hv.bestVal_p2 hp2) hwm,
            by simp, by simp, hv.extC_all⟩ (Or.inl rfl)
      · rw [if_neg hb]
        have hstep : nextResidueCursor a B { st with mode := 3, hasBest := true, bestVal := C % (st.ordRes : ℤ) } =
            nextResidueCursor a B { st with mode := 2, hasBest := true, bestVal := C % (st.ordRes : ℤ) } := rfl
        rw [hstep]
        refine validState_nextResidueCursor a B hB
          ⟨by dsimp only; omega, hv.kCur_le, hv.extK_le, by simp, hv.kScale_le,
            hv.HCur_nonneg, hv.HCur_le, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
            hv.extU_lo, hv.extU_hi, hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
            by simp, fun _ => hv.ACur_p2 hp2, by simp,
            fun _ => hwm, by simp, by simp, hv.extC_all⟩ (Or.inl rfl)
  · rw [if_neg hk0]
    set r : ℤ := (Nat.sqrt H.toNat : ℤ)
    have hr_nn : 0 ≤ r := Nat.cast_nonneg _
    have hr_sq : r ^ 2 ≤ H := by
      have hsq : (Nat.sqrt H.toNat) ^ 2 ≤ H.toNat := by
        simpa [sq] using Nat.sqrt_le H.toNat
      have hcast : r ^ 2 ≤ (H.toNat : ℤ) := by dsimp only [r]; exact_mod_cast hsq
      omega
    refine ⟨by dsimp only; rcases heM with rfl | rfl <;> omega, hv.kCur_le, hk,
      fun _ => by dsimp only; omega, hv.kScale_le,
      hv.HCur_nonneg, hv.HCur_le, hH0, hH, hr_nn, hr_sq, le_rfl, by dsimp only; omega,
      hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
      ?_, ?_, ?_, ?_, fun h1 => hC1 h1, fun h3 => hC2 h3, hCall⟩
    · intro h; rcases heM with rfl | rfl
      · exact hv.ACur_p1 (hphase1 rfl)
      · simp at h
    · intro h; rcases heM with rfl | rfl
      · simp at h
      · exact hv.ACur_p2 (by rcases hphase2 rfl with h2 | h3; exact Or.inl h2; exact Or.inr (Or.inl h3))
    · intro h; rcases heM with rfl | rfl
      · exact hv.bestVal_p1 (hphase1 rfl)
      · simp at h
    · intro h; rcases heM with rfl | rfl
      · simp at h
      · exact hv.bestVal_p2 (by rcases hphase2 rfl with h2 | h3; exact Or.inl h2; exact Or.inr (Or.inl h3))

/-- Every `searchStep` preserves `ValidState a B` unconditionally for ANY `hit : Bool`! -/
theorem validState_step (a : ℕ) (B : ℤ) (ha : 1 ≤ a) (hB : 2 ≤ B)
    {st : SearchState} (hv : ValidState a B st) (hit : Bool) :
    ValidState a B (searchStep a B st hit) := by
  have hBnat : 2 ≤ B.toNat := by omega
  have hBcast : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by omega)
  have hBpow : ∀ k ≤ a, B.toNat ^ k ≤ B.toNat ^ a := fun k hk =>
    Nat.pow_le_pow_right (by omega) hk
  have hCmul : ∀ (A : ℤ) (k : ℕ) (M : ℕ), A.natAbs ≤ M → k ≤ a →
      (A * B ^ k).natAbs ≤ M * B.toNat ^ a := by
    intro A k M hA hk
    have hBk : (B ^ k).natAbs = B.toNat ^ k := by
      rw [Int.natAbs_pow]; congr 1; omega
    rw [Int.natAbs_mul, hBk]
    exact Nat.mul_le_mul hA (hBpow k hk)
  unfold searchStep
  by_cases hm0 : st.mode = 0
  · rw [if_pos hm0]
    cases hit
    · rw [if_neg Bool.false_ne_true]
      exact validState_nextOrderCursor a B ha hB hv (Or.inl hm0)
    · rw [if_pos rfl]
      exact validState_startExtract a B ha hB hv 1 st.kCur (st.ACur * B ^ st.kCur) st.HCur
        (Or.inl rfl) (fun _ => Or.inl hm0) (by simp) hv.kCur_le hv.HCur_nonneg hv.HCur_le
        (fun _ => (hCmul st.ACur st.kCur (8 * a * B.toNat + 1) (hv.ACur_p1 (Or.inl hm0)) hv.kCur_le).trans
          (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
        (by simp)
  · rw [if_neg hm0]
    by_cases hm1 : st.mode = 1
    · rw [if_pos hm1]
      cases hit
      · rw [if_neg Bool.false_ne_true]
        split_ifs with hlt
        · exact ⟨hv.mode_le, hv.kCur_le, hv.extK_le, hv.extK_pos, hv.kScale_le,
            hv.HCur_nonneg, hv.HCur_le, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
            by dsimp only; have := hv.extU_lo; omega, by dsimp only; omega,
            hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
            hv.ACur_p1, hv.ACur_p2, hv.bestVal_p1, hv.bestVal_p2, hv.extC_p1, hv.extC_p2, hv.extC_all⟩
        · exact validState_recordWitness a B ha hB hv st.extC (Or.inl hm1)
            (fun _ => by
              have hle := hv.extC_p1 hm1
              have hsub : a - st.extK ≤ a := Nat.sub_le a st.extK
              have hmul := Nat.mul_le_mul_right (B.toNat ^ a)
                (Nat.add_le_add_left (Nat.mul_le_mul_right (a * B.toNat) hsub) (8 * a * B.toNat + 1))
              unfold stateM1; omega)
            (by simp [hm1])
      · rw [if_pos rfl]
        have hkpos : 1 ≤ st.extK := hv.extK_pos (Or.inl hm1)
        have hk' : st.extK - 1 ≤ a := by have := hv.extK_le; omega
        have hu_sq : st.extU ^ 2 ≤ st.extH := by
          have habs : st.extU.natAbs ≤ st.extRLim.natAbs := by
            have := hv.extU_lo; have := hv.extU_hi; have := hv.extRLim_nonneg; omega
          have hsq1 : st.extU ^ 2 ≤ st.extRLim ^ 2 := by
            have h1 : st.extU ^ 2 = (st.extU.natAbs : ℤ) ^ 2 := (Int.natAbs_sq _).symm
            have h2 : st.extRLim ^ 2 = (st.extRLim.natAbs : ℤ) ^ 2 := (Int.natAbs_sq _).symm
            rw [h1, h2]; exact_mod_cast Nat.pow_le_pow_left habs 2
          exact hsq1.trans hv.extRLim_sq
        have hu_le : st.extU.natAbs ≤ a * B.toNat := by
          have hsq : (st.extU.natAbs) ^ 2 ≤ st.extH.toNat := by
            have : ((st.extU.natAbs ^ 2 : ℕ) : ℤ) ≤ (st.extH.toNat : ℤ) := by
              rw [Nat.cast_pow, Int.natAbs_sq, Int.toNat_of_nonneg hv.extH_nonneg]; exact hu_sq
            exact_mod_cast this
          exact (Nat.le_sqrt.mpr (by simpa [sq] using hsq)).trans
            (sqrt_budget_le a hB st.extH hv.extH_nonneg hv.extH_le)
        have hC' : (st.extC + st.extU * B ^ (st.extK - 1)).natAbs ≤
            (8 * a * B.toNat + 1 + (a - (st.extK - 1)) * (a * B.toNat)) * B.toNat ^ a := by
          have htri : (st.extC + st.extU * B ^ (st.extK - 1)).natAbs ≤
              st.extC.natAbs + (st.extU * B ^ (st.extK - 1)).natAbs := Int.natAbs_add_le _ _
          have hterm := hCmul st.extU (st.extK - 1) (a * B.toNat) hu_le hk'
          have hprev := hv.extC_p1 hm1
          have hsub : a - (st.extK - 1) = (a - st.extK) + 1 := by
            have := hv.extK_le; omega
          rw [hsub]
          have hring : (8 * a * B.toNat + 1 + ((a - st.extK) + 1) * (a * B.toNat)) * B.toNat ^ a =
              (8 * a * B.toNat + 1 + (a - st.extK) * (a * B.toNat)) * B.toNat ^ a +
              (a * B.toNat) * B.toNat ^ a := by ring
          omega
        exact validState_startExtract a B ha hB hv 1 (st.extK - 1)
          (st.extC + st.extU * B ^ (st.extK - 1)) (st.extH - st.extU ^ 2)
          (Or.inl rfl) (fun _ => Or.inr hm1) (by simp) hk' (by omega)
          (by have := sq_nonneg st.extU; linarith [hv.extH_le]) (fun _ => hC') (by simp)
    · rw [if_neg hm1]
      by_cases hm2 : st.mode = 2
      · rw [if_pos hm2]
        cases hit
        · rw [if_neg Bool.false_ne_true]
          exact validState_nextResidueCursor a B hB hv (Or.inl hm2)
        · rw [if_pos rfl]
          exact validState_startExtract a B ha hB hv 3 st.kScale (st.ACur * B ^ st.kScale) st.HCur
            (Or.inr rfl) (by simp) (fun _ => Or.inl hm2) hv.kScale_le hv.HCur_nonneg hv.HCur_le
            (by simp)
            (fun _ => (hCmul st.ACur st.kScale (stateM1 a B.toNat) (hv.ACur_p2 (Or.inl hm2)) hv.kScale_le).trans
              (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      · rw [if_neg hm2]
        by_cases hm3 : st.mode = 3
        · rw [if_pos hm3]
          cases hit
          · rw [if_neg Bool.false_ne_true]
            split_ifs with hlt
            · exact ⟨hv.mode_le, hv.kCur_le, hv.extK_le, hv.extK_pos, hv.kScale_le,
                hv.HCur_nonneg, hv.HCur_le, hv.extH_nonneg, hv.extH_le, hv.extRLim_nonneg, hv.extRLim_sq,
                by dsimp only; have := hv.extU_lo; omega, by dsimp only; omega,
                hv.ordRes_bound, hv.lastC_nonneg, hv.lastC_bound, hv.logVal_bound,
                hv.ACur_p1, hv.ACur_p2, hv.bestVal_p1, hv.bestVal_p2, hv.extC_p1, hv.extC_p2, hv.extC_all⟩
            · exact validState_recordWitness a B ha hB hv st.extC (Or.inr hm3) (by simp [hm3])
                (fun _ => hv.extC_all)
          · rw [if_pos rfl]
            have hkpos : 1 ≤ st.extK := hv.extK_pos (Or.inr hm3)
            have hk' : st.extK - 1 ≤ a := by have := hv.extK_le; omega
            have hu_sq : st.extU ^ 2 ≤ st.extH := by
              have habs : st.extU.natAbs ≤ st.extRLim.natAbs := by
                have := hv.extU_lo; have := hv.extU_hi; have := hv.extRLim_nonneg; omega
              have hsq1 : st.extU ^ 2 ≤ st.extRLim ^ 2 := by
                have h1 : st.extU ^ 2 = (st.extU.natAbs : ℤ) ^ 2 := (Int.natAbs_sq _).symm
                have h2 : st.extRLim ^ 2 = (st.extRLim.natAbs : ℤ) ^ 2 := (Int.natAbs_sq _).symm
                rw [h1, h2]; exact_mod_cast Nat.pow_le_pow_left habs 2
              exact hsq1.trans hv.extRLim_sq
            have hu_le : st.extU.natAbs ≤ a * B.toNat := by
              have hsq : (st.extU.natAbs) ^ 2 ≤ st.extH.toNat := by
                have : ((st.extU.natAbs ^ 2 : ℕ) : ℤ) ≤ (st.extH.toNat : ℤ) := by
                  rw [Nat.cast_pow, Int.natAbs_sq, Int.toNat_of_nonneg hv.extH_nonneg]; exact hu_sq
                exact_mod_cast this
              exact (Nat.le_sqrt.mpr (by simpa [sq] using hsq)).trans
                (sqrt_budget_le a hB st.extH hv.extH_nonneg hv.extH_le)
            have hC' : (st.extC + st.extU * B ^ (st.extK - 1)).natAbs ≤
                (stateM1 a B.toNat + (a - (st.extK - 1)) * (a * B.toNat)) * B.toNat ^ a := by
              have htri : (st.extC + st.extU * B ^ (st.extK - 1)).natAbs ≤
                  st.extC.natAbs + (st.extU * B ^ (st.extK - 1)).natAbs := Int.natAbs_add_le _ _
              have hterm := hCmul st.extU (st.extK - 1) (a * B.toNat) hu_le hk'
              have hprev := hv.extC_p2 hm3
              have hsub : a - (st.extK - 1) = (a - st.extK) + 1 := by
                have := hv.extK_le; omega
              rw [hsub]
              have hring : (stateM1 a B.toNat + ((a - st.extK) + 1) * (a * B.toNat)) * B.toNat ^ a =
                  (stateM1 a B.toNat + (a - st.extK) * (a * B.toNat)) * B.toNat ^ a +
                  (a * B.toNat) * B.toNat ^ a := by ring
              omega
            exact validState_startExtract a B ha hB hv 3 (st.extK - 1)
              (st.extC + st.extU * B ^ (st.extK - 1)) (st.extH - st.extU ^ 2)
              (Or.inr rfl) (by simp) (fun _ => Or.inr hm3) hk' (by omega)
              (by have := sq_nonneg st.extU; linarith [hv.extH_le]) (by simp) (fun _ => hC')
        · rw [if_neg hm3]; exact hv

/-- Every state reached by `runSearch` satisfies `ValidState a B`! -/
theorem validState_runSearch (a : ℕ) (B : ℤ) (hOrd hLog : ℕ → ℤ → ℤ → Bool)
    (ha : 1 ≤ a) (hB : 2 ≤ B) (t : ℕ) (st : SearchState) (hv : ValidState a B st) :
    ValidState a B (runSearch a B hOrd hLog t st) := by
  induction t generalizing st with
  | zero => exact hv
  | succ t ih =>
    unfold runSearch; split_ifs
    · exact hv
    · exact ih _ (validState_step a B ha hB hv _)

/-- Any `ValidState` has `SearchState` tree width bounded explicitly by `O(a * B.size + 1)`. -/
theorem validState_width_le {a : ℕ} {B : ℤ} {st : SearchState}
    (ha : 1 ≤ a) (hB : 2 ≤ B) (hv : ValidState a B st) :
    (encode st).width ≤ 128 * (a + 2) * (B.toNat.size + 4) + 512 := by
  set M := stateM2 a B.toNat
  have hBnat : 2 ≤ B.toNat := by omega
  have hM12 : stateM1 a B.toNat ≤ M := stateM1_le_stateM2 a B.toNat hBnat
  have hBpow_pos : 1 ≤ B.toNat ^ a := Nat.one_le_pow a B.toNat (by omega)
  have hM1_le : stateM1 a B.toNat ≤ 16 * a ^ 2 * B.toNat ^ (a + 1) := by
    unfold stateM1
    have h1 : 8 * a * B.toNat + 1 + a * (a * B.toNat) ≤ 10 * a ^ 2 * B.toNat := by
      have ha1 : a ≤ a ^ 2 := by nlinarith
      have hab : 1 ≤ a ^ 2 * B.toNat := Nat.mul_pos (pow_pos (by omega) 2) (by omega)
      nlinarith
    have h2 : (8 * a * B.toNat + 1 + a * (a * B.toNat)) * B.toNat ^ a ≤
        10 * a ^ 2 * B.toNat ^ (a + 1) := by
      calc (8 * a * B.toNat + 1 + a * (a * B.toNat)) * B.toNat ^ a
          ≤ (10 * a ^ 2 * B.toNat) * B.toNat ^ a := Nat.mul_le_mul_right _ h1
        _ = 10 * a ^ 2 * B.toNat ^ (a + 1) := by rw [pow_succ]; ring
    have h4 : 4 ≤ 6 * a ^ 2 * B.toNat ^ (a + 1) := by
      have : 1 ≤ a ^ 2 * B.toNat ^ (a + 1) := Nat.mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) _)
      nlinarith
    linarith
  have hM2_le : M ≤ 32 * a ^ 2 * B.toNat ^ (2 * a + 1) := by
    dsimp only [M]; unfold stateM2
    have h1 : stateM1 a B.toNat + 1 + a * (a * B.toNat) ≤ 20 * a ^ 2 * B.toNat ^ (a + 1) := by
      have hB1 : B.toNat ≤ B.toNat ^ (a + 1) := by
        calc B.toNat = B.toNat ^ 1 := (pow_one _).symm
          _ ≤ B.toNat ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : a * (a * B.toNat) ≤ a ^ 2 * B.toNat ^ (a + 1) := by
        have : a * (a * B.toNat) = a ^ 2 * B.toNat := by ring
        rw [this]; exact Nat.mul_le_mul_left _ hB1
      have h4 : 1 ≤ a ^ 2 * B.toNat ^ (a + 1) := Nat.mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) _)
      linarith
    have h2 : (stateM1 a B.toNat + 1 + a * (a * B.toNat)) * B.toNat ^ a ≤
        20 * a ^ 2 * B.toNat ^ (2 * a + 1) := by
      calc (stateM1 a B.toNat + 1 + a * (a * B.toNat)) * B.toNat ^ a
          ≤ (20 * a ^ 2 * B.toNat ^ (a + 1)) * B.toNat ^ a := Nat.mul_le_mul_right _ h1
        _ = 20 * a ^ 2 * B.toNat ^ (2 * a + 1) := by
            have : (a + 1) + a = 2 * a + 1 := by omega
            rw [mul_assoc, ← pow_add, this]
    have h4 : 4 ≤ 12 * a ^ 2 * B.toNat ^ (2 * a + 1) := by
      have : 1 ≤ a ^ 2 * B.toNat ^ (2 * a + 1) := Nat.mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) _)
      nlinarith
    linarith
  have hMsize : M.size ≤ 2 * (a + 2) * (B.toNat.size + 4) + 16 := by
    have hltB : B.toNat < 2 ^ B.toNat.size := Nat.lt_size_self B.toNat
    have hpow : B.toNat ^ (2 * a + 1) < 2 ^ ((2 * a + 1) * B.toNat.size) := by
      calc B.toNat ^ (2 * a + 1) < (2 ^ B.toNat.size) ^ (2 * a + 1) :=
            Nat.pow_lt_pow_left hltB (by omega)
        _ = 2 ^ ((2 * a + 1) * B.toNat.size) := by rw [← pow_mul, mul_comm]
    have ha2_lt : 32 * a ^ 2 < 2 ^ (2 * a + 6) := by
      have ha_lt : a < 2 ^ a := Nat.lt_two_pow_self
      have hsq : a ^ 2 < 2 ^ (2 * a) := by
        calc a ^ 2 < (2 ^ a) ^ 2 := Nat.pow_lt_pow_left ha_lt (by omega)
          _ = 2 ^ (2 * a) := by rw [← pow_mul, mul_comm]
      have h32 : 32 * a ^ 2 < 32 * 2 ^ (2 * a) := by omega
      have hp : 32 * 2 ^ (2 * a) = 2 ^ (2 * a + 5) := by rw [pow_add]; ring
      have hp2 : 2 ^ (2 * a + 5) ≤ 2 ^ (2 * a + 6) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hMlt : M < 2 ^ (2 * (a + 2) * (B.toNat.size + 4) + 16) := by
      have h1 := Nat.mul_lt_mul'' ha2_lt hpow
      have h2 : 2 ^ (2 * a + 6) * 2 ^ ((2 * a + 1) * B.toNat.size) =
          2 ^ ((2 * a + 6) + (2 * a + 1) * B.toNat.size) := (pow_add 2 _ _).symm
      have hexp : (2 * a + 6) + (2 * a + 1) * B.toNat.size ≤ 2 * (a + 2) * (B.toNat.size + 4) + 16 := by
        nlinarith
      have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
      omega
    exact Nat.size_le.mpr hMlt
  have hbud_le : (budget a B).natAbs ≤ M := by
    have hBcast : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by omega)
    have hbud0 : 0 ≤ budget a B := budget_nonneg a B
    have hsq : (Nat.sqrt (budget a B).toNat) ≤ a * B.toNat :=
      sqrt_budget_le a hB (budget a B) hbud0 le_rfl
    have h1 : (budget a B).toNat ≤ a * B.toNat ^ 2 := by
      unfold budget
      have hhalf : (B - 1) / 2 ≤ B := by omega
      have hhalf0 : 0 ≤ (B - 1) / 2 := by omega
      have hs : ((B - 1) / 2) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hhalf0 hhalf 2
      have h2 : (a : ℤ) * ((B - 1) / 2) ^ 2 ≤ ((a * B.toNat ^ 2 : ℕ) : ℤ) := by
        have hB2 : B ^ 2 = ((B.toNat ^ 2 : ℕ) : ℤ) := by rw [Nat.cast_pow, hBcast]
        rw [Nat.cast_mul, ← hB2]
        exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg a)
      omega
    have h2 : a * B.toNat ^ 2 ≤ stateM1 a B.toNat := by
      unfold stateM1
      have hB1 : B.toNat ≤ B.toNat ^ a := by
        calc B.toNat = B.toNat ^ 1 := (pow_one _).symm
          _ ≤ B.toNat ^ a := Nat.pow_le_pow_right (by omega) ha
      have h3 : a * B.toNat ^ 2 ≤ (a * B.toNat) * B.toNat ^ a := by
        calc a * B.toNat ^ 2 = (a * B.toNat) * B.toNat := by ring
          _ ≤ (a * B.toNat) * B.toNat ^ a := Nat.mul_le_mul_left _ hB1
      have h4 : (a * B.toNat) * B.toNat ^ a ≤ (8 * a * B.toNat + 1 + a * (a * B.toNat)) * B.toNat ^ a :=
        Nat.mul_le_mul_right _ (by nlinarith)
      omega
    have : (budget a B).natAbs = (budget a B).toNat := by omega
    omega
  have hnat_w : ∀ x : ℕ, x ≤ M → (encode x).width ≤ M.size + 1 := fun x hx => by
    rw [width_encode_nat]; exact Nat.succ_le_succ (Nat.size_le_size hx)
  have hint_w : ∀ x : ℤ, x.natAbs ≤ M → (encode x).width ≤ M.size + 4 := fun x hx => by
    have hw : (encode x).width = (encode (decide (x < 0))).width + (encode x.natAbs).width + 1 := rfl
    have hb : (encode (decide (x < 0))).width ≤ 2 := by cases decide (x < 0) <;> decide
    have hn := hnat_w x.natAbs hx
    omega
  have hbool_w : ∀ b : Bool, (encode b).width ≤ 2 := fun b => by cases b <;> decide
  have ha_leM : a ≤ M := by
    have h1 : a ≤ stateM1 a B.toNat := by
      unfold stateM1
      have : a ≤ 8 * a * B.toNat + 1 + a * (a * B.toNat) := by nlinarith
      have : (8 * a * B.toNat + 1 + a * (a * B.toNat)) * 1 ≤
          (8 * a * B.toNat + 1 + a * (a * B.toNat)) * B.toNat ^ a := Nat.mul_le_mul_left _ hBpow_pos
      omega
    exact h1.trans hM12
  have h4_leM : 4 ≤ M := by dsimp only [M]; unfold stateM2; omega
  have hACur_M : st.ACur.natAbs ≤ M := by
    have hm := hv.mode_le
    by_cases h01 : st.mode = 0 ∨ st.mode = 1
    · have h1 := hv.ACur_p1 h01
      have h2 : 8 * a * B.toNat + 1 ≤ stateM1 a B.toNat := by
        unfold stateM1
        have : (8 * a * B.toNat + 1) * 1 ≤ (8 * a * B.toNat + 1 + a * (a * B.toNat)) * B.toNat ^ a :=
          Nat.mul_le_mul (by omega) hBpow_pos
        omega
      exact (h1.trans h2).trans hM12
    · exact (hv.ACur_p2 (by omega)).trans hM12
  have hbest_M : st.bestVal.natAbs ≤ M := by
    have hm := hv.mode_le
    by_cases h01 : st.mode = 0 ∨ st.mode = 1
    · exact (hv.bestVal_p1 h01).trans hM12
    · exact hv.bestVal_p2 (by omega)
  have hRLim_M : st.extRLim.natAbs ≤ M := by
    have h1 : st.extRLim.natAbs ≤ st.extH.natAbs := by
      have hsq := hv.extRLim_sq
      have hnn := hv.extRLim_nonneg
      have hHnn := hv.extH_nonneg
      have hle : st.extRLim ≤ st.extRLim ^ 2 := by nlinarith
      omega
    have h2 : st.extH.natAbs ≤ (budget a B).natAbs := by
      have := hv.extH_nonneg; have := hv.extH_le; omega
    exact (h1.trans h2).trans hbud_le
  have hU_M : st.extU.natAbs ≤ M := by
    have h1 : st.extU.natAbs ≤ st.extRLim.natAbs := by
      have := hv.extU_lo; have := hv.extU_hi; have := hv.extRLim_nonneg; omega
    exact h1.trans hRLim_M
  have hw_mode : (encode st.mode).width ≤ M.size + 1 := hnat_w _ (hv.mode_le.trans h4_leM)
  have hw_kCur : (encode st.kCur).width ≤ M.size + 1 := hnat_w _ (hv.kCur_le.trans ha_leM)
  have hw_ACur : (encode st.ACur).width ≤ M.size + 4 := hint_w _ hACur_M
  have hw_HCur : (encode st.HCur).width ≤ M.size + 4 := hint_w _ (by
    have h1 := hv.HCur_nonneg; have h2 := hv.HCur_le
    have h3 : st.HCur.natAbs ≤ (budget a B).natAbs := by omega
    exact h3.trans hbud_le)
  have hw_hb : (encode st.hasBest).width ≤ 2 := hbool_w _
  have hw_bv : (encode st.bestVal).width ≤ M.size + 4 := hint_w _ hbest_M
  have hw_eK : (encode st.extK).width ≤ M.size + 1 := hnat_w _ (hv.extK_le.trans ha_leM)
  have hw_eC : (encode st.extC).width ≤ M.size + 4 := hint_w _ hv.extC_all
  have hw_eH : (encode st.extH).width ≤ M.size + 4 := hint_w _ (by
    have h1 := hv.extH_nonneg; have h2 := hv.extH_le
    have h3 : st.extH.natAbs ≤ (budget a B).natAbs := by omega
    exact h3.trans hbud_le)
  have hw_eU : (encode st.extU).width ≤ M.size + 4 := hint_w _ hU_M
  have hw_eR : (encode st.extRLim).width ≤ M.size + 4 := hint_w _ hRLim_M
  have hw_oR : (encode st.ordRes).width ≤ M.size + 1 := hnat_w _ (hv.ordRes_bound.trans hM12)
  have hw_kS : (encode st.kScale).width ≤ M.size + 1 := hnat_w _ (hv.kScale_le.trans ha_leM)
  have hw_lC : (encode st.lastC).width ≤ M.size + 4 := hint_w _ (hv.lastC_bound.trans hM12)
  have hw_hl : (encode st.hasLog).width ≤ 2 := hbool_w _
  have hw_lv : (encode st.logVal).width ≤ M.size + 1 := hnat_w _ hv.logVal_bound
  change ((encode st.mode).width + ((encode st.kCur).width + ((encode st.ACur).width + (encode st.HCur).width + 1) + 1) + 1) +
    (((encode st.hasBest).width + ((encode st.bestVal).width + ((encode st.extK).width + (encode st.extC).width + 1) + 1) + 1) +
      (((encode st.extH).width + ((encode st.extU).width + ((encode st.extRLim).width + (encode st.ordRes).width + 1) + 1) + 1) +
        ((encode st.kScale).width + ((encode st.lastC).width + ((encode st.hasLog).width + (encode st.logVal).width + 1) + 1) + 1) + 1) + 1) + 1 ≤ _
  have h16M : 16 * M.size ≤ 128 * (a + 2) * (B.toNat.size + 4) + 256 := by nlinarith
  omega

end Simulation

end Sqrt12.SphereSearchEquiv

#print axioms Sqrt12.SphereSearchEquiv.P.smallLog
#print axioms Sqrt12.SphereSearchEquiv.runSearch_extract
#print axioms Sqrt12.SphereSearchEquiv.runSearch_oneOrderItem
#print axioms Sqrt12.SphereSearchEquiv.runSearch_oneResidueItem
#print axioms Sqrt12.SphereSearchEquiv.runSearch_orderScan
#print axioms Sqrt12.SphereSearchEquiv.runSearch_eq_large
#print axioms Sqrt12.SphereSearchEquiv.validState_step
#print axioms Sqrt12.SphereSearchEquiv.validState_runSearch
#print axioms Sqrt12.SphereSearchEquiv.validState_width_le
