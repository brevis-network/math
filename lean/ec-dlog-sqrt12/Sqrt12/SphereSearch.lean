import ECSolve.PrimaryFull
import ECIdentity.Shell
import RateSqrtTwelve

/-!
# Section 4: Executable sphere-based order and discrete-logarithm recovery

This module connects `ECIdentity.Shell` (balanced base-`B` sphere isolation,
order search, and logarithm search) directly to `ECSolve.Primary` (`CurveInput`,
`Ready`, `decode`, `complete`, `reference`).

All algorithms (`smallOrder`, `smallLog`, `extract`, `largeOrder`, `findScale`,
`largeLog`, `sphereOdd`) are completely computable (`noncomputable` is NOT used).
-/

namespace Sqrt12.SphereSearch

open Finset ECSolve.Primary ECIdentity.Search ECIdentity.Shell

section Helpers

private theorem findSome?_range_first {f : ℕ → Option ℕ} {bound r : ℕ}
    (hf : (List.range bound).findSome? f = some r) :
    ∃ j < bound, f j = some r ∧ ∀ i < j, f i = none := by
  have h := List.findSome?_eq_some_iff.mp hf
  obtain ⟨l₁, x, l₂, heq, hfx, hnone⟩ := h
  have hlen : l₁.length < bound := by
    have := congrArg List.length heq
    simp at this
    omega
  have hx : x = l₁.length := by
    have hget : (List.range bound)[l₁.length]? = (l₁ ++ x :: l₂)[l₁.length]? :=
      congrArg (·[l₁.length]?) heq
    rw [List.getElem?_range hlen] at hget
    simp at hget
    exact hget.symm
  subst hx
  refine ⟨l₁.length, hlen, hfx, ?_⟩
  intro i hi
  have hmem : i ∈ l₁ := by
    have hget : (List.range bound)[i]? = (l₁ ++ l₁.length :: l₂)[i]? :=
      congrArg (·[i]?) heq
    have hilt : i < bound := hi.trans hlen
    rw [List.getElem?_range hilt, List.getElem?_append_left hi] at hget
    exact List.mem_of_getElem? hget.symm
  exact hnone i hmem

private theorem findSome?_none_mem {α β : Type*} {l : List α} {f : α → Option β}
    (h : l.findSome? f = none) {x : α} (hx : x ∈ l) : f x = none :=
  List.findSome?_eq_none_iff.mp h x hx

/-- Direct scan for small order in `1..bound`. -/
def smallOrder {E : Type*} [AddCommGroup E] [DecidableEq E] (P : E) (bound : ℕ) : Option ℕ :=
  (List.range bound).findSome? (fun j => if (j + 1) • P = 0 then some (j + 1) else none)

theorem smallOrder_spec {E : Type*} [AddCommGroup E] [DecidableEq E]
    (P : E) (bound : ℕ) :
    (∀ r, smallOrder P bound = some r →
      r = addOrderOf P ∧ 0 < r ∧ r ≤ bound) ∧
    (smallOrder P bound = none → ∀ j, 0 < j → j ≤ bound → j • P ≠ 0) := by
  unfold smallOrder
  constructor
  · intro r hr
    obtain ⟨j, hjlt, hjval, hprev⟩ := findSome?_range_first hr
    split_ifs at hjval with hhit
    · have hrj : r = j + 1 := (Option.some.inj hjval).symm
      subst hrj
      have hmin : ∀ m, 0 < m → m • P = 0 → j + 1 ≤ m := by
        intro m hmpos hmhit
        by_contra hlt
        push Not at hlt
        have hnone := hprev (m - 1) (by omega)
        have hmeq : m - 1 + 1 = m := by omega
        rw [hmeq, if_pos hmhit] at hnone
        cases hnone
      have hord : addOrderOf P = j + 1 :=
        (addOrderOf_eq_iff (Nat.succ_pos j)).mpr ⟨hhit, fun m hm hmpos hzero =>
          Nat.not_le.mpr hm (hmin m hmpos hzero)⟩
      exact ⟨hord.symm, Nat.succ_pos j, by omega⟩
  · intro hnone j hjpos hjle hhit
    have hmem : j - 1 ∈ List.range bound := List.mem_range.mpr (by omega)
    have hf := findSome?_none_mem hnone hmem
    have hj_eq : j - 1 + 1 = j := by omega
    rw [hj_eq, if_pos hhit] at hf
    cases hf

/-- Direct scan for logarithm in `0..r-1` when the order `r` is known and small. -/
def smallLog {E : Type*} [AddCommGroup E] [DecidableEq E] (P Q : E) (r : ℕ) : Option ℕ :=
  (List.range r).findSome? (fun j => if j • P = Q then some j else none)

theorem smallLog_spec {E : Type*} [AddCommGroup E] [DecidableEq E]
    {P Q : E} {r : ℕ} (hr : addOrderOf P = r) (hpos : 0 < r) :
    ECIdentity.Search.Valid P Q (smallLog P Q r) := by
  unfold smallLog
  cases h : (List.range r).findSome? (fun j => if j • P = Q then some j else none) with
  | none =>
      intro ⟨n, hn⟩
      have hmod : (n % r) • P = Q := by
        rw [← hn]
        have hrP : r • P = 0 := hr ▸ addOrderOf_nsmul_eq_zero P
        conv_rhs =>
          rw [← Nat.div_add_mod n r, add_nsmul, mul_comm r (n / r), mul_nsmul', hrP,
            nsmul_zero, zero_add]
      have hmem : n % r ∈ List.range r := List.mem_range.mpr (Nat.mod_lt n hpos)
      have hnone := findSome?_none_mem h hmem
      rw [if_pos hmod] at hnone
      cases hnone
  | some j =>
      obtain ⟨i, hilt, hival, hprev⟩ := findSome?_range_first h
      split_ifs at hival with hhit
      · have hij : j = i := (Option.some.inj hival).symm
        subst hij
        refine ⟨hr.symm ▸ hilt, hhit, ?_⟩
        intro k hk
        by_contra hlt
        push Not at hlt
        have hnone := hprev k hlt
        rw [if_pos hk] at hnone
        cases hnone

/-- Computable integer interval `[lo, hi]` as a `List ℤ`. -/
def intRange (lo hi : ℤ) : List ℤ :=
  if lo ≤ hi then (List.range ((hi - lo).toNat + 1)).map (fun (k : ℕ) => lo + (k : ℤ)) else []

theorem mem_intRange {lo hi x : ℤ} : x ∈ intRange lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  unfold intRange
  split_ifs with h
  · constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have hk' : k < (hi - lo).toNat + 1 := List.mem_range.mp hk
      omega
    · rintro ⟨h1, h2⟩
      exact List.mem_map.mpr ⟨(x - lo).toNat, List.mem_range.mpr (by omega), by omega⟩
  · simp only [List.not_mem_nil, false_iff]
    omega

end Helpers

section SphereAlgorithm

variable {G : Type*} [AddCommMonoid G] [DecidableEq G]

/-- Deterministic recursive digit extraction from a nonzero sphere sum
`S k C H ≠ 0`. -/
def extract (S : ℕ → ℤ → ℤ → G) (B : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, C, _ => C
  | k + 1, C, H =>
      let r : ℤ := (Nat.sqrt H.toNat : ℤ)
      match (intRange (-r) r).find? (fun u => decide (S k (C + u * B ^ k) (H - u ^ 2) ≠ 0)) with
      | some u => extract S B k (C + u * B ^ k) (H - u ^ 2)
      | none => C

theorem extract_valid (w : ℤ → G) (B : ℤ) (S : ℕ → ℤ → ℤ → G)
    (hS : ∀ k C H, S k C H = sumAt w B k C H) :
    ECIdentity.Shell.Valid w B (extract S B) := by
  intro k
  induction k with
  | zero =>
      intro C H hne
      unfold extract
      obtain ⟨rfl, hw⟩ := leaf_nonzero hne
      exact ⟨hw, Fin.elim0, by simp [mem_shell, ECIdentity.Balanced.normSq],
        by simp [ECIdentity.Balanced.value]⟩
  | succ k ih =>
      intro C H hne
      unfold extract
      dsimp only
      obtain ⟨u₀, hu₀, hne₀⟩ := child_nonzero hne
      have hmem_rng : u₀ ∈ intRange (-(Nat.sqrt H.toNat : ℤ)) (Nat.sqrt H.toNat : ℤ) := by
        rw [mem_intRange]
        exact Finset.mem_Icc.mp hu₀
      have hex : ∃ u ∈ intRange (-(Nat.sqrt H.toNat : ℤ)) (Nat.sqrt H.toNat : ℤ),
          decide (S k (C + u * B ^ k) (H - u ^ 2) ≠ 0) = true :=
        ⟨u₀, hmem_rng, decide_eq_true (by rwa [hS])⟩
      cases hfind : (intRange (-(Nat.sqrt H.toNat : ℤ)) (Nat.sqrt H.toNat : ℤ)).find?
          (fun u => decide (S k (C + u * B ^ k) (H - u ^ 2) ≠ 0)) with
      | none =>
          exfalso
          obtain ⟨u, hu, htu⟩ := hex
          have hfalse := List.find?_eq_none.mp hfind u hu
          exact hfalse htu
      | some u =>
          have htu : S k (C + u * B ^ k) (H - u ^ 2) ≠ 0 := by
            have hdec := List.find?_some (p := fun u => decide (S k (C + u * B ^ k) (H - u ^ 2) ≠ 0)) hfind
            exact of_decide_eq_true hdec
          rw [hS] at htu
          exact witness_parent (ih _ _ htu)

/-- Computable list of order-query triples `(k, A, H)` matching `OrderQuery a B`. -/
def orderList (a : ℕ) (B : ℤ) : List (ℕ × ℤ × ℤ) :=
  (List.range a).flatMap fun k0 =>
    let k := k0 + 1
    (intRange (4 * (a : ℤ)) (8 * (a : ℤ) * B + 1)).flatMap fun A =>
      (intRange 0 (budget a B)).map fun H => (k, A, H)

theorem mem_orderList {a k : ℕ} {B A H : ℤ} :
    (k, A, H) ∈ orderList a B ↔ OrderQuery a B k A H := by
  unfold orderList
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, mem_intRange, Prod.mk.injEq]
  constructor
  · rintro ⟨k0, hk0, A', ⟨hAl, hAu⟩, H', ⟨hHl, hHu⟩, rfl, rfl, rfl⟩
    exact ⟨by omega, by omega, hAl, hAu, hHl, hHu⟩
  · intro h
    exact ⟨k - 1, by have := h.dim_lo; have := h.dim_hi; omega,
      A, ⟨h.center_lo, h.center_hi⟩, H, ⟨h.shell_lo, h.shell_hi⟩,
      by have := h.dim_lo; omega, rfl, rfl⟩

/-- Minimum of a nonempty list of integers, or `none` if empty. -/
def listMinInt : List ℤ → Option ℤ
  | [] => none
  | x :: xs =>
      match listMinInt xs with
      | none => some x
      | some m => some (min x m)

theorem listMinInt_spec (l : List ℤ) :
    (listMinInt l = none ↔ l = []) ∧
    ∀ m, listMinInt l = some m → m ∈ l ∧ ∀ x ∈ l, m ≤ x := by
  induction l with
  | nil => simp [listMinInt]
  | cons x xs ih =>
      unfold listMinInt
      cases h : listMinInt xs with
      | none =>
          have hxs : xs = [] := ih.1.mp h
          subst hxs
          refine ⟨by simp, ?_⟩
          intro m hm
          obtain rfl := Option.some.inj hm
          simp
      | some m₀ =>
          obtain ⟨hm₀_mem, hm₀_le⟩ := ih.2 m₀ h
          refine ⟨by simp, ?_⟩
          intro m hm
          obtain rfl := Option.some.inj hm
          constructor
          · rcases le_total x m₀ with hle | hle
            · rw [min_eq_left hle]; exact List.mem_cons_self
            · rw [min_eq_right hle]; exact List.mem_cons_of_mem x hm₀_mem
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hys
            · exact min_le_left y m₀
            · exact (min_le_right x m₀).trans (hm₀_le y hys)

/-- Computable order recovery on large orders (`8*a*B ≤ r < 8*a*B^a`). -/
def largeOrder (S : ℕ → ℤ → ℤ → G) (a : ℕ) (B : ℤ) : ℕ :=
  let hits := (orderList a B).filter (fun q => decide (S q.1 (q.2.1 * B ^ q.1) q.2.2 ≠ 0))
  let vals := hits.map (fun q => extract S B q.1 (q.2.1 * B ^ q.1) q.2.2)
  match listMinInt vals with
  | some v => v.toNat
  | none => 0

theorem largeOrder_eq {a : ℕ} {B r : ℤ} (w : ℤ → G) (S : ℕ → ℤ → ℤ → G)
    (hS : ∀ k C H, S k C H = sumAt w B k C H)
    (ha : 1 ≤ a) (hB : 2 ≤ B) (ho : Odd B)
    (hr : 8 * (a : ℤ) * B ≤ r) (htop : r < 8 * (a : ℤ) * B ^ a)
    (hw : ∀ j, w j ≠ 0 ↔ r ∣ j) :
    (largeOrder S a B : ℤ) = r := by
  have hvalid := extract_valid w B S hS
  have hleast := order_isLeast ha hB ho hr htop hw hvalid
  let hits := (orderList a B).filter (fun q => decide (S q.1 (q.2.1 * B ^ q.1) q.2.2 ≠ 0))
  let vals := hits.map (fun q => extract S B q.1 (q.2.1 * B ^ q.1) q.2.2)
  have hvals : ∀ j, j ∈ vals ↔ j ∈ orderResults w a B (extract S B) := by
    intro j
    simp only [vals, hits, List.mem_map, List.mem_filter, decide_eq_true_eq,
      orderResults, Set.mem_setOf_eq, hS]
    constructor
    · rintro ⟨⟨k, A, H⟩, ⟨hq, hne⟩, rfl⟩
      exact ⟨k, A, H, mem_orderList.mp hq, hne, rfl⟩
    · rintro ⟨k, A, H, hq, hne, rfl⟩
      exact ⟨(k, A, H), ⟨mem_orderList.mpr hq, hne⟩, rfl⟩
  have hr_mem : r ∈ vals := (hvals r).mpr hleast.1
  unfold largeOrder
  change ((match listMinInt vals with | some v => v.toNat | none => 0 : ℕ) : ℤ) = r
  cases hmin : listMinInt vals with
  | none =>
      have hemp : vals = [] := (listMinInt_spec vals).1.mp hmin
      rw [hemp] at hr_mem
      cases hr_mem
  | some v =>
      obtain ⟨hv_mem, hv_le⟩ := (listMinInt_spec vals).2 v hmin
      have hvr : v = r := le_antisymm (hv_le r hr_mem) (hleast.2 ((hvals v).mp hv_mem))
      subst hvr
      exact Int.toNat_of_nonneg (by nlinarith)

/-- Computable maximal scale `k ∈ [1, a]` with `8 * a * B^k ≤ r`. -/
def findScale (a : ℕ) (B r : ℤ) : ℕ :=
  let ks := (List.range a).map (· + 1) |>.filter (fun k => decide (8 * (a : ℤ) * B ^ k ≤ r))
  ks.foldl max 1

private theorem foldl_max_ge (l : List ℕ) (init : ℕ) :
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max init a)
      refine ⟨(le_max_left init a).trans h1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hl
      · exact (le_max_right init x).trans h1
      · exact h2 x hl

private theorem foldl_max_mem (l : List ℕ) (init : ℕ) :
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  induction l generalizing init with
  | nil => left; rfl
  | cons a l ih =>
      simp only [List.foldl_cons]
      rcases ih (max init a) with heq | hmem
      · rcases le_total init a with h | h
        · right; rw [heq, max_eq_right h]; exact List.mem_cons_self
        · left; rw [heq, max_eq_left h]
      · right; exact List.mem_cons_of_mem a hmem

theorem findScale_spec {a : ℕ} {B r : ℤ} (ha : 1 ≤ a)
    (hr : 8 * (a : ℤ) * B ≤ r) (htop : r < 8 * (a : ℤ) * B ^ a) :
    Scale a B r (findScale a B r) := by
  let ks := ((List.range a).map (· + 1)).filter (fun k => decide (8 * (a : ℤ) * B ^ k ≤ r))
  have h1_mem : 1 ∈ ks := by
    simp only [ks, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
    exact ⟨⟨0, by omega, rfl⟩, by simpa using hr⟩
  have hmem : findScale a B r ∈ ks := by
    unfold findScale
    rcases foldl_max_mem ks 1 with heq | hm
    · rw [heq]; exact h1_mem
    · exact hm
  simp only [ks, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hmem
  obtain ⟨⟨k0, hk0, hkeq⟩, hle⟩ := hmem
  have hk_lt : findScale a B r < a := by
    by_contra hge
    have hka : findScale a B r = a := by omega
    rw [hka] at hle
    omega
  refine ⟨by omega, hk_lt, hle, ?_⟩
  by_contra hle1
  push Not at hle1
  have hk1_mem : findScale a B r + 1 ∈ ks := by
    simp only [ks, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
    exact ⟨⟨findScale a B r, hk_lt, rfl⟩, hle1⟩
  have hmax := (foldl_max_ge ks 1).2 (findScale a B r + 1) hk1_mem
  change findScale a B r + 1 ≤ findScale a B r at hmax
  omega

/-- Computable list of residue-query pairs `(A, H)` matching `ResidueQuery a B r k`. -/
def residueList (a : ℕ) (B r : ℤ) (k : ℕ) : List (ℤ × ℤ) :=
  (intRange 0 (lastCenter r B k)).flatMap fun A =>
    (intRange 0 (budget a B)).map fun H => (A, H)

theorem mem_residueList {a k : ℕ} {B r A H : ℤ} :
    (A, H) ∈ residueList a B r k ↔ ResidueQuery a B r k A H := by
  unfold residueList
  simp only [List.mem_flatMap, List.mem_map, mem_intRange, Prod.mk.injEq]
  constructor
  · rintro ⟨A', ⟨h1, h2⟩, H', ⟨h3, h4⟩, rfl, rfl⟩
    exact ⟨h1, h2, h3, h4⟩
  · intro h
    exact ⟨A, ⟨h.center_lo, h.center_hi⟩, H, ⟨h.shell_lo, h.shell_hi⟩, rfl, rfl⟩

/-- Computable logarithm recovery on large orders given `r = addOrderOf P` and scale `k`. -/
def largeLog (S : ℕ → ℤ → ℤ → G) (a : ℕ) (B : ℤ) (r : ℕ) (k : ℕ) : Option ℕ :=
  let hits := (residueList a B r k).filter (fun q => decide (S k (q.1 * B ^ k) q.2 ≠ 0))
  let vals := hits.map (fun q => (extract S B k (q.1 * B ^ k) q.2) % (r : ℤ))
  match listMinInt vals with
  | some v => some v.toNat
  | none => none

theorem largeLog_valid {E : Type*} [AddCommGroup E] {P Q : E}
    {a r : ℕ} {B : ℤ} (w : ℤ → G) (S : ℕ → ℤ → ℤ → G)
    (hS : ∀ k C H, S k C H = sumAt w B k C H)
    (ha : 1 ≤ a) (hB : 2 ≤ B) (ho : Odd B)
    (hord : addOrderOf P = r) (hrpos : 0 < r)
    (hs : Scale a B r (findScale a B r))
    (hw : ∀ j : ℤ, w j ≠ 0 ↔ j • P = Q) :
    ECIdentity.Search.Valid P Q (largeLog S a B r (findScale a B r)) := by
  have hvalid := extract_valid w B S hS
  have hone : OneClass w r := by
    intro i j hi hj
    have hi' := (hw i).mp hi
    have hj' := (hw j).mp hj
    have hsub : (i - j) • P = 0 := by rw [sub_zsmul, hi', hj', add_neg_cancel]
    rw [← hord]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
  have hred : ∀ j : ℤ, w j ≠ 0 → w (j % (r : ℤ)) ≠ 0 := by
    intro j hj
    rw [hw] at hj ⊢
    have hdiv : ((r : ℤ) * (j / (r : ℤ))) • P = 0 := by
      rw [mul_comm, mul_zsmul, natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero, zsmul_zero]
    have hsum : ((r : ℤ) * (j / (r : ℤ)) + j % (r : ℤ)) • P = j • P := by
      rw [Int.mul_ediv_add_emod]
    calc
      (j % (r : ℤ)) • P = 0 + (j % (r : ℤ)) • P := (zero_add _).symm
      _ = ((r : ℤ) * (j / (r : ℤ))) • P + (j % (r : ℤ)) • P := by rw [hdiv]
      _ = ((r : ℤ) * (j / (r : ℤ)) + j % (r : ℤ)) • P := (add_zsmul _ _ _).symm
      _ = j • P := hsum
      _ = Q := hj
  set k := findScale a B r
  let hits := (residueList a B r k).filter (fun q => decide (S k (q.1 * B ^ k) q.2 ≠ 0))
  let vals := hits.map (fun q => (extract S B k (q.1 * B ^ k) q.2) % (r : ℤ))
  have hvals : ∀ j, j ∈ vals ↔ j ∈ residueResults w a B r k (extract S B) := by
    intro j
    simp only [vals, hits, List.mem_map, List.mem_filter, decide_eq_true_eq,
      residueResults, Set.mem_setOf_eq, hS]
    constructor
    · rintro ⟨⟨A, H⟩, ⟨hq, hne⟩, rfl⟩
      exact ⟨A, H, mem_residueList.mp hq, hne, rfl⟩
    · rintro ⟨A, H, hq, hne, rfl⟩
      exact ⟨(A, H), ⟨mem_residueList.mpr hq, hne⟩, rfl⟩
  unfold largeLog
  change ECIdentity.Search.Valid P Q (match listMinInt vals with | some v => some v.toNat | none => none)
  cases hmin : listMinInt vals with
  | none =>
      have hemp : vals = [] := (listMinInt_spec vals).1.mp hmin
      intro ⟨n, hn⟩
      have hall : ∀ A H, ResidueQuery a B r k A H → sumAt w B k (A * B ^ k) H = 0 := by
        intro A H hq
        by_contra hsum
        have hmem : (extract S B k (A * B ^ k) H) % (r : ℤ) ∈ vals :=
          (hvals _).mpr ⟨A, H, hq, hsum, rfl⟩
        rw [hemp] at hmem
        cases hmem
      have hzero := (all_zero_iff ha hB ho hs hone hred).mp hall (n : ℤ)
      have hne' : w (n : ℤ) ≠ 0 := (hw (n : ℤ)).mpr (by rwa [natCast_zsmul])
      exact hne' hzero
  | some m =>
      obtain ⟨hm_mem, _⟩ := (listMinInt_spec vals).2 m hmin
      have hm_res : m ∈ residueResults w a B r k (extract S B) := (hvals m).mp hm_mem
      obtain ⟨A, H, _, hsum_ne, hm_eq⟩ := hm_res
      have hwit := hvalid k (A * B ^ k) H hsum_ne
      have hm_nonneg : 0 ≤ m := by
        rw [← hm_eq]
        exact Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hrpos.ne')
      have hm_lt : m < (r : ℤ) := by
        rw [← hm_eq]
        exact Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hrpos)
      have hm_hit : m.toNat • P = Q := by
        have := hred _ hwit.1
        rw [hm_eq, hw] at this
        rwa [← natCast_zsmul, Int.toNat_of_nonneg hm_nonneg]
      refine ⟨by rw [hord]; omega, hm_hit, ?_⟩
      intro n hn
      have hdiv : (r : ℤ) ∣ ((n : ℤ) - m) := by
        have h1 : ((n : ℤ) - m) • P = 0 := by
          rw [sub_zsmul, natCast_zsmul, hn, ← hm_hit, ← natCast_zsmul,
            Int.toNat_of_nonneg hm_nonneg, add_neg_cancel]
        rw [← hord]
        exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr h1
      have hmod : (n : ℤ) % (r : ℤ) = m := by
        have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
        rwa [Int.emod_eq_of_lt hm_nonneg hm_lt] at this
      have hle : m ≤ (n : ℤ) := by
        rw [← hmod]
        have h1 : (n : ℤ) % (r : ℤ) = ((n % r : ℕ) : ℤ) := rfl
        rw [h1]
        exact_mod_cast Nat.mod_le n r
      omega

/-- Complete computable odd-component sphere solver. -/
def sphereOdd {E : Type*} [AddCommGroup E] [DecidableEq E]
    (P Q : E) (a : ℕ) (B : ℤ)
    (S_ord S_log : ℕ → ℤ → ℤ → G) : Answer :=
  match smallOrder P (8 * a * B.toNat) with
  | some r => (r, smallLog P Q r)
  | none =>
      let r := largeOrder S_ord a B
      let k := findScale a B r
      (r, largeLog S_log a B r k)

/-- Master Section 4 correctness theorem: `sphereOdd` returns the exact pair
`(addOrderOf P, least_dlog)` on every odd component with `m • P = 0` and `m ≤ B^a`! -/
theorem sphereOdd_correct {E : Type*} [AddCommGroup E] [DecidableEq E]
    {P Q : E} {a m : ℕ} {B : ℤ}
    (ha : 1 ≤ a) (hB : 2 ≤ B) (ho : Odd B)
    (hmpos : 0 < m) (hmP : m • P = 0) (hcap : (m : ℤ) ≤ B ^ a)
    (w_ord w_log : ℤ → G) (S_ord S_log : ℕ → ℤ → ℤ → G)
    (hS_ord : ∀ k C H, S_ord k C H = sumAt w_ord B k C H)
    (hS_log : ∀ k C H, S_log k C H = sumAt w_log B k C H)
    (hw_ord : ∀ j : ℤ, w_ord j ≠ 0 ↔ j • P = 0)
    (hw_log : ∀ j : ℤ, w_log j ≠ 0 ↔ j • P = Q) :
    ECSolve.Primary.Correct P Q (sphereOdd P Q a B S_ord S_log) := by
  have hfin : IsOfFinAddOrder P := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hmpos, hmP⟩
  have hord_pos : 0 < addOrderOf P := addOrderOf_pos_iff.mpr hfin
  have hord_le : addOrderOf P ≤ m := Nat.le_of_dvd hmpos (addOrderOf_dvd_of_nsmul_eq_zero hmP)
  unfold sphereOdd
  cases hsmall : smallOrder P (8 * a * B.toNat) with
  | some r =>
      obtain ⟨hreq, hrpos, _⟩ := (smallOrder_spec P (8 * a * B.toNat)).1 r hsmall
      exact ⟨hreq, smallLog_spec hreq.symm hrpos⟩
  | none =>
      have hgt : 8 * a * B.toNat < addOrderOf P := by
        by_contra hle
        push Not at hle
        exact (smallOrder_spec P (8 * a * B.toNat)).2 hsmall (addOrderOf P) hord_pos hle
          (addOrderOf_nsmul_eq_zero P)
      have hge : 8 * (a : ℤ) * B ≤ (addOrderOf P : ℤ) := by
        have hBpos : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by omega)
        have hgt' : ((8 * a * B.toNat : ℕ) : ℤ) < (addOrderOf P : ℤ) := by exact_mod_cast hgt
        push_cast at hgt'
        rw [hBpos] at hgt'
        omega
      have htop : (addOrderOf P : ℤ) < 8 * (a : ℤ) * B ^ a :=
        top_of_power_bound ha hB ((Int.ofNat_le.mpr hord_le).trans hcap)
      have hdiv_iff : ∀ j : ℤ, w_ord j ≠ 0 ↔ (addOrderOf P : ℤ) ∣ j := fun j =>
        (hw_ord j).trans addOrderOf_dvd_iff_zsmul_eq_zero.symm
      have hr_eq : (largeOrder S_ord a B : ℤ) = (addOrderOf P : ℤ) :=
        largeOrder_eq w_ord S_ord hS_ord ha hB ho hge htop hdiv_iff
      have hr_nat : largeOrder S_ord a B = addOrderOf P := Int.ofNat.inj hr_eq
      have hscale : Scale a B (largeOrder S_ord a B : ℤ) (findScale a B (largeOrder S_ord a B : ℤ)) := by
        rw [hr_eq]
        exact findScale_spec ha hge htop
      refine ⟨hr_nat, ?_⟩
      exact largeLog_valid w_log S_log hS_log ha hB ho hr_nat.symm (hr_nat ▸ hord_pos) hscale hw_log

/-- Bridge directly to `ECSolve.Primary.reference`: plugging any correct odd-component
solver into `ECSolve.Primary.decode Count.annihilator` agrees identically with `reference`! -/
theorem decode_sphereOdd_eq_reference (D : CurveInput)
    (oddFn : CurveInput → ℕ → Answer)
    (hodd : ∀ E m, Ready E m → ECSolve.Primary.Correct E.P E.Q (oddFn E m)) :
    ECSolve.Primary.decode ECSolve.Count.annihilator oddFn D = ECSolve.Primary.reference D :=
  ECSolve.Primary.complete_eq (hodd _ _ (ECSolve.Primary.projected_ready D))

end SphereAlgorithm

end Sqrt12.SphereSearch

#print axioms Sqrt12.SphereSearch.smallOrder_spec
#print axioms Sqrt12.SphereSearch.smallLog_spec
#print axioms Sqrt12.SphereSearch.extract_valid
#print axioms Sqrt12.SphereSearch.largeOrder_eq
#print axioms Sqrt12.SphereSearch.findScale_spec
#print axioms Sqrt12.SphereSearch.largeLog_valid
#print axioms Sqrt12.SphereSearch.sphereOdd_correct
#print axioms Sqrt12.SphereSearch.decode_sphereOdd_eq_reference
