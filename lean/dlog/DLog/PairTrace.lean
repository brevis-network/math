import DLog.BallInputs

/-!
# The actual sequence of modular queries in the signed-ball search

The lists in this file are a mathematical record for summing nonuniform
charges. They follow the successful and failing branches of the counted
search. The algorithm need not store this record.
-/

namespace DLog.PairTrace

open DLog.BallSearch

variable {G : Type*} {n k N M p : ℕ} {C : ℤ}

/-- One call to the modular counter, after fixing a coordinate. -/
structure Request (G : Type*) where
  center : ℤ
  rank : ℕ
  radius : ℕ
  target : G

def Bounded (n : ℕ) (z : Request G) : Prop :=
  z.center.natAbs ≤ 2 ^ (9 * n + 2) ∧ z.rank < axes n ∧ z.radius ≤ axes n * ballBase n ^ 2

def Matches (n : ℕ) (xs : List (Request G)) (m : ℕ) : Prop :=
  xs.length = m ∧ ∀ z ∈ xs, Bounded n z

private theorem nil_matches : Matches n ([] : List (Request G)) 0 := by
  simp [Matches]

private theorem cons_matches {z : Request G} {xs : List (Request G)} {m : ℕ}
    (hz : Bounded n z) (hx : Matches n xs m) : Matches n (z :: xs) (1 + m) := by
  constructor
  · rw [List.length_cons, hx.1, Nat.add_comm]
  · intro q hq
    rcases List.mem_cons.mp hq with he | ht
    · exact he.symm ▸ hz
    · exact hx.2 q ht

private theorem append_matches {xs ys : List (Request G)} {a b : ℕ}
    (hx : Matches n xs a) (hy : Matches n ys b) : Matches n (xs ++ ys) (a + b) := by
  constructor
  · rw [List.length_append, hx.1, hy.1]
  · intro q hq
    exact (List.mem_append.mp hq).elim (hx.2 q) (hy.2 q)

/-- Skip infeasible coordinates. Record every actual test including
the successful one, then stop as soon as it succeeds. -/
def scan (f : Tester G) (B k : ℕ) (C : ℤ) (N : ℕ) (h : G) :
    List ℤ → List (Request G)
  | [] => []
  | t :: ts =>
    if t.natAbs ^ 2 ≤ N then
      ⟨C + t * (B : ℤ) ^ k, k, N - t.natAbs ^ 2, h⟩ ::
        (if f (C + t * (B : ℤ) ^ k) k (N - t.natAbs ^ 2) h then []
         else scan f B k C N h ts)
    else scan f B k C N h ts

theorem scan_matches (f : Tester G) (h : G) (hn : 0 < n) (hk : k + 1 ≤ axes n)
    (hC : CenterOK n (k + 1) C) (hN : N ≤ axes n * ballBase n ^ 2) (ts : List ℤ)
    (hs : ∀ t ∈ ts, t ∈ choices (axes n) (ballBase n)) :
    Matches n (scan f (ballBase n) k C N h ts) (scanCounted f (ballBase n) k C N h ts).1 := by
  induction ts with
  | nil => exact nil_matches
  | cons t ts ih =>
    have hi := ih (fun y hy => hs _ (List.mem_cons_of_mem _ hy))
    have hz : Bounded n (⟨C + t * (ballBase n : ℤ) ^ k, k, N - t.natAbs ^ 2, h⟩ : Request G) :=
      ⟨(hC.step hk (hs t (by simp))).bound hn, hk, (Nat.sub_le _ _).trans hN⟩
    by_cases ht : t.natAbs ^ 2 ≤ N
    · cases hv : f (C + t * (ballBase n : ℤ) ^ k) k (N - t.natAbs ^ 2) h with
      | false =>
        simp only [scan, scanCounted, ht, hv, if_true, Bool.false_eq_true, if_false]
        exact cons_matches hz hi
      | true =>
        simp only [scan, scanCounted, ht, hv, if_true]
        exact cons_matches hz nil_matches
    · simpa only [scan, scanCounted, ht, if_false] using hi

/-- Continue only down the single coordinate selected by `scanCounted`. -/
def descent (a B : ℕ) (f : Tester G) (h : G) : ℕ → ℤ → ℕ → List (Request G)
  | 0, _, _ => []
  | k + 1, C, N =>
    let xs := scan f B k C N h (choices a B)
    match (scanCounted f B k C N h (choices a B)).2 with
    | none => xs
    | some t => xs ++ descent a B f h k (C + t * (B : ℤ) ^ k) (N - t.natAbs ^ 2)

private def first {α β : Type*} (result : α → ℕ × Option β)
    (trace : α → List (Request G)) : List α → List (Request G)
  | [] => []
  | x :: xs =>
    match (result x).2 with
    | some _ => trace x
    | none => trace x ++ first result trace xs

private theorem first_matches {α β : Type*} {result : α → ℕ × Option β}
    {trace : α → List (Request G)} {xs : List α}
    (h : ∀ x ∈ xs, Matches n (trace x) (result x).1) :
    Matches n (first result trace xs) (firstCounted result xs).1 := by
  induction xs with
  | nil => exact nil_matches
  | cons x xs ih =>
    have hx := h x (by simp)
    have hi := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    rw [first, firstCounted]
    dsimp only
    cases (result x).2 with
    | none => exact append_matches hx hi
    | some => exact hx

private theorem flat_matches {α β : Type*} {result : α → ℕ × β}
    {trace : α → List (Request G)} {xs : List α}
    (h : ∀ x ∈ xs, Matches n (trace x) (result x).1) :
    Matches n (xs.flatMap trace) ((xs.map result).map Prod.fst).sum := by
  induction xs with
  | nil => exact nil_matches
  | cons x xs ih =>
    have hx := h x (by simp)
    have hi := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_cons, List.map_cons, List.map_cons, List.sum_cons]
    exact append_matches hx hi

section Search

variable [Group G] [DecidableEq G]

theorem descent_matches (g h : G) (f : Tester G) (hn : 0 < n) (hk : k ≤ axes n)
    (hC : CenterOK n k C) (hN : N ≤ axes n * ballBase n ^ 2) :
    Matches n (descent (axes n) (ballBase n) f h k C N)
      (extractCounted g (axes n) (ballBase n) f h k C N).1 := by
  induction k generalizing C N with
  | zero => exact nil_matches
  | succ k ih =>
    have hs := scan_matches f h hn hk hC hN (choices (axes n) (ballBase n)) (fun _ hx => hx)
    rw [descent, extractCounted]
    dsimp only
    cases he : (scanCounted f (ballBase n) k C N h (choices (axes n) (ballBase n))).2 with
    | none => exact hs
    | some t =>
      have ht := List.mem_of_find?_eq_some
        ((scanCounted_spec f (ballBase n) k C N h (choices (axes n) (ballBase n))).2.symm.trans he)
      exact append_matches hs (ih (by omega) (hC.step hk ht)
        ((Nat.sub_le N (t.natAbs ^ 2)).trans hN))

def membership (g h : G) (M a B : ℕ) (f : Tester G) : List (Request G) :=
  first (fun A => extractCounted g a B f h a (center B a A) (a * B ^ 2))
    (fun A => descent a B f h a (center B a A) (a * B ^ 2))
    (List.range (M / B ^ a + 1))

theorem membership_matches (g h : G) (f : Tester G) (hn : 0 < n) (hM : M ≤ 2 ^ n) :
    Matches n (membership g h M (axes n) (ballBase n) f)
      (memberCounted g h M (axes n) (ballBase n) f).1 :=
  first_matches fun _ hA => descent_matches g h f hn le_rfl (member_center_ok hM hA) le_rfl

def order (g : G) (M a B : ℕ) (f : Tester G) : List (Request G) :=
  if (trials g a B).Nonempty then []
  else (probeList M a B).flatMap fun z => descent a B f 1 z.1 (center B z.1 z.2) (a * B ^ 2)

theorem order_matches (g : G) (f : Tester G) (hn : 0 < n) (hM : M ≤ 2 ^ n) :
    Matches n (order g M (axes n) (ballBase n) f)
      (orderCounted g M (axes n) (ballBase n) f).1 := by
  unfold order orderCounted
  by_cases ht : (trials g (axes n) (ballBase n)).Nonempty
  · rw [if_pos ht, dif_pos ht]
    exact nil_matches
  · rw [if_neg ht, dif_neg ht]
    dsimp only [orderResults]
    refine flat_matches ?_
    rintro ⟨k,A⟩ hp
    have hm := mem_probeList.mp hp
    exact descent_matches g 1 f hn (Finset.mem_Icc.mp (Finset.mem_product.mp hm).1).2
      (order_center_ok hM hm) le_rfl

def solve (g h : G) (M a B : ℕ) (f : Tester G) : List (Request G) :=
  let xs := membership g h M a B f
  match (memberCounted g h M a B f).2 with
  | none => xs
  | some _ => xs ++ order g M a B f

theorem solve_matches (g h : G) (f : Tester G) (hn : 0 < n) (hM : M ≤ 2 ^ n) :
    Matches n (solve g h M (axes n) (ballBase n) f)
      (solveCounted g h M (axes n) (ballBase n) f).1 := by
  have hm := membership_matches g h f hn hM
  rw [solve, solveCounted]
  dsimp only
  cases (memberCounted g h M (axes n) (ballBase n) f).2 with
  | none => exact hm
  | some => exact append_matches hm (order_matches g f hn hM)

end Search

/-- Mathematical query trace for the counted modular search. -/
def requests (g h : (ZMod p)ˣ) (f : ModCounter p) : List (Request (ZMod p)ˣ) :=
  let n := Nat.clog 2 p
  if 2 ≤ ballBase n then solve g h (p - 1) (axes n) (ballBase n) (nonzero f)
  else []

theorem requests_spec (g h : (ZMod p)ˣ) (f : ModCounter p) (hn : 0 < Nat.clog 2 p) :
    (requests g h f).length = (BallSearch.run g h f).1 ∧
    ∀ z ∈ requests g h f, Bounded (Nat.clog 2 p) z := by
  unfold requests BallSearch.run
  dsimp only
  split
  · exact solve_matches g h _ hn ((Nat.sub_le _ _).trans (Nat.le_pow_clog (by decide) p))
  · exact nil_matches

end DLog.PairTrace
