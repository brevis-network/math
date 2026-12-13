import DLog.BallFourier
import DLog.PairTrace

/-!
# Replaying the adaptive trace of the ball search

The accuracy assumption may be restricted to the actual requests of one
execution. We use the same trace as the cost accounting. The trace records
only feasible candidates and stops after each first success. No trace or
direct count is used by the executable Fourier solver.
-/

namespace DLog.BallTrace

open DLog.BallSearch
open DLog.BallCRT (Query Needed)
open DLog.BallFourier (Evaluator interpret Local)
open DLog.PairTrace (Request requests scan descent membership)

variable {G α β : Type*} {p : ℕ}

def test (q : Request G) (f : Tester G) : Bool := f q.center q.rank q.radius q.target

/-- Replay preserves both the answer and the counter. -/
structure Certificate (P : G → Prop) (f : Tester G)
    (l : List (Request G)) (run : Tester G → ℕ × α) : Prop where
  target : ∀ q ∈ l, P q.target
  replay : ∀ g, (∀ q ∈ l, test q f = test q g) → run f = run g

variable {P : G → Prop} {f : Tester G} {l : List (Request G)} {R : Tester G → ℕ × α}

private theorem empty (a : α) : Certificate P f [] (fun _ => (0, a)) :=
  ⟨by simp, fun _ _ => rfl⟩

private theorem single {q : Request G} (hq : P q.target) :
    Certificate P f [q] (fun g => (1, test q g)) :=
  ⟨by simpa, fun _ h => congrArg (fun z => (1, z)) (h q (by simp))⟩

private def chain (R : Tester G → ℕ × α) (K : α → Tester G → ℕ × β) (f : Tester G) :
    ℕ × β :=
  let x := R f
  let y := K x.2 f
  (x.1 + y.1, y.2)

private theorem Certificate.chain {m : List (Request G)} {K : α → Tester G → ℕ × β}
    (h : Certificate P f l R) (hk : Certificate P f m (K (R f).2)) :
    Certificate P f (l ++ m) (chain R K) := by
  refine ⟨fun q hq => (List.mem_append.mp hq).elim (h.target q) (hk.target q), ?_⟩
  intro g he
  have hr := h.replay g (fun q hq => he q (List.mem_append_left _ hq))
  have hs := hk.replay g (fun q hq => he q (List.mem_append_right _ hq))
  dsimp only [DLog.BallTrace.chain]
  rw [← hr, hs]

private theorem Certificate.map (h : Certificate P f l R) (u : α → β) :
    Certificate P f l (fun g => ((R g).1, u (R g).2)) :=
  ⟨h.target, fun g he => congrArg (fun x => (x.1, u x.2)) (h.replay g he)⟩

/-! ## Scan and descend along the single selected coordinate -/

theorem scan_spec (f : Tester G) (B k : ℕ) (C : ℤ) (N : ℕ) {v : G} (hv : P v)
    (ts : List ℤ) :
    Certificate P f (scan f B k C N v ts) (fun g => scanCounted g B k C N v ts) := by
  induction ts with
  | nil => exact empty none
  | cons t ts ih =>
    by_cases ht : t.natAbs ^ 2 ≤ N
    · let q : Request G := ⟨C + t * (B : ℤ) ^ k, k, N - t.natAbs ^ 2, v⟩
      let K (ok : Bool) (g : Tester G) :=
        if ok then (0, some t) else scanCounted g B k C N v ts
      have he : (fun g => scanCounted g B k C N v (t :: ts)) =
          chain (fun g => (1, test q g)) K := by
        funext g
        simp only [scanCounted, if_pos ht, chain, K, test, q]
        split <;> rfl
      rw [he, scan, if_pos ht]
      refine Certificate.chain (K := K) (single (q := q) hv) ?_
      change Certificate P f (if test q f then [] else _) (K (test q f))
      cases test q f with
      | false => exact ih
      | true => exact empty (some t)
    · simp only [scan, scanCounted, if_neg ht]
      exact ih

/-- A locally named recursion lets us reason about the first-success
portion of the membership trace without changing its public interface. -/
private def first (result : α → ℕ × Option β) (trace : α → List (Request G)) :
    List α → List (Request G)
  | [] => []
  | x :: xs =>
    match (result x).2 with
    | some _ => trace x
    | none => trace x ++ first result trace xs

private theorem first_spec (R : Tester G → α → ℕ × Option β) (l : α → List (Request G))
    (f : Tester G) (xs : List α) (h : ∀ x, Certificate P f (l x) (fun z => R z x)) :
    Certificate P f (first (R f) l xs) (fun z => firstCounted (R z) xs) := by
  induction xs with
  | nil => exact empty none
  | cons x xs ih =>
    let K (o : Option β) (z : Tester G) :=
      match o with
      | none => firstCounted (R z) xs
      | some y => (0, some y)
    have he : (fun z => firstCounted (R z) (x :: xs)) = chain (fun z => R z x) K := by
      funext z
      simp only [firstCounted, chain, K]
      cases (R z x).2 <;> rfl
    have hl : first (R f) l (x :: xs) = l x ++
        (match (R f x).2 with | none => first (R f) l xs | some _ => []) := by
      rw [first]
      cases (R f x).2 <;> simp
    rw [he, hl]
    refine Certificate.chain (K := K) (h x) ?_
    cases (R f x).2 with
    | none => exact ih
    | some y => exact empty (some y)

section Search

variable [Group G] [DecidableEq G]

theorem descent_spec (g : G) (f : Tester G) (a B k : ℕ) (C : ℤ) (N : ℕ)
    {v : G} (hv : P v) :
    Certificate P f (descent a B f v k C N) (fun z => extractCounted g a B z v k C N) := by
  induction k generalizing C N with
  | zero => exact empty _
  | succ k ih =>
    let K (o : Option ℤ) (z : Tester G) :=
      match o with
      | none => (0, none)
      | some t => extractCounted g a B z v k (C + t * (B : ℤ) ^ k) (N - t.natAbs ^ 2)
    have he : (fun z => extractCounted g a B z v (k + 1) C N) =
        chain (fun z => scanCounted z B k C N v (choices a B)) K := by
      funext z
      simp only [extractCounted, chain, K]
      cases (scanCounted z B k C N v (choices a B)).2 <;> rfl
    have hl : descent a B f v (k + 1) C N = scan f B k C N v (choices a B) ++
        match (scanCounted f B k C N v (choices a B)).2 with
        | none => []
        | some t => descent a B f v k (C + t * (B : ℤ) ^ k) (N - t.natAbs ^ 2) := by
      rw [descent]
      cases (scanCounted f B k C N v (choices a B)).2 <;> simp
    rw [he, hl]
    refine Certificate.chain (K := K) (scan_spec f B k C N hv _) ?_
    cases (scanCounted f B k C N v (choices a B)).2 with
    | none => exact empty none
    | some t => exact ih _ _

theorem member_spec (g h : G) (f : Tester G) (M a B : ℕ) (hh : P h) :
    Certificate P f (membership g h M a B f) (memberCounted g h M a B) := by
  let R (z : Tester G) (A : ℕ) := extractCounted g a B z h a (center B a A) (a * B ^ 2)
  let L (A : ℕ) := descent a B f h a (center B a A) (a * B ^ 2)
  have he : membership g h M a B f = first (R f) L (List.range (M / B ^ a + 1)) := by
    rw [membership]
    generalize List.range (M / B ^ a + 1) = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [first, ← ih]; rfl
  rw [he]
  exact first_spec R L f _ fun _ => descent_spec g f _ _ _ _ _ hh

theorem order_spec (g : G) (f : Tester G) (M a B : ℕ) (h1 : P 1) :
    Certificate P f (PairTrace.order g M a B f) (orderCounted g M a B) := by
  let L (x : ℕ × ℕ) := descent a B f 1 x.1 (center B x.1 x.2) (a * B ^ 2)
  let F (z : Tester G) (x : ℕ × ℕ) :=
    extractCounted g a B z 1 x.1 (center B x.1 x.2) (a * B ^ 2)
  have h (x : ℕ × ℕ) : Certificate P f (L x) (fun z => F z x) :=
    descent_spec g f _ _ _ _ _ h1
  by_cases ht : (trials g a B).Nonempty
  · have he : orderCounted g M a B = fun _ => (0, (trials g a B).min' ht) := by
      funext z
      rw [orderCounted, dif_pos ht]
    rw [PairTrace.order, if_pos ht, he]
    exact empty _
  · rw [PairTrace.order, if_neg ht]
    refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨x, _, hq⟩ := List.mem_flatMap.mp hq
      exact (h x).target q hq
    · intro z he
      have hr : orderResults g M a B f = orderResults g M a B z := by
        unfold orderResults
        exact List.map_congr_left fun x hx => (h x).replay z fun q hq =>
          he q (List.mem_flatMap.mpr ⟨x, hx, hq⟩)
      rw [orderCounted, orderCounted, hr]

theorem search_spec (g h : G) (f : Tester G) (M a B : ℕ) :
    Certificate (fun v => v = h ∨ v = 1) f (PairTrace.solve g h M a B f)
      (solveCounted g h M a B) := by
  let K (o : Option ℤ) (z : Tester G) :=
    match o with
    | none => (0, none)
    | some y => ((orderCounted g M a B z).1, some (residue (orderCounted g M a B z).2 y))
  have he : solveCounted g h M a B = chain (memberCounted g h M a B) K := by
    funext z
    simp only [solveCounted, chain, K]
    cases (memberCounted g h M a B z).2 <;> rfl
  have hl : PairTrace.solve g h M a B f = membership g h M a B f ++
      match (memberCounted g h M a B f).2 with
      | none => []
      | some _ => PairTrace.order g M a B f := by
    rw [PairTrace.solve]
    cases (memberCounted g h M a B f).2 <;> simp
  rw [he, hl]
  refine Certificate.chain (K := K) (member_spec g h f M a B (Or.inl rfl)) ?_
  cases (memberCounted g h M a B f).2 with
  | none => exact empty none
  | some y => exact (order_spec g f M a B (P := fun v => v = h ∨ v = 1)
      (Or.inr rfl)).map (fun m => some (residue m y))

end Search

/-! ## Which modular requests require a transform? -/

variable {g h : (ZMod p)ˣ} {F F' : ModCounter p} {d : ℕ} {S : Evaluator}

theorem targets {q : Request (ZMod p)ˣ} (hq : q ∈ requests g h F) :
    2 ≤ ballBase (Nat.clog 2 p) ∧ (q.target = h ∨ q.target = 1) := by
  simp only [requests] at hq
  split at hq
  · exact ⟨by assumption, (search_spec g h (nonzero F) _ _ _).target q hq⟩
  · simp at hq

theorem replay (he : ∀ q ∈ requests g h F, test q (nonzero F) = test q (nonzero F')) :
    BallSearch.run g h F = BallSearch.run g h F' := by
  simp only [BallSearch.run]
  split
  · rename_i hb
    simp only [requests, if_pos hb] at he
    exact (search_spec g h (nonzero F) _ _ _).replay (nonzero F') he
  · rfl

def query (g : (ZMod p)ˣ) (d : ℕ) (q : Request (ZMod p)ˣ) : Query p :=
  let n := Nat.clog 2 p
  ⟨g, q.target, axes n, ballBase n, d, q.center, q.rank, q.radius⟩

/-- Remove the singleton shortcuts before forming the accuracy hypothesis. -/
def queries (g h : (ZMod p)ˣ) (d : ℕ) (F : ModCounter p) : List (Query p) :=
  ((requests g h F).filter fun q => decide (0 < q.rank ∧ 0 < q.radius)).map (query g d)

theorem queries_length [Fact p.Prime] (g h : (ZMod p)ˣ) (d : ℕ) (F : ModCounter p) :
    (queries g h d F).length ≤ (BallSearch.run g h F).1 := by
  have hn := Nat.clog_pos (by decide : 1 < 2) (Fact.out : p.Prime).one_lt
  rw [queries, List.length_map, ← (PairTrace.requests_spec g h F hn).1]
  exact List.length_filter_le _ _

theorem query_needed [Fact p.Prime] {Q : Query p} (hQ : Q ∈ queries g h d F) :
    Needed g h d Q := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hQ
  obtain ⟨hvisit, hpos⟩ := List.mem_filter.mp hq
  obtain ⟨hk, hN⟩ := of_decide_eq_true hpos
  obtain ⟨hb, ht⟩ := targets hvisit
  have hn := Nat.clog_pos (by decide : 1 < 2) (Fact.out : p.Prime).one_lt
  obtain ⟨hc, hr, hs⟩ := (PairTrace.requests_spec g h F hn).2 q hvisit
  exact ⟨rfl, ht, rfl, rfl, rfl, hb, hc, hk, hr, hN, hs⟩

/-! ## Correctness using only the estimates on one execution path -/

open DLog.BallPhase (Task)

def reference (g : (ZMod p)ˣ) : ModCounter p :=
  let n := Nat.clog 2 p
  BallLift.counter g (axes n) (ballBase n) (BallLimit.digits n)

noncomputable def oracle (g : (ZMod p)ˣ) (d : ℕ) (T : Task → ℂ) : ModCounter p :=
  BallCRT.counter g d (BallFourier.residueComplex T)

def counter (g : (ZMod p)ˣ) (d : ℕ) (S : Evaluator) : ModCounter p :=
  BallCRT.counter g d (BallFourier.residue S)

/-- The list of relevant calls may be taken either from the given solver
or from the exact reference. Only one of the two hypotheses is needed. -/
def AccurateOn (g h : (ZMod p)ˣ) (d : ℕ) (F : ModCounter p) (T : Task → ℂ) : Prop :=
  ∀ Q ∈ queries g h d F, ∀ r ∈ Q.primes, Local Q r T

variable {T : Task → ℂ}

theorem accurateOn_of_accurate [Fact p.Prime] (hs : BallFourier.Accurate g h d T) :
    AccurateOn g h d F T :=
  fun Q hQ => hs Q (query_needed hQ)

theorem probe_eq [Fact p.Prime] (hd : 0 < d) (hs : AccurateOn g h d F T)
    {q : Request (ZMod p)ˣ} (hq : q ∈ requests g h F) :
    test q (nonzero (oracle g d T)) = test q (nonzero (reference g)) := by
  let Q := query g d q
  have hn := Nat.clog_pos (by decide : 1 < 2) (Fact.out : p.Prime).one_lt
  have ha := (PairTrace.requests_spec g h F hn).2 q hq
  have hr : reference g q.center q.rank q.radius q.target =
      (BallSearch.count Q.g Q.B Q.C Q.k Q.N Q.h : ZMod p) :=
    BallLift.countsMod g _ _ (BallFourier.ball_digits_pos p) _ _ _ _ ha.2.1.le ha.2.2
  apply congrArg (fun z : ZMod p => decide (z ≠ 0))
  change Q.answer (BallFourier.residueComplex T Q) = _
  rw [hr]
  by_cases he : Q.k = 0 ∨ Q.N = 0
  · exact Q.answer_singleton he _
  have hQ : Q ∈ queries g h d F := by
    refine List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true ?_⟩, rfl⟩
    change 0 < Q.k ∧ 0 < Q.N
    omega
  have hf := (query_needed hQ).fits hd
  rw [Query.answer, if_neg he]
  refine Q.count_eq hf fun r hr => ?_
  have hspec := Q.prime_spec hr
  have : Fact r.Prime := ⟨hspec.1⟩
  exact BallFourier.residueComplex_modEq Q hf hspec.2.2.2.1 (hs Q hQ r hr)

/-- Sufficient accuracy on the adaptive path of the complex-input solver. -/
theorem runComplex_eq [Fact p.Prime] (hd : 0 < d)
    (hs : AccurateOn g h d (oracle g d T) T) :
    BallFourier.runComplex g h d T = BallLift.run g h :=
  replay (F := oracle g d T) (F' := reference g) fun _ hq => probe_eq hd hs hq

/-- The reference path is independent of the supplied estimates. -/
theorem runComplex_eq_of_reference [Fact p.Prime] (hd : 0 < d)
    (hs : AccurateOn g h d (reference g) T) :
    BallFourier.runComplex g h d T = BallLift.run g h :=
  (replay (F := reference g) (F' := oracle g d T) fun _ hq => (probe_eq hd hs hq).symm).symm

theorem runComplex_correct [Fact p.Prime] (hd : 0 < d)
    (hs : AccurateOn g h d (oracle g d T) T) :
    match (BallFourier.runComplex g h d T).2 with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  rw [runComplex_eq hd hs]
  exact BallLift.run_correct g h

theorem run_eq [Fact p.Prime] (hd : 0 < d)
    (hs : AccurateOn g h d (counter g d S) (interpret S)) :
    BallFourier.run g h d S = BallLift.run g h := by
  rw [counter, BallFourier.residue_eq] at hs
  exact (BallFourier.run_eq_complex g h d S).trans (runComplex_eq hd hs)

theorem run_eq_of_reference [Fact p.Prime] (hd : 0 < d)
    (hs : AccurateOn g h d (reference g) (interpret S)) :
    BallFourier.run g h d S = BallLift.run g h :=
  (BallFourier.run_eq_complex g h d S).trans (runComplex_eq_of_reference hd hs)

/-- Executable inversion only needs accurate estimates at actual calls. -/
theorem solve_correct [Fact p.Prime] (hd : 0 < d)
    (hs : AccurateOn g h d (counter g d S) (interpret S)) :
    match BallFourier.solve g h d S with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  rw [BallFourier.solve, run_eq hd hs]
  exact BallLift.run_correct g h

theorem solve_correct_of_reference [Fact p.Prime] (hd : 0 < d)
    (hs : AccurateOn g h d (reference g) (interpret S)) :
    match BallFourier.solve g h d S with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  rw [BallFourier.solve, run_eq_of_reference hd hs]
  exact BallLift.run_correct g h

end DLog.BallTrace
