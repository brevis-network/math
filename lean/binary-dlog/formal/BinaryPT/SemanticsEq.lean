import BinaryPT.SemanticsPrim

/-!
# Equality by simultaneous binary-stack pops

The two subtrees are isolated in reverse order on two private stacks.
The finite control remembers whether the portions already popped agree.
A missing bit opposite a present bit counts as a mismatch. Reaching the
ends of both stacks triggers emission of the resulting boolean.
-/

namespace BinaryPT.StackVM.Equality

open Machine

def slot (w : Word) (i : Fin 64) : Word := if i = 0 then w else []
def write (e : Edit) (i : Fin 64) : Edit := if i = 0 then e else .keep

theorem slot_nil : slot [] = fun _ => [] := by funext i; simp [slot]

theorem write_slot (e : Edit) (w : Word) :
    (fun i => (write e i).apply (slot w i)) = slot (e.apply w) := by
  funext i
  by_cases h : i = 0 <;> simp [write, slot, h, Edit.apply]

def bank (s a u v : Word) : Store := ⟨s, a, u, [], slot v⟩

theorem bank_empty (s a : Word) : bank s a [] [] = io s a := by rw [bank, slot_nil]; rfl

def layout (first : Bool) (q : Scan) (a w : Word) : Store :=
  ⟨q.input, a, if first then q.output else w, q.pending, slot (if first then w else q.output)⟩

def scan (first : Bool) (v : View) : Action :=
  let e := scanEdit v
  if first then e else { e with buffer := .keep, work := write e.buffer }

def extract (first : Bool) : Machine := primeScan.seq (loop scanning (atom (scan first)))

theorem scan_step (first : Bool) (q : Scan) (a w : Word) (h : q.pending ≠ []) :
    (atom (scan first)).Runs (layout first q a w) (layout first q.step a w) 1 := by
  suffices perform (layout first q a w) (scan first (observe (layout first q a w))) =
      layout first q.step a w by
    rw [← this]
    exact atom_runs _ _
  cases first
  · simp only [scan, Bool.false_eq_true, if_false, perform, layout, write_slot]
    rcases q with ⟨s, acc, d⟩
    cases d with
    | nil => exact (h rfl).elim
    | cons c d =>
      cases s with
      | nil => rfl
      | cons b s =>
        cases s with
        | nil => cases b <;> rfl
        | cons e s => cases b <;> cases e <;> rfl
  · rcases q with ⟨s, acc, d⟩
    cases d with
    | nil => exact (h rfl).elim
    | cons c d =>
      cases s with
      | nil => rfl
      | cons b s =>
        cases s with
        | nil => cases b <;> rfl
        | cons e s => cases b <;> cases e <;> rfl

theorem extract_runs (first : Bool) (x : Tree) (s a w : Word) :
    (extract first).Runs (layout first ⟨x.bits ++ s, [], []⟩ a w)
      (layout first ⟨s, x.bits.reverse, []⟩ a w) (1 + (x.width * 2 + 1)) := by
  let q : Scan := ⟨x.bits ++ s, [], [true]⟩
  let qs := fun j => Scan.step^[j] q
  have hstart : primeScan.Runs (layout first ⟨x.bits ++ s, [], []⟩ a w)
      (layout first (qs 0) a w) 1 :=
    atom_runs (fun _ => { idle with marks := .push true }) _
  have hlast : qs x.width = ⟨s, x.bits.reverse, []⟩ := Scan.complete x s
  have hg (j : ℕ) (hj : j < x.width) :
      scanning (observe (layout first (qs j) a w)) = true := by
    have hm : (qs j).pending ≠ [] := Scan.pending_before x s [] hj
    change (qs j).pending.head?.isSome = true
    cases he : (qs j).pending with
    | nil => exact (hm he).elim
    | cons => rfl
  have hb (j : ℕ) (hj : j < x.width) :
      (atom (scan first)).Runs (layout first (qs j) a w) (layout first (qs (j+1)) a w) 1 := by
    rw [show qs (j+1) = Scan.step (qs j) from Function.iterate_succ_apply' _ _ _]
    exact scan_step _ _ _ _ (Scan.pending_before x s [] hj)
  have he : scanning (observe (layout first (qs x.width) a w)) = false := by rw [hlast]; rfl
  have hr := loop_series (fun j => layout first (qs j) a w) x.width hg hb he
  rw [hlast] at hr
  exact hstart.seq hr

def popBoth : Action := { idle with buffer := .pop, work := write .pop }

/-- The optional inner state is an equality flag. A final additional
transition prefixes the digit token of one to its number terminator. -/
def compareBits : Machine where
  Q := Option Bool
  start := some true
  trans
    | none, _ => (none, { idle with main := .push₂ true true })
    | some b, v =>
      if v.buffer.1.isSome || (v.work 0).1.isSome then
        (some (some (b && decide (v.buffer.1 = (v.work 0).1))), popBoth)
      else (if b then some none else none, { idle with main := .push₂ false false })

theorem popBoth_step (s a u v : Word) (b : Bool)
    (h : u.head?.isSome || v.head?.isSome) :
    compareBits.step (some (some b), bank s a u v) =
      (some (some (b && decide (u.head? = v.head?))), bank s a u.tail v.tail) := by
  have e : perform (bank s a u v) popBoth = bank s a u.tail v.tail := by
    simp only [perform, bank, popBoth, write_slot]
    rfl
  change ((if u.head?.isSome || v.head?.isSome then
      (some (some (b && decide (u.head? = v.head?))), popBoth)
    else (if b then some none else none, { idle with main := .push₂ false false })).1,
    perform (bank s a u v) (if u.head?.isSome || v.head?.isSome then
      (some (some (b && decide (u.head? = v.head?))), popBoth)
    else (if b then some none else none, { idle with main := .push₂ false false })).2) = _
  rw [if_pos h, e]

theorem compare_empty (s a : Word) (b : Bool) :
    compareBits.Executes (some (some b), bank s a [] [])
      (io ((Tree.num b.toNat).bits ++ s) a) 2 := by
  rw [bank_empty]
  cases b
  · exact .next (.done _ _)
  · exact .next (.next (.done _ _))

theorem compare_bound (n : ℕ) (s a u v : Word) (b : Bool) (h : u.length + v.length ≤ n) :
    compareBits.Executes (some (some b), bank s a u v)
      (io ((Tree.num (b && decide (u = v)).toNat).bits ++ s) a) (n+2) := by
  induction n generalizing u v b with
  | zero =>
    have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
    have hv : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst u v
    simpa using compare_empty s a b
  | succ n ih =>
    by_cases hn : u.head?.isSome || v.head?.isSome
    · apply Executes.next
      rw [popBoth_step s a u v b hn]
      have ht : u.tail.length + v.tail.length ≤ n := by
        cases u <;> cases v <;> simp_all only [List.head?_nil, Option.isSome_none,
          Bool.or_self, Bool.false_eq_true, List.tail_nil, List.tail_cons, List.length_nil,
          List.length_cons] <;> omega
      have he : (b && decide (u = v)) =
          ((b && decide (u.head? = v.head?)) && decide (u.tail = v.tail)) := by
        cases u <;> cases v <;> simp [Bool.and_assoc]
        rfl
      rw [he]
      exact ih _ _ _ ht
    · have hu : u = [] := by cases u <;> simp_all
      have hv : v = [] := by cases v <;> simp_all
      subst u v
      simpa using (compare_empty s a b).mono (show 2 ≤ n + 1 + 2 by omega)

theorem compare_runs (x y : Tree) (s a : Word) :
    compareBits.Runs (bank s a x.bits.reverse y.bits.reverse)
      (io ((Tree.num (decide (x = y)).toNat).bits ++ s) a) (2*x.width + 2*y.width + 2) := by
  have h := compare_bound (2*x.width + 2*y.width) s a x.bits.reverse y.bits.reverse true
    (by rw [List.length_reverse, List.length_reverse, Tree.bits_length, Tree.bits_length])
  have he : x.bits.reverse = y.bits.reverse ↔ x = y := by
    constructor
    · intro h
      apply Tree.bits_injective
      simpa using congrArg List.reverse h
    · rintro rfl; rfl
  simp only [he, Bool.true_and] at h
  exact h

def onPairs : Machine :=
  unpairTag.seq ((extract true).seq ((extract false).seq compareBits))

theorem onPairs_runs (x y : Tree) (s a : Word) :
    onPairs.Runs (io ((Tree.pair x y).bits ++ s) a)
      (io ((Tree.num (decide (x = y)).toNat).bits ++ s) a)
      (1 + ((1 + (x.width * 2 + 1)) + ((1 + (y.width * 2 + 1)) +
        (2*x.width + 2*y.width + 2)))) := by
  have h₁ := extract_runs true x (y.bits ++ s) a []
  have h₂ := extract_runs false y s a x.bits.reverse
  have h₀ := unpairTag_runs x y s a
  rw [← bank_empty (x.bits ++ (y.bits ++ s)) a] at h₀
  exact h₀.seq (h₁.seq (h₂.seq (compare_runs x y s a)))

end BinaryPT.StackVM.Equality

namespace BinaryPT.StackVM

open Machine

theorem Implements.eq : Implements .eq := by
  refine Implements.linear (m := branch pairHead Equality.onPairs (replaceTree (.num 1))) ?_
  rintro (n | ⟨x, y⟩) s a
  · have h := Runs.no (a := Equality.onPairs) (pairHead_num n s a)
      (replaceTree_runs (.num n) (.num 1) s a)
    exact h.mono (by simp only [moveCost, Tree.width, Nat.size_one]; omega)
  · have h := Runs.yes (b := replaceTree (.num 1)) (pairHead_pair x y s a)
      (Equality.onPairs_runs x y s a)
    exact h.mono (by simp only [Tree.width]; omega)

end BinaryPT.StackVM
