import BinaryPT.SemanticsBits
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.DeriveFintype

/-!
# A deterministic finite-control machine with binary stacks

The alphabet consists of two bits and the empty-stack observation.
A transition can inspect the top two positions of each of a fixed number
of stacks. It changes the finite control and issues one elementary edit
per stack. It cannot inspect a tail or perform a numerical operation.
The transition table has finite domain and finite codomain.

The main and auxiliary stacks have caller-supplied suffixes. A subroutine
returns with both suffixes intact and with all private stacks empty.
-/

namespace BinaryPT.StackVM

abbrev Word := List Bool

/-- A fixed number of registers, independent of the program and input. -/
structure Bank (α : Type) where
  main : α
  aux : α
  buffer : α
  marks : α
  work : Fin 64 → α
  deriving Fintype

abbrev Store := Bank Word
abbrev Peek := Option Bool × Option Bool
abbrev View := Bank Peek

/-- The leftmost element of a word is the top of the stack. -/
def peek (s : Word) : Peek := (s.head?, s.tail.head?)

def observe (s : Store) : View :=
  ⟨peek s.main, peek s.aux, peek s.buffer, peek s.marks, fun i => peek (s.work i)⟩

def io (s a : Word) : Store := ⟨s, a, [], [], fun _ => []⟩

inductive Edit where
  | keep
  | pop
  | pop₂
  | push (b : Bool)
  | push₂ (b c : Bool)
  | replace (b : Bool)
  deriving Fintype, DecidableEq, Repr

def Edit.apply : Edit → Word → Word
  | .keep, s => s
  | .pop, s => s.tail
  | .pop₂, s => s.tail.tail
  | .push b, s => b :: s
  | .push₂ b c, s => b :: c :: s
  | .replace b, s => b :: s.tail

abbrev Action := Bank Edit

def idle : Action := ⟨.keep, .keep, .keep, .keep, fun _ => .keep⟩

def perform (s : Store) (a : Action) : Store :=
  ⟨a.main.apply s.main, a.aux.apply s.aux, a.buffer.apply s.buffer, a.marks.apply s.marks,
    fun i => (a.work i).apply (s.work i)⟩

@[simp] theorem perform_idle (s : Store) : perform s idle = s := rfl

/-- Control symbols need only form a finite type. No unbounded data is
available to the transition function. Returning none halts the machine. -/
structure Machine where
  Q : Type
  [finite : Finite Q]
  start : Q
  trans : Q → View → Option Q × Action

attribute [instance] Machine.finite

namespace Machine

/-- The whole lookup table, including possible actions, ranges over a
finite space once the control alphabet is fixed. -/
theorem finite_tables (m : Machine) : Finite (m.Q → View → Option m.Q × Action) :=
  inferInstance

abbrev State (m : Machine) := Option m.Q × Store

def step (m : Machine) : m.State → m.State
  | (none, s) => (none, s)
  | (some q, s) =>
    let v := m.trans q (observe s)
    (v.1, perform s v.2)

/-- A stopped machine may have unused time. Every nonterminal transition
consumes exactly one unit. -/
inductive Executes (m : Machine) : m.State → Store → ℕ → Prop
  | done (s : Store) (n : ℕ) : Executes m (none, s) s n
  | next {q : m.Q} {s t : Store} {n : ℕ} (h : Executes m (m.step (some q, s)) t n) :
      Executes m (some q, s) t (n+1)

def Runs (m : Machine) (s t : Store) (n : ℕ) : Prop :=
  m.Executes (some m.start, s) t n

variable {m : Machine} {c : m.State} {s t u : Store} {i j : ℕ}

theorem Executes.mono (h : m.Executes c t i) (hij : i ≤ j) : m.Executes c t j := by
  induction h generalizing j with
  | done => exact .done _ _
  | next _ ih =>
    cases j with
    | zero => omega
    | succ j => exact .next (ih (by omega))

theorem Runs.mono (h : m.Runs s t i) (hij : i ≤ j) : m.Runs s t j :=
  Executes.mono h hij

theorem Executes.iterate (h : m.Executes c t i) : m.step^[i] c = (none, t) := by
  induction h with
  | done => exact Function.iterate_fixed (by rfl) _
  | next _ ih => rw [Function.iterate_succ_apply]; exact ih

theorem Runs.iterate (h : m.Runs s t i) :
    m.step^[i] (some m.start, s) = (none, t) := Executes.iterate h

theorem Runs.unique (h : m.Runs s t i) (h' : m.Runs s u j) : t = u := by
  have h₁ := (h.mono (Nat.le_max_left i j)).iterate
  have h₂ := (h'.mono (Nat.le_max_right i j)).iterate
  exact (Prod.mk.inj (h₁.symm.trans h₂)).2

/-- Change the control alphabet. A former halt continues at k. -/
def redirect {A B X : Type} (f : A → B) (k : Option B) (c : Option A × X) :
    Option B × X :=
  (match c.1 with | some q => some (f q) | none => k, c.2)

theorem Executes.redirect_to {m' : Machine} (h : m.Executes c t i)
    (f : m.Q → m'.Q) (k : Option m'.Q)
    (sim : ∀ q v, m'.trans (f q) v = redirect f k (m.trans q v))
    (tail : m'.Executes (k, t) u j) :
    m'.Executes (redirect f k c) u (i + j) := by
  induction h with
  | done => exact tail.mono (Nat.le_add_left _ _)
  | @next q s t n h ih =>
    rw [Nat.succ_add]
    apply Executes.next
    rw [step, sim]
    exact ih tail

/-- One transition, with a finite table of actions. -/
def atom (a : View → Action) : Machine where
  Q := Unit
  start := ()
  trans := fun _ v => (none, a v)

theorem atom_runs (a : View → Action) (s : Store) :
    (atom a).Runs s (perform s (a (observe s))) 1 :=
  .next (.done _ 0)

def seq (a b : Machine) : Machine where
  Q := a.Q ⊕ b.Q
  start := .inl a.start
  trans
    | .inl q, v => redirect Sum.inl (some (.inr b.start)) (a.trans q v)
    | .inr q, v => redirect Sum.inr none (b.trans q v)

def branch (g : View → Bool) (a b : Machine) : Machine where
  Q := Option (a.Q ⊕ b.Q)
  start := none
  trans
    | none, v => (some (some (if g v then .inl a.start else .inr b.start)), idle)
    | some (.inl q), v => redirect (fun p => some (.inl p)) none (a.trans q v)
    | some (.inr q), v => redirect (fun p => some (.inr p)) none (b.trans q v)

def loop (g : View → Bool) (a : Machine) : Machine where
  Q := Option a.Q
  start := none
  trans
    | none, v => (if g v then some (some a.start) else none, idle)
    | some q, v => redirect some (some none) (a.trans q v)

variable {a b : Machine} {g : View → Bool}

theorem Runs.seq (ha : a.Runs s t i) (hb : b.Runs t u j) : (a.seq b).Runs s u (i+j) := by
  have hb' := Executes.redirect_to (m' := a.seq b) hb Sum.inr none
    (fun _ _ => rfl) (.done u 0)
  rw [Nat.add_zero] at hb'
  exact Executes.redirect_to (m' := a.seq b) ha Sum.inl (some (.inr b.start))
    (fun _ _ => rfl) hb'

theorem Runs.yes (hg : g (observe s) = true) (ha : a.Runs s t i) :
    (branch g a b).Runs s t (i+1) := by
  have ha' := Executes.redirect_to (m' := branch g a b) ha (fun p => some (.inl p)) none
    (fun _ _ => rfl) (.done t 0)
  rw [Nat.add_zero] at ha'
  apply Executes.next
  simp only [step, branch, hg, if_true, perform_idle]
  exact ha'

theorem Runs.no (hg : g (observe s) = false) (hb : b.Runs s t i) :
    (branch g a b).Runs s t (i+1) := by
  have hb' := Executes.redirect_to (m' := branch g a b) hb (fun p => some (.inr p)) none
    (fun _ _ => rfl) (.done t 0)
  rw [Nat.add_zero] at hb'
  apply Executes.next
  simp only [step, branch, hg, Bool.false_eq_true, if_false, perform_idle]
  exact hb'

theorem loop_stop (hg : g (observe s) = false) (a : Machine) :
    (loop g a).Runs s s 1 := by
  apply Executes.next
  simp only [step, loop, hg, Bool.false_eq_true, if_false, perform_idle]
  exact .done _ _

theorem Runs.loop_go (hg : g (observe s) = true) (ha : a.Runs s t i)
    (hl : (loop g a).Runs t u j) : (loop g a).Runs s u (i+j+1) := by
  have ha' := Executes.redirect_to (m' := loop g a) ha some (some none)
    (fun _ _ => rfl) hl
  apply Executes.next
  simp only [step, loop, hg, if_true, perform_idle]
  exact ha'

end Machine

/-- A primitive implementation must preserve arbitrary suffixes and clean
up its temporary stacks. The exponent may depend on the instruction. -/
def Implements (p : Prim) : Prop :=
  ∃ m : Machine, ∃ d : ℕ, ∀ (x : Tree) (s a : Word),
    m.Runs (io (x.bits ++ s) a) (io ((p.act x).bits ++ s) a)
      ((x.width + (p.act x).width + 2)^d)

/-- The arithmetic tasks isolated from the compiler. -/
def Arithmetic : Prop := Implements .width ∧ ∀ op : Op, Implements (.op op)

end BinaryPT.StackVM
