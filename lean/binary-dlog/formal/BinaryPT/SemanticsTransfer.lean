import BinaryPT.SemanticsVM
import BinaryPT.SemanticsStack

/-!
# Tree operations implemented by the finite-control machine

The scanner and the reverse copy use one test and one local edit per
iteration. All routines below count both. The pending stack supplies the
stopping condition, independently of the data underneath the tree.
-/

namespace BinaryPT.StackVM

def Bank.flip {α : Type} (s : Bank α) : Bank α :=
  ⟨s.aux, s.main, s.buffer, s.marks, s.work⟩

namespace Machine

/-- Execute a routine with the two caller stacks interchanged. -/
def flip (m : Machine) : Machine where
  Q := m.Q
  start := m.start
  trans q v :=
    let p := m.trans q v.flip
    (p.1, p.2.flip)

variable {m : Machine} {g : View → Bool} {s t : Store} {i : ℕ}

theorem Executes.flip {c : m.State} (h : m.Executes c t i) :
    m.flip.Executes (c.1, c.2.flip) t.flip i := by
  induction h with
  | done => exact .done _ _
  | next _ ih => exact .next ih

theorem Runs.flip (h : m.Runs s t i) : m.flip.Runs s.flip t.flip i := Executes.flip h

/-- A loop invariant with a uniform per-body time bound. -/
theorem loop_series (xs : ℕ → Store) (n : ℕ)
    (hg : ∀ j < n, g (observe (xs j)) = true)
    (hb : ∀ j < n, m.Runs (xs j) (xs (j+1)) i)
    (he : g (observe (xs n)) = false) :
    (loop g m).Runs (xs 0) (xs n) (n * (i + 1) + 1) := by
  induction n generalizing xs with
  | zero =>
    rw [Nat.zero_mul]
    exact loop_stop he _
  | succ n ih =>
    have h := ih (fun j => xs (j+1)) (fun j hj => hg (j+1) (by omega))
      (fun j hj => hb (j+1) (by omega)) he
    have r := Runs.loop_go (hg 0 (Nat.succ_pos _)) (hb 0 (Nat.succ_pos _)) h
    rw [Nat.succ_mul]
    exact r.mono (by omega)

end Machine

open Machine

def scanStore (q : Scan) (a : Word) : Store := ⟨q.input, a, q.output, q.pending, fun _ => []⟩

def scanEdit (v : View) : Action :=
  match v.main with
  | (some false, some false) =>
    { idle with main := .pop₂, buffer := .push₂ false false, marks := .pop }
  | (some false, some true) =>
    { idle with main := .pop₂, buffer := .push₂ true false, marks := .push true }
  | (some true, some b) =>
    { idle with main := .pop₂, buffer := .push₂ b true }
  | _ => idle

def scanning (v : View) : Bool := v.marks.1.isSome

def scanLoop : Machine := loop scanning (atom scanEdit)

theorem scan_atom (q : Scan) (a : Word) (h : q.pending ≠ []) :
    (atom scanEdit).Runs (scanStore q a) (scanStore q.step a) 1 := by
  suffices perform (scanStore q a) (scanEdit (observe (scanStore q a))) = scanStore q.step a by
    rw [← this]
    exact atom_runs _ _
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

theorem scan_loop (x : Tree) (s a : Word) :
    scanLoop.Runs (scanStore ⟨x.bits ++ s, [], [true]⟩ a)
      (scanStore ⟨s, x.bits.reverse, []⟩ a) (x.width * 2 + 1) := by
  let q : Scan := ⟨x.bits ++ s, [], [true]⟩
  let qs := fun j => Scan.step^[j] q
  have hlast : qs x.width = ⟨s, x.bits.reverse, []⟩ := Scan.complete x s
  have hg (j : ℕ) (hj : j < x.width) : scanning (observe (scanStore (qs j) a)) = true := by
    have hm : (qs j).pending ≠ [] := Scan.pending_before x s [] hj
    change (qs j).pending.head?.isSome = true
    cases he : (qs j).pending with
    | nil => exact (hm he).elim
    | cons => rfl
  have hb (j : ℕ) (hj : j < x.width) :
      (atom scanEdit).Runs (scanStore (qs j) a) (scanStore (qs (j+1)) a) 1 := by
    rw [show qs (j+1) = Scan.step (qs j) from Function.iterate_succ_apply' _ _ _]
    exact scan_atom _ _ (Scan.pending_before x s [] hj)
  have he : scanning (observe (scanStore (qs x.width) a)) = false := by rw [hlast]; rfl
  have hr := loop_series (fun j => scanStore (qs j) a) x.width hg hb he
  rw [hlast] at hr
  exact hr

def emitEdit (l r : Bool) (v : View) : Action :=
  match v.buffer.1 with
  | some b => { idle with main := if l then .push b else .keep,
                           aux := if r then .push b else .keep, buffer := .pop }
  | none => idle

def emitting (v : View) : Bool := v.buffer.1.isSome

def emitLoop (l r : Bool) : Machine := loop emitting (atom (emitEdit l r))

theorem emit_loop (l r : Bool) (buf s a : Word) :
    (emitLoop l r).Runs (scanStore ⟨s, buf, []⟩ a)
      (io (if l then buf.reverse ++ s else s) (if r then buf.reverse ++ a else a))
      (buf.length * 2 + 1) := by
  induction buf generalizing s a with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, ite_self, List.length_nil]
    exact loop_stop (g := emitting) rfl _
  | cons b buf ih =>
    let u := if l then b :: s else s
    let v := if r then b :: a else a
    have hstep : (atom (emitEdit l r)).Runs (scanStore ⟨s, b :: buf, []⟩ a)
        (scanStore ⟨u, buf, []⟩ v) 1 := by
      cases l <;> cases r <;> exact atom_runs _ _
    have h := Runs.loop_go (g := emitting) rfl hstep (ih u v)
    have ht : (1 + (buf.length * 2 + 1)) + 1 = (b :: buf).length * 2 + 1 := by
      rw [List.length_cons]
      omega
    rw [ht] at h
    cases l <;> cases r <;> simpa [u, v, emitLoop] using h

def primeScan : Machine := atom (fun _ => { idle with marks := .push true })

/-- Move the first tree on the main stack to the selected destinations. -/
def transfer (l r : Bool) : Machine := primeScan.seq (scanLoop.seq (emitLoop l r))

def moveCost (x : Tree) : ℕ := 6 * x.width + 3

theorem transfer_runs (l r : Bool) (x : Tree) (s a : Word) :
    (transfer l r).Runs (io (x.bits ++ s) a)
      (io (if l then x.bits ++ s else s) (if r then x.bits ++ a else a)) (moveCost x) := by
  have hstart : primeScan.Runs (io (x.bits ++ s) a)
      (scanStore ⟨x.bits ++ s, [], [true]⟩ a) 1 :=
    atom_runs (fun _ => { idle with marks := .push true }) _
  have hem := emit_loop l r x.bits.reverse s a
  rw [List.reverse_reverse, List.length_reverse, Tree.bits_length] at hem
  exact (hstart.seq ((scan_loop x s a).seq hem)).mono (by unfold moveCost; omega)

def duplicate : Machine := transfer true true
def discard : Machine := transfer false false
def stash : Machine := transfer false true
def restore : Machine := stash.flip

theorem duplicate_runs (x : Tree) (s a : Word) :
    duplicate.Runs (io (x.bits ++ s) a) (io (x.bits ++ s) (x.bits ++ a)) (moveCost x) :=
  transfer_runs true true x s a

theorem discard_runs (x : Tree) (s a : Word) :
    discard.Runs (io (x.bits ++ s) a) (io s a) (moveCost x) :=
  transfer_runs false false x s a

theorem stash_runs (x : Tree) (s a : Word) :
    stash.Runs (io (x.bits ++ s) a) (io s (x.bits ++ a)) (moveCost x) :=
  transfer_runs false true x s a

theorem restore_runs (x : Tree) (s a : Word) :
    restore.Runs (io s (x.bits ++ a)) (io (x.bits ++ s) a) (moveCost x) :=
  (stash_runs x a s).flip

def pairTag : Machine := atom (fun _ => { idle with main := .push₂ false true })
def unpairTag : Machine := atom (fun _ => { idle with main := .pop₂ })

theorem pairTag_runs (x y : Tree) (s a : Word) :
    pairTag.Runs (io (x.bits ++ (y.bits ++ s)) a) (io ((Tree.pair x y).bits ++ s) a) 1 := by
  simp only [Tree.bits, List.cons_append, List.append_assoc]
  exact atom_runs (fun _ => { idle with main := .push₂ false true }) _

theorem unpairTag_runs (x y : Tree) (s a : Word) :
    unpairTag.Runs (io ((Tree.pair x y).bits ++ s) a) (io (x.bits ++ (y.bits ++ s)) a) 1 := by
  simp only [Tree.bits, List.cons_append, List.append_assoc]
  exact atom_runs (fun _ => { idle with main := .pop₂ }) _

def pushWord : Word → Machine
  | [] => atom (fun _ => idle)
  | b :: bs => (pushWord bs).seq (atom (fun _ => { idle with main := .push b }))

theorem pushWord_runs (w s a : Word) :
    (pushWord w).Runs (io s a) (io (w ++ s) a) (w.length + 1) := by
  induction w with
  | nil => exact atom_runs (fun _ => idle) _
  | cons b bs ih =>
    exact ih.seq (atom_runs (fun _ => { idle with main := .push b }) _)

end BinaryPT.StackVM
