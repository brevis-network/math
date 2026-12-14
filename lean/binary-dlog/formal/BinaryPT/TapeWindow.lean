import BinaryPT.TapeColumns

/-!
# A finite window for aligned stack edits

When the tape head reads the old column at depth `i + 2`, the control
holds the preceding four columns. A missing predecessor signals the
left boundary even if the first few cells are themselves blank.
-/

namespace BinaryPT.SingleTape

open StackVM

structure Window where
  prev₂ : Option Column
  prev : Option Column
  here : Column
  next : Column
  deriving Fintype, DecidableEq

def initial (c d : Column) : Window := ⟨none, none, c, d⟩

instance : Inhabited Window := ⟨initial default default⟩

def advance (w : Window) (c : Column) : Window := ⟨w.prev, some w.here, w.next, c⟩

def view (c d : Column) : View :=
  ⟨(c.main, d.main), (c.aux, d.aux), (c.buffer, d.buffer), (c.marks, d.marks),
    fun j => (c.work j, d.work j)⟩

private def emitBit (get : Column → Option Bool) (w : Window) (c : Column) :
    Edit → Option Bool
  | .keep => get w.here
  | .pop => get w.next
  | .pop₂ => get c
  | .push b => w.prev.elim (some b) get
  | .push₂ b d => w.prev.elim (some b) fun _ => w.prev₂.elim (some d) get
  | .replace b => w.prev.elim (some b) fun _ => get w.here

/-- One fixed finite table computes the new column on all tracks. -/
def emit (a : Action) (w : Window) (c : Column) : Column :=
  ⟨emitBit Bank.main w c a.main, emitBit Bank.aux w c a.aux,
    emitBit Bank.buffer w c a.buffer, emitBit Bank.marks w c a.marks,
    fun j => emitBit (fun x => x.work j) w c (a.work j)⟩

/-- The invariant for an output depth, independent of the action chosen. -/
def window (s : Store) : ℕ → Window
  | 0 => initial (column s 0) (column s 1)
  | 1 => ⟨none, some (column s 0), column s 1, column s 2⟩
  | i + 2 => ⟨some (column s i), some (column s (i+1)), column s (i+2), column s (i+3)⟩

theorem view_column (s : Store) : view (column s 0) (column s 1) = observe s := by
  simp only [view, column, observe, peek, List.head?_eq_getElem?, List.getElem?_tail]

theorem window_zero (s : Store) : window s 0 = initial (column s 0) (column s 1) := rfl

theorem window_succ (s : Store) (i : ℕ) :
    window s (i+1) = advance (window s i) (column s (i+2)) := by
  match i with
  | 0 | 1 | _ + 2 => rfl

private theorem emitBit_window (s : Store) (i : ℕ) (e : Edit)
    (get : Column → Option Bool) (xs : Word) (h : ∀ j, get (column s j) = xs[j]?) :
    emitBit get (window s i) (column s (i+2)) e = (e.apply xs)[i]? := by
  match i with
  | 0 | 1 | _ + 2 =>
    cases e <;> simp only [window, initial, emitBit, Option.elim, Edit.apply, h,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_tail]

/-- Rewriting the scanned cell realizes the correct bit on every track,
including at or beyond the end of any individual word. -/
theorem emit_window (s : Store) (a : Action) (i : ℕ) :
    emit a (window s i) (column s (i+2)) = column (perform s a) i := by
  have hw (j : Fin 64) := emitBit_window s i (a.work j) (fun c => c.work j) (s.work j)
    (fun _ => rfl)
  rw [emit, emitBit_window s i a.main Bank.main s.main (fun _ => rfl),
    emitBit_window s i a.aux Bank.aux s.aux (fun _ => rfl),
    emitBit_window s i a.buffer Bank.buffer s.buffer (fun _ => rfl),
    emitBit_window s i a.marks Bank.marks s.marks (fun _ => rfl), funext hw]
  rfl

end BinaryPT.SingleTape
