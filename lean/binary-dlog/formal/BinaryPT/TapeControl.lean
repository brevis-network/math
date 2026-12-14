import BinaryPT.TapeWindow
import Mathlib.Computability.TuringMachine.PostTuringMachine

/-!
# Finite control for the single-tape simulation

Each transition performs one TM0 instruction. The first two input
columns are saved and erased before scanning, so writes trail the
read cursor by two columns. A blank output starts the return sweep.
-/

namespace BinaryPT.SingleTape

open StackVM Turing

/-- The forward state separates writing a column from moving right. -/
inductive Phase (Q : Type) where
  | ready (q : Option Q)
  | toSecond (q : Q) (c : Column)
  | second (q : Q) (c : Column)
  | forward (q : Option Q) (a : Action) (w : Window)
  | sweep (q : Option Q) (a : Action) (w : Window)
  | rewind (q : Option Q)
  deriving Fintype

abbrev Control (m : Machine) := Phase m.Q

instance (m : Machine) : Inhabited (Control m) := ⟨.ready (some m.start)⟩

instance (m : Machine) : Finite (Control m) := by
  let _ := Fintype.ofFinite m.Q
  exact Fintype.finite (inferInstance : Fintype (Phase m.Q))

/-- The complete transition table, including the terminal control. -/
def machine (m : Machine) : TM0.Machine Column (Control m)
  | .ready none, _ => none
  | .ready (some q), c => some (.toSecond q c, .write default)
  | .toSecond q c, _ => some (.second q c, .move .right)
  | .second q c, d =>
      let v := m.trans q (view c d)
      some (.forward v.1 v.2 (initial c d), .write default)
  | .forward q a w, _ => some (.sweep q a w, .move .right)
  | .sweep q a w, c =>
      if emit a w c = default then some (.rewind q, .move .left)
      else some (.forward q a (advance w c), .write (emit a w c))
  | .rewind q, c =>
      if c = default then some (.ready q, .move .right)
      else some (.rewind q, .move .left)

abbrev Cfg (m : Machine) := TM0.Cfg Column (Control m)

/-- Exactly `n` successful TM0 steps. A halt before step `n` yields `none`. -/
def Steps (m : Machine) (n : ℕ) (c d : Cfg m) : Prop :=
  (fun z : Option (Cfg m) => z.bind (TM0.step (machine m)))^[n] (some c) = some d

namespace Steps

variable {m : Machine} {c d e : Cfg m} {i j : ℕ}

theorem refl : Steps m 0 c c := rfl

theorem single (h : TM0.step (machine m) c = some d) : Steps m 1 c d := h

theorem trans (hc : Steps m i c d) (hd : Steps m j d e) : Steps m (i+j) c e := by
  unfold Steps at *
  rw [Nat.add_comm, Function.iterate_add_apply, hc, hd]

theorem reaches (h : Steps m i c d) : TM0.Reaches (machine m) c d := by
  induction i generalizing c with
  | zero =>
    have e : c = d := Option.some.inj h
    subst d
    exact .refl
  | succ i ih =>
    unfold Steps at h
    rw [Function.iterate_succ_apply, Option.bind_some] at h
    cases he : TM0.step (machine m) c with
    | none =>
      rw [he, Function.iterate_fixed (by rfl) i] at h
      contradiction
    | some s =>
      rw [he] at h
      exact .head he (ih h)

end Steps

theorem halt_step (m : Machine) (T : Tape Column) :
    TM0.step (machine m) ⟨.ready none, T⟩ = none := rfl

private theorem write_right (m : Machine) (p q r : Control m) (x : Column)
    (L R : ListBlank Column) (hw : machine m p R.head = some (q, .write x))
    (hr : machine m q x = some (r, .move .right)) :
    Steps m 2 ⟨p, Tape.mk' L R⟩ ⟨r, Tape.mk' (L.cons x) R.tail⟩ := by
  have h₁ : Steps m 1 ⟨p, Tape.mk' L R⟩ ⟨q, (Tape.mk' L R).write x⟩ := by
    apply Steps.single
    rw [TM0.step, Tape.mk'_head, hw]
    rfl
  refine h₁.trans (Steps.single ?_)
  rw [TM0.step]
  change (machine m q x).map _ = _
  rw [hr]
  rfl

private theorem clear_right (m : Machine) (p q r : Control m) (R : ListBlank Column)
    (hw : machine m p R.head = some (q, .write default))
    (hr : machine m q default = some (r, .move .right)) :
    Steps m 2 ⟨p, Tape.mk' default R⟩ ⟨r, Tape.mk' default R.tail⟩ := by
  have h := write_right m p q r default default R hw hr
  have he : (default : ListBlank Column).cons default = default :=
    ListBlank.cons_head_tail default
  rwa [he] at h

/-- Read and clear the two leading columns, even for an empty input. -/
theorem start_steps (m : Machine) (q : m.Q) (R : ListBlank Column) :
    Steps m 4 ⟨.ready (some q), Tape.mk' default R⟩
      ⟨.sweep (m.trans q (view R.head R.tail.head)).1 (m.trans q (view R.head R.tail.head)).2
        (initial R.head R.tail.head), Tape.mk' default R.tail.tail⟩ := by
  let v := m.trans q (view R.head R.tail.head)
  let w := initial R.head R.tail.head
  exact (clear_right m (.ready (some q)) (.toSecond q R.head) (.second q R.head) R rfl rfl).trans
    (clear_right m (.second q R.head) (.forward v.1 v.2 w) (.sweep v.1 v.2 w) R.tail rfl rfl)

/-- A nonblank output column costs one write and one move. -/
theorem sweep_steps (m : Machine) (q : Option m.Q) (a : Action) (w : Window)
    (L R : ListBlank Column) (h : emit a w R.head ≠ default) :
    Steps m 2 ⟨.sweep q a w, Tape.mk' L R⟩
      ⟨.sweep q a (advance w R.head), Tape.mk' (L.cons (emit a w R.head)) R.tail⟩ := by
  refine write_right m _ (.forward q a (advance w R.head)) _ _ L R ?_ rfl
  rw [machine, if_neg h]

/-- The part already crossed is kept in `ys`. Each remaining nonblank
cell costs one left move, and the first blank costs one right move. -/
private theorem rewind_steps (m : Machine) (q : Option m.Q) (xs ys : List Column)
    (hne : ∀ c ∈ xs, c ≠ default) :
    Steps m (xs.length + 1) ⟨.rewind q, (Tape.mk₂ xs ys).move .left⟩
      ⟨.ready q, Tape.mk₁ (xs.reverse ++ ys)⟩ := by
  induction xs generalizing ys with
  | nil =>
    apply Steps.single
    rw [TM0.step]
    change (machine m (.rewind q) default).map _ = _
    rw [machine, if_pos rfl, Option.map_some]
    simp only [Tape.move_left_right, List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have hx := hne x List.mem_cons_self
    have step : Steps m 1 ⟨.rewind q, (Tape.mk₂ (x :: xs) ys).move .left⟩
        ⟨.rewind q, (Tape.mk₂ xs (x :: ys)).move .left⟩ := by
      apply Steps.single
      rw [TM0.step]
      change (machine m (.rewind q) x).map _ = _
      have hm : (Tape.mk₂ (x :: xs) ys).move .left = Tape.mk₂ xs (x :: ys) :=
        Tape.move_left_mk' _ _
      rw [machine, if_neg hx, hm]
      rfl
    have rest := ih (x :: ys) (fun c hc => hne c (List.mem_cons_of_mem _ hc))
    simpa only [List.length_cons, Nat.one_add, List.reverse_cons, List.append_assoc,
      List.singleton_append] using step.trans rest

/-- The first blank result initiates the rewind. If the output is empty
the machine moves left once and immediately returns to its starting cell. -/
theorem finish_steps (m : Machine) (q : Option m.Q) (a : Action) (w : Window)
    (xs : List Column) (h : emit a w default = default) (hne : ∀ c ∈ xs, c ≠ default) :
    Steps m (xs.length + 2) ⟨.sweep q a w, Tape.mk' (ListBlank.mk xs.reverse) default⟩
      ⟨.ready q, Tape.mk₁ xs⟩ := by
  have step : Steps m 1 ⟨.sweep q a w, Tape.mk₂ xs.reverse []⟩
      ⟨.rewind q, (Tape.mk₂ xs.reverse []).move .left⟩ := by
    apply Steps.single
    rw [TM0.step]
    change (machine m (.sweep q a w) default).map _ = _
    rw [machine, if_pos h]
    rfl
  have rest := rewind_steps m q xs.reverse [] (fun c hc => hne c (List.mem_reverse.mp hc))
  change Steps m (xs.length + 1).succ ⟨.sweep q a w, Tape.mk₂ xs.reverse []⟩ _
  simpa only [List.length_reverse, Nat.one_add, List.reverse_reverse, List.append_nil] using
    step.trans rest

end BinaryPT.SingleTape
