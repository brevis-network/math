import BinaryPT.BitCarryCore
import BinaryPT.SemanticsTransfer

/-!
# Local stack operations for binary addition and subtraction

The left operand is copied twice to expose the low bits of both inputs.
The second operand keeps its terminator, which will also terminate the
answer. The carry or borrow sits just above the caller's auxiliary word.
-/

namespace BinaryPT.StackVM.RippleVM

open Machine BitCarry

def frame (s a buf marks : Word) : Store := ⟨s, a, buf, marks, fun _ => []⟩

def reading (v : View) : Bool := v.main.1.getD false

def readEdit (v : View) : Action :=
  { idle with main := .pop₂, buffer := .push (v.main.2.getD false) }

def capture : Machine := loop reading (atom readEdit)

theorem capture_runs (xs s a buf : Word) :
    capture.Runs (frame (Tree.digits xs ++ s) a buf [])
      (frame (false :: false :: s) a (xs.reverse ++ buf) []) (xs.length * 2 + 1) := by
  induction xs generalizing buf with
  | nil => exact loop_stop (g := reading) rfl _
  | cons x xs ih =>
    have step : (atom readEdit).Runs (frame (Tree.digits (x :: xs) ++ s) a buf [])
        (frame (Tree.digits xs ++ s) a (x :: buf) []) 1 := atom_runs _ _
    have run := Runs.loop_go (g := reading) rfl step (ih (x :: buf))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact run.mono (by omega)

def setup : Machine :=
  atom (fun _ => { idle with main := .pop₂, aux := .push false })

def rewindEdit (v : View) : Action :=
  { idle with buffer := .pop, marks := .push (v.buffer.1.getD false) }

def rewind : Machine := loop emitting (atom rewindEdit)

theorem rewind_runs (buf s a marks : Word) :
    rewind.Runs (frame s a buf marks)
      (frame s a [] (buf.reverse ++ marks)) (buf.length * 2 + 1) := by
  induction buf generalizing marks with
  | nil => exact loop_stop (g := emitting) rfl _
  | cons x buf ih =>
    have step : (atom rewindEdit).Runs (frame s a (x :: buf) marks)
        (frame s a buf (x :: marks)) 1 := atom_runs _ _
    have run := Runs.loop_go (g := emitting) rfl step (ih (x :: marks))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact run.mono (by omega)

def prepare : Machine := unpairTag.seq (capture.seq (setup.seq rewind))

theorem prepare_runs (x y : ℕ) (s a : Word) :
    prepare.Runs (io ((Tree.pair (.num x) (.num y)).bits ++ s) a)
      (frame (Tree.digits y.bits ++ s) (false :: a) [] x.bits) (x.size * 4 + 4) := by
  let t := Tree.digits y.bits ++ s
  have h₁ := unpairTag_runs (.num x) (.num y) s a
  have h₂ := capture_runs x.bits t a []
  rw [List.append_nil] at h₂
  have h₃ : setup.Runs (frame (false :: false :: t) a x.bits.reverse [])
      (frame t (false :: a) x.bits.reverse []) 1 :=
    atom_runs (fun _ => { idle with main := .pop₂, aux := .push false }) _
  have h₄ := rewind_runs x.bits.reverse t (false :: a) []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₄
  exact (h₁.seq (h₂.seq (h₃.seq h₄))).mono (by rw [Nat.size_eq_bits_len]; omega)

def walking (v : View) : Bool := v.marks.1.isSome || reading v

/-- A missing first operand has an empty marks stack. A missing second
operand exposes the two zero bits of its terminator. -/
def column (sub : Bool) (v : View) : Action :=
  let x := v.marks.1.getD false
  let y := v.main.2.getD false
  let c := v.aux.1.getD false
  { idle with main := if reading v then .pop₂ else .keep,
              aux := .replace (carry sub x y c),
              buffer := .push (digit sub x y c), marks := .pop }

def walk (sub : Bool) : Machine := loop walking (atom (column sub))

def stage (xs ys : Word) (c : Bool) (buf s a : Word) : Store :=
  frame (Tree.digits ys ++ s) (c :: a) buf xs

/-- Move both operands one column to the right and write a low bit.
The buffer holds completed columns in reverse order. -/
theorem walk_runs (sub : Bool) (xs ys : Word) (c : Bool) (buf s a : Word) :
    (walk sub).Runs (stage xs ys c buf s a)
      (stage [] [] (raw sub xs ys c).2 ((raw sub xs ys c).1.reverse ++ buf) s a)
      ((xs.length + ys.length) * 2 + 1) := by
  induction xs, ys, c using raw.induct sub generalizing buf with
  | case1 c =>
    rw [raw]
    exact loop_stop (g := walking) (s := stage [] [] c buf s a) rfl _
  | case2 x xs c ih =>
    have step : (atom (column sub)).Runs (stage (x :: xs) [] c buf s a)
        (stage xs [] (carry sub x false c) (digit sub x false c :: buf) s a) 1 :=
      atom_runs _ _
    have run := Runs.loop_go (g := walking) rfl step (ih _)
    simp only [raw, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons]
    exact run.mono (by omega)
  | case3 y ys c ih =>
    have step : (atom (column sub)).Runs (stage [] (y :: ys) c buf s a)
        (stage [] ys (carry sub false y c) (digit sub false y c :: buf) s a) 1 :=
      atom_runs _ _
    have run := Runs.loop_go (g := walking) rfl step (ih _)
    simp only [raw, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons]
    exact run.mono (by omega)
  | case4 x xs y ys c ih =>
    have step : (atom (column sub)).Runs (stage (x :: xs) (y :: ys) c buf s a)
        (stage xs ys (carry sub x y c) (digit sub x y c :: buf) s a) 1 :=
      atom_runs _ _
    have run := Runs.loop_go (g := walking) rfl step (ih _)
    simp only [raw, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons]
    exact run.mono (by omega)

def dropping (p : Bool → Bool) (v : View) : Bool := v.buffer.1.any p

def popBuffer : Machine := atom (fun _ => { idle with buffer := .pop })

def consume (p : Bool → Bool) : Machine := loop (dropping p) popBuffer

/-- With the constant true predicate this erases an underflowed difference.
With Boolean negation it removes the high zero digits. -/
theorem consume_runs (p : Bool → Bool) (buf s a : Word) :
    (consume p).Runs (frame s a buf []) (frame s a (buf.dropWhile p) [])
      (buf.length * 2 + 1) := by
  induction buf with
  | nil => exact loop_stop (g := dropping p) rfl _
  | cons b buf ih =>
    cases h : p b with
    | false =>
      rw [List.dropWhile_cons_of_neg (by simp [h])]
      have stop : dropping p (observe (frame s a (b :: buf) [])) = false := h
      exact (loop_stop stop popBuffer).mono (by omega)
    | true =>
      rw [List.dropWhile_cons_of_pos h, List.length_cons]
      have go : dropping p (observe (frame s a (b :: buf) [])) = true := h
      have step : popBuffer.Runs (frame s a (b :: buf) []) (frame s a buf []) 1 :=
        atom_runs (fun _ => { idle with buffer := .pop }) _
      exact (Runs.loop_go go step ih).mono (by omega)

def flag (v : View) : Bool := v.aux.1.getD false

def highOne : Machine := atom (fun _ => { idle with buffer := .push true })

def boundary (sub : Bool) : Machine :=
  branch flag (if sub then consume (fun _ => true) else highOne) (consume (!·))

private theorem erase_all (buf : Word) : buf.dropWhile (fun _ => true) = [] := by
  induction buf with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem boundary_runs (sub c : Bool) (buf s a : Word) :
    (boundary sub).Runs (frame s (c :: a) buf [])
      (frame s (c :: a) (finish sub c buf) []) (buf.length * 2 + 2) := by
  cases c with
  | false => exact Runs.no (g := flag) rfl (consume_runs (!·) buf s (false :: a))
  | true =>
    cases sub with
    | false =>
      have step : highOne.Runs (frame s (true :: a) buf [])
          (frame s (true :: a) (true :: buf) []) 1 :=
        atom_runs (fun _ => { idle with buffer := .push true }) _
      exact (Runs.yes (g := flag) (b := consume (!·)) rfl step).mono (by omega)
    | true =>
      have clear := consume_runs (fun _ => true) buf s (true :: a)
      rw [erase_all] at clear
      exact Runs.yes (g := flag) rfl clear

theorem finish_length (sub c : Bool) (buf : Word) :
    (finish sub c buf).length ≤ buf.length + 1 := by
  cases c with
  | false => exact (List.dropWhile_suffix (!·)).length_le.trans (Nat.le_succ _)
  | true => cases sub <;> simp [finish]

def popFlag : Machine := atom (fun _ => { idle with aux := .pop })

def writeEdit (v : View) : Action :=
  { idle with main := .push₂ true (v.buffer.1.getD false), buffer := .pop }

def write : Machine := loop emitting (atom writeEdit)

/-- Reuse the second operand's 00 terminator and prepend one tagged
digit for each bit in the buffer. -/
theorem write_runs (buf ds s a : Word) :
    write.Runs (frame (Tree.digits ds ++ s) a buf [])
      (io (Tree.digits (buf.reverse ++ ds) ++ s) a) (buf.length * 2 + 1) := by
  induction buf generalizing ds with
  | nil => exact loop_stop (g := emitting) (s := frame (Tree.digits ds ++ s) a [] []) rfl _
  | cons b buf ih =>
    have step : (atom writeEdit).Runs (frame (Tree.digits ds ++ s) a (b :: buf) [])
        (frame (Tree.digits (b :: ds) ++ s) a buf []) 1 := atom_runs _ _
    have run := Runs.loop_go (g := emitting) rfl step (ih (b :: ds))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact run.mono (by omega)

def complete (sub : Bool) : Machine := (boundary sub).seq (popFlag.seq write)

theorem complete_runs (sub c : Bool) (buf s a : Word) :
    (complete sub).Runs (stage [] [] c buf s a)
      (io (Tree.digits (finish sub c buf).reverse ++ s) a) (buf.length * 4 + 6) := by
  let t := Tree.digits [] ++ s
  have h₁ := boundary_runs sub c buf t a
  have h₂ : popFlag.Runs (frame t (c :: a) (finish sub c buf) [])
      (frame t a (finish sub c buf) []) 1 :=
    atom_runs (fun _ => { idle with aux := .pop }) _
  have h₃ := write_runs (finish sub c buf) [] s a
  rw [List.append_nil] at h₃
  have := finish_length sub c buf
  exact (h₁.seq (h₂.seq h₃)).mono (by omega)

end BinaryPT.StackVM.RippleVM
