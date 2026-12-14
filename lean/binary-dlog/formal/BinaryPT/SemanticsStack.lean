import BinaryPT.SemanticsBits

/-!
# Copying and discarding self-delimiting binary words

The machine uses five binary stacks. Input and two destinations may
already have arbitrary contents. Scratch space consists of the remaining
subtree markers and a reversed buffer. A control state distinguishes
scanning from emitting. Neither transition uses a length or a tree oracle.
-/

namespace BinaryPT

namespace Scan

private theorem input_step (q : Scan) : q.input.length ≤ (step q).input.length + 2 := by
  rcases q with ⟨s, a, d⟩
  cases d with
  | nil => simp [step]
  | cons c d =>
    cases s with
    | nil => simp [step]
    | cons b s =>
      cases s with
      | nil => cases b <;> simp [step]
      | cons e s => cases b <;> cases e <;> simp [step]

private theorem input_bound (q : Scan) (j : ℕ) :
    q.input.length ≤ (step^[j] q).input.length + 2 * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := input_step (step^[j] q)
    omega

private theorem stopped {q : Scan} (h : q.pending = []) : step q = q := by
  rcases q with ⟨s, a, d⟩
  change d = [] at h
  subst d
  simp [step]

/-- Testing the marker stack suffices for termination. It first empties
at exactly the width of the tree, independently of the unconsumed bits. -/
theorem pending_before (x : Tree) (s a : List Bool) {j : ℕ} (hj : j < x.width) :
    (step^[j] ⟨x.bits ++ s, a, [true]⟩).pending ≠ [] := by
  intro h
  let q : Scan := ⟨x.bits ++ s, a, [true]⟩
  have hs : step^[x.width] q = step^[j] q := by
    rw [← Nat.sub_add_cancel hj.le, Function.iterate_add_apply]
    exact Function.iterate_fixed (stopped h) _
  have hi := input_bound q j
  rw [← hs] at hi
  simp only [q, step_bits, Tree.bits_length, List.length_append] at hi
  omega

end Scan

inductive Transfer where
  | scan (q : Scan) (left right : List Bool)
  | emit (s buffer left right : List Bool)
  deriving Repr, DecidableEq

namespace Transfer

/-- The two fixed flags independently select the destination stacks.
Disabling both discards the tree. Empty emission buffers are absorbing. -/
def step (l r : Bool) : Transfer → Transfer
  | .scan q a b =>
    match q.pending with
    | [] => .emit q.input q.output a b
    | _ :: _ => .scan q.step a b
  | .emit s (x :: xs) a b =>
    .emit s xs (if l then x :: a else a) (if r then x :: b else b)
  | .emit s [] a b => .emit s [] a b

def start (s a b : List Bool) : Transfer := .scan ⟨s, [], [true]⟩ a b

private theorem scan_sim (l r : Bool) (x : Tree) (s a b : List Bool)
    {j : ℕ} (hj : j ≤ x.width) :
    (step l r)^[j] (start (x.bits ++ s) a b) =
      .scan (Scan.step^[j] ⟨x.bits ++ s, [], [true]⟩) a b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj), Function.iterate_succ_apply']
    have h := Scan.pending_before x s [] hj
    rw [step]
    split
    · contradiction
    · rfl

private theorem emit_sim (l r : Bool) (s buffer a b : List Bool) :
    (step l r)^[buffer.length] (.emit s buffer a b) =
      .emit s [] (if l then buffer.reverse ++ a else a)
        (if r then buffer.reverse ++ b else b) := by
  induction buffer generalizing a b with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, step, ih]
    cases l <;> cases r <;> simp

/-- After a scan, a single change of state and a reverse copy, the two
auxiliary stacks are empty. This estimate counts elementary transitions. -/
theorem run (l r : Bool) (x : Tree) (s a b : List Bool) :
    (step l r)^[3 * x.width + 1] (start (x.bits ++ s) a b) =
      .emit s [] (if l then x.bits ++ a else a) (if r then x.bits ++ b else b) := by
  have hn : 3 * x.width + 1 = (x.bits.reverse.length + 1) + x.width := by
    rw [List.length_reverse, Tree.bits_length]
    omega
  rw [hn, Function.iterate_add_apply, scan_sim l r x s a b (Nat.le_refl _),
    Scan.complete, Function.iterate_succ_apply, step, emit_sim, List.reverse_reverse]

theorem copy (x : Tree) (s a b : List Bool) :
    (step true true)^[3 * x.width + 1] (start (x.bits ++ s) a b) =
      .emit s [] (x.bits ++ a) (x.bits ++ b) :=
  run true true x s a b

theorem drop (x : Tree) (s a b : List Bool) :
    (step false false)^[3 * x.width + 1] (start (x.bits ++ s) a b) =
      .emit s [] a b :=
  run false false x s a b

/-- Pushing a fixed pair tag after a single transfer builds a new pair. -/
def joinStep : Transfer → Transfer
  | .emit s [] a b => .emit s [] (false :: true :: a) b
  | cfg => cfg

theorem join (x y : Tree) (s a b : List Bool) :
    joinStep ((step true false)^[3 * x.width + 1] (start (x.bits ++ s) (y.bits ++ a) b)) =
      .emit s [] ((Tree.pair x y).bits ++ a) b := by
  rw [run]
  simp only [joinStep, Tree.bits, if_true, Bool.false_eq_true, if_false, List.cons_append,
    List.append_assoc]

theorem control_budget (x y z : Tree) :
    (3 * x.width + 1) + (3 * y.width + 1) + (3 * z.width + 1) + 1 ≤
      Prog.controlCost x y z := by
  unfold Prog.controlCost
  omega

end Transfer
end BinaryPT
