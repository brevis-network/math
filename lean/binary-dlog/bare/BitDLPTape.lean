import BitDLPStatement
import BinaryPT.PublicStatement

/-!
# The same transition table on an integer-indexed tape

Mathlib's TM0 stores each cell relative to the read head. Placing that
head at an absolute position `i` makes cell `j` the entry at offset
`j - i`. The conversion preserves the alphabet, control and step count.
-/

namespace BitDLP

open Turing

variable {a s : ℕ}

/-- Translate each individual instruction, preserving the halt entry. -/
def table (M : TM0.Machine (Fin (a+3)) (Fin (s+1))) : Table a s :=
  fun q c => (M q c).map fun (r, op) => (r, match op with
    | .move .left => .left
    | .move .right => .right
    | .write b => .write b)

/-- Realize a relative configuration with its head at position `i`. -/
def atHead (i : ℤ) (c : TM0.Cfg (Fin (a+3)) (Fin (s+1))) : State a s :=
  (c.q, i, fun j => c.Tape.nth (j - i))

/-- The word occupies exactly the consecutive cells beginning at the head. -/
theorem atHead_tape (i : ℤ) (q : Fin (s+1)) (w : Word) :
    atHead (a := a) i ⟨q, BinaryDLP.tape w⟩ = (q, i, cells w i) := by
  unfold atHead
  refine congrArg (fun t => (q, i, t)) ?_
  funext j
  unfold cells
  cases j - i with
  | negSucc n =>
    change (ListBlank.mk ([] : List (Fin (a+3)))).nth n = 0
    rw [ListBlank.nth_mk, List.getI_eq_default _ (by simp)]
    rfl
  | ofNat n =>
    change (BinaryDLP.tape (a := a) w).nth (n : ℤ) =
      match w[n]? with
      | none => 0
      | some false => 1
      | some true => 2
    rw [BinaryDLP.tape, Tape.mk₁, Tape.mk₂, Tape.mk'_nth_nat, ListBlank.nth_mk,
      ← List.getD_default_eq_getI, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[n]? with
    | none => rfl
    | some b => cases b <;> rfl

/-- One TM0 transition corresponds to one absolute transition. A move
changes only the position, and a write changes only the addressed cell. -/
theorem step_transport (M : TM0.Machine (Fin (a+3)) (Fin (s+1)))
    (c : TM0.Cfg (Fin (a+3)) (Fin (s+1))) (i : ℤ) :
    ∃ i', step (table M) (atHead i c) = (TM0.step M c).map (atHead i') := by
  obtain ⟨q, T⟩ := c
  simp only [atHead, step, table, sub_self, Tape.nth_zero, TM0.step]
  rcases M q T.head with _ | ⟨r, (d | b)⟩
  · exact ⟨i, rfl⟩
  · cases d with
    | left =>
      refine ⟨i - 1, congrArg (fun t => some (r, i - 1, t)) ?_⟩
      funext j
      rw [Tape.move_left_nth, show j - (i - 1) - 1 = j - i by omega]
    | right =>
      refine ⟨i + 1, congrArg (fun t => some (r, i + 1, t)) ?_⟩
      funext j
      rw [Tape.move_right_nth, show j - (i + 1) + 1 = j - i by omega]
  · refine ⟨i, congrArg (fun t => some (r, i, t)) ?_⟩
    funext j
    simp only [Tape.write_nth, sub_eq_zero]
    rfl

/-- The two runs agree after every number of steps, including numbers
that exceed the first halt time. -/
theorem run_transport (M : TM0.Machine (Fin (a+3)) (Fin (s+1))) (w : Word) (n : ℕ) :
    ∃ i, run (table M) w n =
      ((fun z : Option (TM0.Cfg (Fin (a+3)) (Fin (s+1))) =>
        z.bind (TM0.step M))^[n] (some ⟨0, BinaryDLP.tape w⟩)).map (atHead i) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [run, Function.iterate_zero_apply, Option.map_some, atHead_tape]
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih
    rw [run, hi, Function.iterate_succ_apply']
    cases (fun z : Option (TM0.Cfg (Fin (a+3)) (Fin (s+1))) =>
        z.bind (TM0.step M))^[n] (some ⟨0, BinaryDLP.tape w⟩) with
    | none => exact ⟨i, rfl⟩
    | some c => exact step_transport M c i

/-- Transfer the polynomial-time result with the original time exponent. -/
theorem machine (pt : BinaryDLP.PolynomialTime)
    (correct : ∀ w out, BinaryDLP.Correct w out → BitDLP.Correct w out) :
    BitDLP.PolynomialTime := by
  obtain ⟨a, s, k, M, hM⟩ := pt
  refine ⟨a, s, k, table M, fun w => ?_⟩
  obtain ⟨j, hj, q, out, hr, hh, hc⟩ := hM w
  obtain ⟨i, hi⟩ := run_transport M w j
  rw [hr, Option.map_some, atHead_tape] at hi
  obtain ⟨_, hs⟩ := step_transport M ⟨q, BinaryDLP.tape out⟩ i
  rw [hh, Option.map_none, atHead_tape] at hs
  exact ⟨j, hj, q, i, out, hi, hs, correct w out hc⟩

end BitDLP
