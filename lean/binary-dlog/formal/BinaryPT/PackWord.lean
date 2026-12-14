import BinaryPT.SemanticsVM

/-!
# Packing a raw binary input into the list tree code

No delimiter or length is supplied by the caller. Reverse the input onto
the auxiliary stack, put the empty-list code on the main stack, then prepend
one list cell per bit. A zero cell contributes 0100 and a one cell 011100.
-/

namespace BinaryPT.StackVM

namespace PackWord

open Machine

private def hasInput (v : View) : Bool := v.main.1.isSome

private def transferBit (v : View) : Action :=
  { idle with main := .pop, aux := .push (v.main.1.getD false) }

private def reverseInput : Machine := loop hasInput (atom transferBit)

private theorem reverse_runs (bs a : Word) :
    reverseInput.Runs (io bs a) (io [] (bs.reverse ++ a)) (2 * bs.length + 1) := by
  induction bs generalizing a with
  | nil => exact loop_stop (g := hasInput) rfl _
  | cons b bs ih =>
    have step : (atom transferBit).Runs (io (b :: bs) a) (io bs (b :: a)) 1 :=
      atom_runs _ _
    have run := Runs.loop_go (g := hasInput) rfl step (ih (b :: a))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact run.mono (by omega)

/-- The same 00 token denotes the empty list and ends each numeral. -/
private def terminator : Machine := atom (fun _ => { idle with main := .push₂ false false })

private theorem terminator_runs (s a : Word) :
    terminator.Runs (io s a) (io (false :: false :: s) a) 1 :=
  atom_runs (fun _ => { idle with main := .push₂ false false }) _

private def numeral (v : View) : Action :=
  { idle with main := if v.aux.1.getD false then .push₂ true true else .keep,
              aux := .pop }

private def tag : Machine := atom (fun _ => { idle with main := .push₂ false true })

private def cell : Machine := terminator.seq ((atom numeral).seq tag)

private theorem cell_runs (b : Bool) (xs a : Word) :
    cell.Runs (io (encode xs).bits (b :: a)) (io (encode (b :: xs)).bits a) 3 := by
  let s := (encode xs).bits
  have digit : (atom numeral).Runs (io (false :: false :: s) (b :: a))
      (io ((encode b).bits ++ s) a) 1 := by
    cases b <;> exact atom_runs _ _
  have pair : tag.Runs (io ((encode b).bits ++ s) a) (io (encode (b :: xs)).bits a) 1 :=
    atom_runs (fun _ => { idle with main := .push₂ false true }) _
  exact (terminator_runs s (b :: a)).seq (digit.seq pair)

private def hasBit (v : View) : Bool := v.aux.1.isSome

private def rebuild : Machine := loop hasBit cell

private theorem rebuild_runs (a xs : Word) :
    rebuild.Runs (io (encode xs).bits a) (io (encode (a.reverse ++ xs)).bits [])
      (4 * a.length + 1) := by
  induction a generalizing xs with
  | nil => exact loop_stop (g := hasBit) rfl _
  | cons b a ih =>
    have run := Runs.loop_go (g := hasBit) rfl (cell_runs b xs a) (ih (b :: xs))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact run.mono (by omega)

def machine : Machine := reverseInput.seq (terminator.seq rebuild)

theorem runs (bs : Word) :
    machine.Runs (io bs []) (io (encode bs).bits []) (6 * bs.length + 3) := by
  have rev := reverse_runs bs []
  rw [List.append_nil] at rev
  have out := rebuild_runs bs.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at out
  exact (rev.seq ((terminator_runs [] bs.reverse).seq out)).mono (by omega)

end PackWord

theorem pack_word :
    ∃ m : Machine, ∀ bs : Word, m.Runs (io bs []) (io (encode bs).bits []) (10 * bs.length + 10) :=
  ⟨PackWord.machine, fun bs => (PackWord.runs bs).mono (by omega)⟩

end BinaryPT.StackVM
