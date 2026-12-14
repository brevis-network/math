import BinaryPT.TapeStatement

/-!
# Header-free binary words

Each test runs the public function on the concatenated coefficient bits.
Separate tests execute the input-packing subroutine on the stack machine
and its single-tape translation.
The correctness theorem for the whole machine is existential.
-/

namespace ExamplesPT

open BinaryPT BinaryPT.StackVM BinaryHermite

def bits (s : String) : Word := s.toList.map (· == '1')

def showBits (w : Word) := String.ofList (w.map fun b => if b then '1' else '0')

open Turing BinaryPT.SingleTape

def tapeTrial (w : Word) : Option ℕ := Id.run do
  let m := PackWord.machine
  let t := 6*w.length + 3
  let mut cfg : Cfg m := TM0.init (w.map SingleTape.embed)
  for j in [0 : 3*t*(w.length+t+3)+1] do
    match TM0.step (machine m) cfg with
    | some next => cfg := next
    | none =>
      let target := (encode w).bits.map SingleTape.embed
      if cfg.Tape.left.head ≠ default then return none
      for i in [0 : target.length + 1] do
        if cfg.Tape.right₀.nth i ≠ target[i]?.getD default then return none
      return some j
  return none

def confirm (s : String) (expected : Option Report) : IO Unit := do
  let w := bits s
  let y := Raw.result w
  unless y == (output expected).bits && BinaryPT.Tree.readBits y == [output expected] do
    throw (IO.userError s!"wrong result for {s}")
  let run := PackWord.machine
  let finalState := run.step^[6*w.length + 3] (some run.start, io w [])
  unless finalState.1.isNone && finalState.2.main == (encode w).bits &&
      finalState.2.aux.isEmpty && finalState.2.buffer.isEmpty && finalState.2.marks.isEmpty &&
      (List.finRange 64).all (fun j => (finalState.2.work j).isEmpty) do
    throw (IO.userError s!"invalid packing run for {s}")
  let some steps := tapeTrial w | throw (IO.userError s!"invalid tape run for {s}")
  IO.println (repr (s,showBits y,expected.map (fun r => (r.period,r.answer)),steps))

#eval confirm "1111" (some ⟨1,some 0⟩)
#eval confirm "1100101001101" (some ⟨15,some 7⟩)
#eval confirm "1100100010100" (some ⟨5,none⟩)
#eval confirm "110010100110" none
#eval confirm "1000101001101" none
#eval confirm "1100100001101" none
#eval confirm "" none

end ExamplesPT
