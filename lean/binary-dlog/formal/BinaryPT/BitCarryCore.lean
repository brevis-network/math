import BinaryPT.SemanticsVM

/-!
# Ripple-carry arithmetic on binary stacks

The first bit of a word is the least significant. A missing input bit
is zero. The same parity bit works for addition and subtraction, with
the carry wire interpreted as a borrow for subtraction.
-/

namespace BinaryPT.StackVM.BitCarry

def digit (_sub x y c : Bool) : Bool := x ^^ y ^^ c

def carry (sub x y c : Bool) : Bool :=
  let a := if sub then !x else x
  (a && y) || (a && c) || (y && c)

/-- Compute all columns up to the end of the longer input word. -/
def raw (sub : Bool) : Word → Word → Bool → Word × Bool
  | [], [], c => ([], c)
  | x :: xs, [], c =>
    let r := raw sub xs [] (carry sub x false c)
    (digit sub x false c :: r.1, r.2)
  | [], y :: ys, c =>
    let r := raw sub [] ys (carry sub false y c)
    (digit sub false y c :: r.1, r.2)
  | x :: xs, y :: ys, c =>
    let r := raw sub xs ys (carry sub x y c)
    (digit sub x y c :: r.1, r.2)

/-- The result stack is now most significant bit first. A final borrow
truncates the difference to zero. A final carry adds a new high bit. -/
def finish (sub c : Bool) (rev : Word) : Word :=
  if c then (if sub then [] else true :: rev) else rev.dropWhile (!·)

theorem raw_length (sub : Bool) (xs ys : Word) (c : Bool) :
    (raw sub xs ys c).1.length ≤ xs.length + ys.length := by
  induction xs, ys, c using raw.induct sub <;>
    simp only [raw, List.length_cons, List.length_nil] at * <;> omega

end BinaryPT.StackVM.BitCarry
