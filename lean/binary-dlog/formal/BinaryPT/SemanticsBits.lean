import BinaryPT.SemanticsP

/-!
# Self-delimiting tree code

Each width unit is represented by two bits. A pair begins with 01.
Each digit of a number, least significant first, is encoded by 10 or 11.
The token 00 ends the number, including the empty digit string for zero.
The code of a tree can be removed from a binary stack without being given
its length. A third binary stack tracks unfinished subtrees.
-/

namespace BinaryPT

namespace Tree

def digits : List Bool → List Bool
  | [] => [false, false]
  | b :: bs => true :: b :: digits bs

def bits : Tree → List Bool
  | .num n => digits n.bits
  | .pair a b => false :: true :: (a.bits ++ b.bits)

private theorem digits_length (xs : List Bool) : (digits xs).length = 2 * (xs.length + 1) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [digits, List.length_cons, ih]; omega

theorem bits_length (x : Tree) : x.bits.length = 2 * x.width := by
  induction x with
  | num n => simp only [bits, digits_length, Nat.size_eq_bits_len, width]
  | pair a b ha hb =>
    simp only [bits, List.length_cons, List.length_append, ha, hb, width]
    omega

/-- Read two-bit tokens from right to left, using a stack of decoded trees. -/
def readBits : List Bool → List Tree
  | false :: false :: bs => .num 0 :: readBits bs
  | false :: true :: bs =>
    match readBits bs with
    | a :: b :: tail => .pair a b :: tail
    | _ => []
  | true :: bit :: bs =>
    match readBits bs with
    | .num n :: tail => .num (Nat.bit bit n) :: tail
    | _ => []
  | _ => []

private theorem readBits_digits (n : ℕ) (s : List Bool) :
    readBits (digits n.bits ++ s) = .num n :: readBits s := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    simp only [Nat.bits_append_bit n b h, digits, List.cons_append, readBits, ih]

theorem readBits_append (x : Tree) (s : List Bool) :
    readBits (x.bits ++ s) = x :: readBits s := by
  induction x generalizing s with
  | num n => exact readBits_digits n s
  | pair a b ha hb =>
    simp only [bits, List.cons_append, List.append_assoc, readBits, ha, hb]

theorem readBits_single (x : Tree) : readBits x.bits = [x] := by
  simpa only [List.append_nil, readBits] using readBits_append x []

/-- The first tree and the residual bits are both determined uniquely.
No validity requirement is imposed on the suffix. -/
theorem bits_unique {x y : Tree} {s t : List Bool} (h : x.bits ++ s = y.bits ++ t) :
    x = y ∧ s = t := by
  have he := congrArg readBits h
  rw [readBits_append, readBits_append] at he
  obtain rfl := (List.cons.inj he).1
  exact ⟨rfl, List.append_cancel_left h⟩

theorem bits_injective : Function.Injective bits := by
  intro x y h
  exact (bits_unique (congrArg (· ++ []) h)).1

end Tree

/-- Three stacks of bits. The head of a list is the top of a stack.
Each outstanding subtree is represented on the third stack by one bit. -/
structure Scan where
  input : List Bool
  output : List Bool
  pending : List Bool
  deriving Repr, DecidableEq

namespace Scan

/-- One local transition examines at most two input symbols and the
presence of a pending symbol. It sends the token to the output stack.
A pair splits one obligation into two, a digit keeps one outstanding,
and a terminator discharges one. -/
def step : Scan → Scan
  | ⟨false :: false :: bs, acc, _ :: d⟩ => ⟨bs, false :: false :: acc, d⟩
  | ⟨false :: true :: bs, acc, c :: d⟩ => ⟨bs, true :: false :: acc, true :: c :: d⟩
  | ⟨true :: b :: bs, acc, c :: d⟩ => ⟨bs, b :: true :: acc, c :: d⟩
  | cfg => cfg

private theorem step_digits (bs s acc d : List Bool) :
    step^[bs.length + 1] ⟨Tree.digits bs ++ s, acc, true :: d⟩ =
      ⟨s, (Tree.digits bs).reverse ++ acc, d⟩ := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [Tree.digits, List.cons_append, step, ih, List.reverse_cons, List.append_assoc,
      List.nil_append]

/-- Exact number of local transitions needed to pop the first complete
tree, even in the presence of arbitrary data below it and on the two
other stacks. -/
theorem step_bits (x : Tree) (s acc d : List Bool) :
    step^[x.width] ⟨x.bits ++ s, acc, true :: d⟩ = ⟨s, x.bits.reverse ++ acc, d⟩ := by
  induction x generalizing s acc d with
  | num n =>
    simpa only [Nat.size_eq_bits_len, Tree.bits, Tree.width] using step_digits n.bits s acc d
  | pair a b ha hb =>
    rw [Tree.width, Function.iterate_succ_apply, Nat.add_comm a.width b.width,
      Function.iterate_add_apply]
    simp only [Tree.bits, List.cons_append, step, List.append_assoc, ha, hb, List.reverse_cons,
      List.reverse_append, List.nil_append]

theorem complete (x : Tree) (s : List Bool) :
    step^[x.width] ⟨x.bits ++ s, [], [true]⟩ = ⟨s, x.bits.reverse, []⟩ := by
  simpa only [List.append_nil] using step_bits x s [] []

end Scan

/-- The input to the interpreter can be supplied as a self-delimiting
binary word, with no family-specific decoder. -/
def Prog.onBits (p : Prog) (bs : List Bool) : List Bool :=
  match Tree.readBits bs with
  | [x] => (p.eval x).out.bits
  | _ => []

theorem P.binary {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
    {v : ∀ i, A i} (h : P X v) :
    ∃ p : Prog, ∃ k : ℕ, ∀ i, p.onBits (X i).bits = (encode (v i)).bits ∧
      (p.eval (X i)).cost ≤ ((X i).bits.length + 2)^k := by
  obtain ⟨p, k, hp⟩ := h.machine
  refine ⟨p, k, fun i => ⟨?_, ?_⟩⟩
  · simp only [Prog.onBits, Tree.readBits_single, (hp i).1]
  · rw [Tree.bits_length]
    exact (hp i).2.trans (Nat.pow_le_pow_left (by omega) k)

end BinaryPT
