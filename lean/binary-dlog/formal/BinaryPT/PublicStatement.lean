import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Bits

/-!
# A standalone specification for binary discrete logarithms

This file imports only Mathlib. It contains no part of the algorithm.
Input words concatenate the coefficients of f, g and h, low coefficients
first within each string. The machine infers the three lengths from the
word length. Invalid input is rejected. Natural numbers in an answer
are little-endian, with a true bit before each digit and a 00 terminator.
-/
namespace BinaryDLP

open Polynomial Turing

noncomputable def poly : List Bool → Polynomial (ZMod 2)
  | [] => 0
  | b :: bs => C (if b then 1 else 0) + X * poly bs

def Valid (n : ℕ) (cs xs ys : List Bool) : Prop :=
  0 < n ∧ cs.length = n + 1 ∧ (poly cs).Monic ∧
    (poly cs).natDegree = n ∧ Irreducible (poly cs) ∧
    xs.length = n ∧ true ∈ xs ∧ ys.length = n ∧ true ∈ ys

def number (e : ℕ) : List Bool :=
  (e.bits.flatMap fun b => [true, b]) ++ [false, false]

/-- A correct period is the least strictly positive exponent giving 1.
On success the answer includes the least nonnegative exponent. On failure
the target raised to the reported period must differ from 1. -/
def Answer (f g h : Polynomial (ZMod 2)) (out : List Bool) : Prop :=
  ∃ e : ℕ, 0 < e ∧ f ∣ g^e - 1 ∧
    (∀ a : ℕ, 0 < a → f ∣ g^a - 1 → e ≤ a) ∧
    ((∃ j : ℕ, j < e ∧ f ∣ g^j - h ∧
       (∀ a : ℕ, f ∣ g^a - h → j ≤ a) ∧
       out = [false,true,false,true] ++ number e ++ [false,true] ++
             number j ++ [false,false,false,false]) ∨
     ((∀ j : ℕ, ¬f ∣ g^j - h) ∧ ¬f ∣ h^e - 1 ∧
       out = [false,true,false,true] ++ number e ++ [false,false,false,false]))

def Correct (w out : List Bool) : Prop :=
  (out = [false,false] ↔
    ¬∃ n cs xs ys, Valid n cs xs ys ∧ w = cs ++ xs ++ ys) ∧
  ∀ n cs xs ys, Valid n cs xs ys → w = cs ++ xs ++ ys →
    Answer (poly cs) (poly xs) (poly ys) out

/-- Tape symbol 0 is blank. Symbols 1 and 2 are the two bits. -/
def tape {a : ℕ} (w : List Bool) : Tape (Fin (a+3)) :=
  Tape.mk₁ (w.map fun b => if b then (2 : Fin (a+3)) else 1)

/-- A single finite deterministic transition table, starting in state
zero, must halt on every word within the stated number of individual
read-write or head movement instructions. -/
def PolynomialTime : Prop :=
  ∃ (a s k : ℕ) (M : TM0.Machine (Fin (a+3)) (Fin (s+1))),
    ∀ w : List Bool, ∃ j ≤ (w.length+2)^k, ∃ (q : Fin (s+1)) (out : List Bool),
      (fun z : Option (TM0.Cfg (Fin (a+3)) (Fin (s+1))) =>
        z.bind (TM0.step M))^[j] (some ⟨0,tape w⟩) = some ⟨q,tape out⟩ ∧
      TM0.step M ⟨q,tape out⟩ = none ∧ Correct w out

end BinaryDLP

