import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic

/-!
# A finite program syntax for polynomial computation

Trees have natural-number leaves in binary. A pair is an ordered node.
The bound of a run limits every intermediate tree and every iteration
count, including those of nested runs. There is no instruction for
evaluating an arbitrary function. A program is fixed before its input.
-/

namespace BinaryPT

inductive Tree where
  | num : ℕ → Tree
  | pair : Tree → Tree → Tree
  deriving DecidableEq, Repr

namespace Tree

def width : Tree → ℕ
  | num a => a.size + 1
  | pair a b => a.width + b.width + 1

def left : Tree → Tree
  | pair a _ => a
  | _ => num 0

def right : Tree → Tree
  | pair _ b => b
  | _ => num 0

def val : Tree → ℕ
  | num n => n
  | _ => 0

def isPair : Tree → Bool
  | pair .. => true
  | _ => false

end Tree

/-- Operations on binary integers. The magnitudes and signs of the two
extended gcd coefficients are requested separately. -/
inductive Op where
  | add | sub | mul | div | mod | pow | lt | le | size | log2 | bit
  | gcd | magA | magB | negA | negB

def Op.act : Op → ℕ → ℕ → ℕ
  | .add, a,b => a+b
  | .sub, a,b => a-b
  | .mul, a,b => a*b
  | .div, a,b => a/b
  | .mod, a,b => a%b
  | .pow, a,b => a^b
  | .lt, a,b => (decide (a < b)).toNat
  | .le, a,b => (decide (a ≤ b)).toNat
  | .size, a,_ => a.size
  | .log2, a,_ => a.log2
  | .bit, a,b => (a.testBit b).toNat
  | .gcd, a,b => a.gcd b
  | .magA, a,b => (a.gcdA b).natAbs
  | .magB, a,b => (a.gcdB b).natAbs
  | .negA, a,b => (decide (a.gcdA b < 0)).toNat
  | .negB, a,b => (decide (a.gcdB b < 0)).toNat

inductive Prim where
  | copy
  | lit : Tree → Prim
  | left
  | right
  | isPair
  | width
  | eq
  | op : Op → Prim

def Prim.act : Prim → Tree → Tree
  | .copy, x => x
  | .lit y, _ => y
  | .left, x => x.left
  | .right, x => x.right
  | .isPair, x => .num x.isPair.toNat
  | .width, x => .num x.width
  | .eq, x => .num (decide (x.left = x.right)).toNat
  | .op instr, x => .num (instr.act x.left.val x.right.val)

inductive Prog where
  | prim : Prim → Prog
  | pair : Prog → Prog → Prog
  | seq : Prog → Prog → Prog
  | branch : Prog → Prog → Prog → Prog
  | loop : Prog → Prog → Prog → Prog

/-- A trace with a common resource cap. In a loop, the body sees the
original input paired with the counter and the current state. -/
inductive Run (B : ℕ) : Prog → Tree → Tree → Prop where
  | prim {x : Tree} (p : Prim) (hx : x.width ≤ B) (hy : (p.act x).width ≤ B) :
      Run B (.prim p) x (p.act x)
  | pair {x y z : Tree} {a b : Prog} (ha : Run B a x y) (hb : Run B b x z)
      (hy : (Tree.pair y z).width ≤ B) : Run B (.pair a b) x (.pair y z)
  | seq {x y z : Tree} {a b : Prog} (ha : Run B a x y) (hb : Run B b y z) :
      Run B (.seq a b) x z
  | yes {x y : Tree} {c a b : Prog} (hc : Run B c x (.num 1)) (ha : Run B a x y) :
      Run B (.branch c a b) x y
  | no {x y : Tree} {c a b : Prog} (hc : Run B c x (.num 0)) (hb : Run B b x y) :
      Run B (.branch c a b) x y
  | loop {x : Tree} {c a b : Prog} {n : ℕ} (st : ℕ → Tree)
      (hc : Run B c x (.num n)) (hn : n ≤ B) (ha : Run B a x (st 0))
      (hb : ∀ j < n, Run B b (.pair x (.pair (.num j) (st j))) (st (j+1))) :
      Run B (.loop c a b) x (st n)

namespace Run

variable {B B' : ℕ} {p : Prog} {x y : Tree}

theorem out (h : Run B p x y) : y.width ≤ B := by
  induction h with
  | prim _ _ hy => exact hy
  | pair _ _ hy => exact hy
  | seq _ _ _ ih => exact ih
  | yes _ _ _ ih => exact ih
  | no _ _ _ ih => exact ih
  | @loop _ _ _ _ n st _ _ _ _ _ ha hb =>
    cases n with
    | zero => exact ha
    | succ j => exact hb j (Nat.lt_succ_self j)

theorem mono (h : Run B p x y) (hB : B ≤ B') : Run B' p x y := by
  induction h with
  | prim p hx hy => exact .prim p (hx.trans hB) (hy.trans hB)
  | pair _ _ hy h₁ h₂ => exact .pair h₁ h₂ (hy.trans hB)
  | seq _ _ h₁ h₂ => exact .seq h₁ h₂
  | yes _ _ h₁ h₂ => exact .yes h₁ h₂
  | no _ _ h₁ h₂ => exact .no h₁ h₂
  | loop st _ hn _ _ hc ha hb => exact .loop st hc (hn.trans hB) ha hb

end Run
end BinaryPT

