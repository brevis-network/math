/-!
Discrete logarithms of binary polynomials, specified with Lean's Init alone.

The low coefficient is first in every word. A product coefficient is a
finite XOR of pairwise ANDs. Finite words used as polynomials have
implicit zero coefficients past their end. Input lengths are fixed by
the degree. Output numbers pair each binary digit b with a preceding 1
and end with 00. The empty string of digits denotes the number zero.

The tape is indexed by the integers. The head starts at zero. A single
finite control table can move left, move right, write one symbol, or
halt. At termination the output must begin at the head position, with
every other cell blank. The exponent k bounds the number of individual
steps on every input. All machine parameters are fixed before the input.
-/

namespace BitDLP

abbrev Word := List Bool

def bit (f : Word) (i : Nat) : Bool := f[i]?.getD false

def mul (f g : Nat → Bool) (i : Nat) : Bool :=
  (List.range (i+1)).foldl (fun s j => Bool.xor s (f j && g (i-j))) false

def pow (g : Word) : Nat → Nat → Bool
  | 0 => bit [true]
  | j+1 => mul (pow g j) (bit g)

/-- The equation g^j = h in binary polynomials modulo f. -/
def EqMod (f g : Word) (j : Nat) (h : Word) : Prop :=
  ∃ t : Word, ∀ i : Nat, Bool.xor (pow g j i) (bit h i) = mul (bit f) (bit t) i

/-- In any polynomial factorization of f one of the factors equals 1. -/
def NoFactors (f : Word) : Prop :=
  ∀ u v : Word, (∀ i, bit f i = mul (bit u) (bit v) i) →
    (∀ i, bit u i = bit [true] i) ∨ (∀ i, bit v i = bit [true] i)

def Valid (n : Nat) (f g h : Word) : Prop :=
  0 < n ∧ f.length = n+1 ∧ bit f n = true ∧ NoFactors f ∧
    g.length = n ∧ true ∈ g ∧ h.length = n ∧ true ∈ h

def digits : Nat → Nat → Word
  | 0, _ => []
  | fuel+1, v =>
    if v = 0 then [] else (decide (v%2 = 1)) :: digits fuel (v/2)

def number (v : Nat) : Word :=
  ((digits v v).flatMap fun b => [true,b]) ++ [false,false]

def Answer (f g h out : Word) : Prop :=
  ∃ e : Nat, 0 < e ∧ EqMod f g e [true] ∧
    (∀ u : Nat, 0 < u → EqMod f g u [true] → e ≤ u) ∧
    ((∃ j : Nat, j < e ∧ EqMod f g j h ∧
       (∀ u : Nat, EqMod f g u h → j ≤ u) ∧
       out = [false,true,false,true] ++ number e ++ [false,true] ++
             number j ++ [false,false,false,false]) ∨
     ((∀ j : Nat, ¬ EqMod f g j h) ∧ ¬ EqMod f h e [true] ∧
       out = [false,true,false,true] ++ number e ++ [false,false,false,false]))

def Correct (w out : Word) : Prop :=
  (out = [false,false] ↔ ¬∃ n f g h, Valid n f g h ∧ w = f ++ g ++ h) ∧
  ∀ n f g h, Valid n f g h → w = f ++ g ++ h → Answer f g h out

inductive Action (a : Nat) where
  | left
  | right
  | write (symbol : Fin (a+3))

abbrev Table (a s : Nat) :=
  Fin (s+1) → Fin (a+3) → Option (Fin (s+1) × Action a)

abbrev State (a s : Nat) := Fin (s+1) × Int × (Int → Fin (a+3))

def cells {a : Nat} (w : Word) (head : Int) (i : Int) : Fin (a+3) :=
  match i - head with
  | .negSucc _ => 0
  | .ofNat j => match w[j]? with
                | none => 0
                | some false => 1
                | some true => 2

def step {a s : Nat} (M : Table a s) (z : State a s) : Option (State a s) :=
  let (q,i,t) := z
  match M q (t i) with
  | none => none
  | some (r,.left) => some (r,i-1,t)
  | some (r,.right) => some (r,i+1,t)
  | some (r,.write b) => some (r,i,fun j => if j = i then b else t j)

def run {a s : Nat} (M : Table a s) (w : Word) : Nat → Option (State a s)
  | 0 => some (0,0,cells w 0)
  | j+1 => (run M w j).bind (step M)

def PolynomialTime : Prop :=
  ∃ (a s k : Nat) (M : Table a s), ∀ w : Word,
    ∃ j ≤ (w.length+2)^k, ∃ (q : Fin (s+1)) (i : Int) (out : Word),
      run M w j = some (q,i,cells out i) ∧
      step M (q,i,cells out i) = none ∧ Correct w out

end BitDLP
