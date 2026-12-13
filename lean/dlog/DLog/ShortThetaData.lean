import DLog.BallShort
import DLog.BallTheta
import DLog.DuplicationArithmetic

/-!
# A short one-dimensional theta branch

The outer rank and the squared radius are both one. For each filter point
the algorithm evaluates a theta sum on the line, removes the zero vector,
divides by the first Gaussian weight and restores the zero vector.
The short filter is enumerated directly. This branch tests the lattice
to CRT computation and does not exercise the full Gaussian filter expansion.
-/

namespace DLog.ShortTheta

open Matrix
open DLog.BallPhase (Task)
open DLog.BallTheta (Oracle)
open DLog.DuplicationTable (Pair factor unit quotient)

def step (b : ℕ) : ℕ := Nat.sqrt (8 * b) + 1

def work (b : ℕ) : ℕ := 8 * step b ^ 2 + (22 * b + 8)

def basis (b : ℕ) : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => (step b : ℚ)

def freq (b : ℕ) (u : ℚ) : Fin 1 → ℚ := fun _ => u / step b

def node (b : ℕ) : ℚ := factor (work b) ((step b : ℚ) ^ 2)

def response (O : Oracle) (b : ℕ) (u : ℚ) : Pair := O 1 (basis b) 0 (freq b u) (work b)

def extract (z : ℚ) (w : Pair) : Pair := (1, 0) + quotient (w - (1, 0)) z

def entry (O : Oracle) (b : ℕ) (z u v : ℚ) : Pair :=
  Exponentials.mul (unit (22 * b + 2) v) (extract z (response O b u))

/-- When the task has rank one this sum consists of the only row. -/
def slope (T : Task) (y : Fin T.d → ℤ) : ℚ :=
  ∑ i, (T.A *ᵥ (fun j => (y j : ℚ))) i

def linear (T : Task) (y : Fin T.d → ℤ) : ℚ := T.c ⬝ᵥ (fun j => (y j : ℚ))

def evaluate (O : Oracle) : BallFourier.Evaluator := fun T =>
  let z := node T.b
  ∑ y ∈ T.filterBox, entry O T.b z (slope T y) (linear T y)

def residue {p : ℕ} (O : Oracle) (Q : BallCRT.Query p) (r : ℕ) : ℕ :=
  BallShared.residue (evaluate O) Q r

/-- The same streamed reconstruction as in the short example. The positive
transform uses the theta evaluator at each point. -/
def count {p : ℕ} (O : Oracle) (Q : BallCRT.Query p) (rs : List ℕ) : ZMod p :=
  ((p - 1 : ℕ) : ZMod p)⁻¹ *
    (CRT.stream rs id (residue O Q) (Recover.scale rs.length) p : ZMod p)

def signedCount (O : Oracle) : ZMod 5 := count O BallShort.signedQuery [3, 7, 11]

end DLog.ShortTheta
