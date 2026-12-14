import BinaryTwo.Dense

/-!
# A dense irreducibility test for fields with 2^m elements

At each step, m modular squarings move from one Frobenius power of
the indeterminate to the next. The test checks every possible degree
of a smaller irreducible factor by a polynomial gcd.
-/

namespace BinaryCircle.Rabin

open BinaryTwo

variable {K : Type*} [Field K] [DecidableEq K]

/-- The returned polynomial represents v raised to the power 2^m. -/
def square (f : List K) : ℕ → List K → List K
  | 0, v => v
  | m+1, v => square f m (Dense.rem (Dense.mul v v) f)

/-- Compare a Frobenius power with the indeterminate. -/
def compareX (f v : List K) : Bool :=
  decide ((Dense.top (Dense.gcd f (Dense.add v (Dense.mon 1 (-1))))).1 = 0)

def visit (m : ℕ) (f : List K) : ℕ → List K → Bool
  | 0, _ => true
  | n+1, v =>
    let w := square f m v
    compareX f w && visit m f n w

/-- Over a field of cardinality 2^m this accepts exactly the irreducible
polynomials, irrespective of leading zeros or the leading coefficient. -/
def check (m : ℕ) (f : List K) : Bool :=
  let d := (Dense.top f).1
  decide (0 < d) && visit m f (d/2) [0,1]

end BinaryCircle.Rabin
