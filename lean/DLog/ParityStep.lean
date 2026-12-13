import DLog.VoronoiQuery

/-!
# Geometric inputs for the parity table construction

Index `i : Fin n` denotes the column added in the transition from `A i.val`
to `A (i.val + 1)`. The closest-point query uses the old basis and a
target formed from the new basis.
-/

namespace DLog.ParityBuild

open VoronoiDescent

variable {n : ℕ}

def K (n : ℕ) : ℕ := Nat.sqrt (2 ^ n - 1)

def bits (r : Class n 2) : Coeff n := fun j => (r j).val

def seed (i : Fin n) (r : Class n 2) (k : ℤ) : Coeff n :=
  fun j => if j = i then k else bits r j

def front (i : Fin n) (y : Coeff n) : Coeff n :=
  fun j => if j < i then y j else 0

def target (B : Basis n) (i : Fin n) (r : Class n 2) (k : ℤ) : Vec ℚ n :=
  fun j => -(point ℚ B (seed i r k) j) / 2

def answer (i : Fin n) (r : Class n 2) (k : ℤ) (y : Coeff n) : Coeff n :=
  seed i r k + (2 : ℕ) • front i y

/-- Binary representatives suffice at the orthogonal starting basis. -/
def Zero (A : ℕ → Basis n) : Prop :=
  ∀ z : Coeff n, lengthSq (A 0) (bits (residue 2 z)) ≤ lengthSq (A 0) z

/-- With coordinate `i` fixed, an old-basis closest vector supplies the
optimal prefix after its remaining coordinates are discarded. -/
def Step (A : ℕ → Basis n) : Prop :=
  ∀ (i : Fin n) (z y : Coeff n),
    (∀ w, normSq (target (A (i.val + 1)) i (residue 2 z) (z i) - point ℚ (A i.val) y) ≤
      normSq (target (A (i.val + 1)) i (residue 2 z) (z i) - point ℚ (A i.val) w)) →
    lengthSq (A (i.val + 1)) (answer i (residue 2 z) (z i) y) ≤ lengthSq (A (i.val + 1)) z

/-- Only globally shortest representatives of their own classes need to
lie inside the search interval on the new coordinate. -/
def Bound (A : ℕ → Basis n) : Prop :=
  ∀ (i : Fin n) (z : Coeff n),
    (∀ w, residue 2 w = residue 2 z →
      lengthSq (A (i.val + 1)) z ≤ lengthSq (A (i.val + 1)) w) →
    (z i).natAbs ≤ K n

structure Valid (A : ℕ → Basis n) : Prop where
  hdet : ∀ i : ℕ, i ≤ n → (A i).det ≠ 0
  hzero : Zero A
  hstep : Step A
  hbound : Bound A

end DLog.ParityBuild
