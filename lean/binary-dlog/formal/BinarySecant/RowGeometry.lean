import BinarySecant.Grid
import BinarySecant.PencilBasic
import Mathlib.Data.Matrix.Basic

/-!
# Incidence data for the translated pairs

The two degree-two divisors are translated by minus r and plus r.
These conditions concern only the grid and the multiplicities of the
finite sections. No solution of any linear system is part of the data.
-/

noncomputable section

namespace BinarySecant.Rows

open BinaryCircle

variable {T Γ X I R S : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [CommRing S] {D : Data T Γ X I R}

/-- Multiplicities from the actual row of the single chart. -/
def mult (P : Pencil D) (r : Active T) (a : I × I) (x : X) : ℕ :=
  D.mult true (index r) (P.τ r.val a.1) (P.τ (-r.val) a.2) x

/-- Recover a weighted incidence matrix from the raw multiplicities. -/
structure GeometryRows [DecidableEq I] (P : Pencil D) (r : Active T)
    (special : Finset (I × I)) (h : Sˣ) (M : Matrix (I × I) X S) : Prop where
  boundary : ∀ a t, M a (D.z true t) = edge h (P.v (t+r.val)) (P.v (t-r.val)) a
  regular : ∀ a t, a.1=P.v (t+r.val) ∨ a.2=P.v (t-r.val) → a ∉ special
  boundary_mult : ∀ a t, mult P r a (D.z true t) =
    if a.1=P.v (t+r.val) ∨ a.2=P.v (t-r.val) then 1 else 0
  interior : ∀ a x, x ∉ Set.range (D.z true) →
    (mult P r a x : S) = weight h special a * M a x

end BinarySecant.Rows
