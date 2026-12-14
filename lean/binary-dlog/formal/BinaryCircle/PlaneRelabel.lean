import BinaryCircle.PlaneExtract

/-!
# Transporting a pair of projective charts along a label equivalence

Only the names of the parameter points change. The projective
coordinates, their Taylor coefficients and the three cofactor rows are
the same, including at repeated labels.
-/

namespace BinaryCircle.Plane

variable {G H K : Type*} [Field K]

def Chart.relabel (D : Chart G K) (e : G ≃ H) : Chart H K where
  jet x := D.jet (e.symm x)
  mate x := e (D.mate (e.symm x))
  nz x := D.nz (e.symm x)
  pair x y := by rw [D.pair,e.symm.injective.eq_iff,e.symm_apply_eq]
  ram x := by rw [D.ram,e.symm_apply_eq]
  branch x hx := D.branch _ (e.symm_apply_eq.mpr hx)

def Covers.relabel (D : Covers G K) (e : G ≃ H) : Covers H K where
  left := D.left.relabel e
  right := D.right.relabel e
  distinct x := e.injective.ne (D.distinct (e.symm x))

variable (D : Covers G K) (e : G ≃ H)

theorem Covers.relabel_row (x : G) (n : ℕ) :
    (D.relabel e).row (e x) n = D.row x n := by
  simp only [row,relabel,Chart.relabel,e.symm_apply_apply]

variable [DecidableEq G] [DecidableEq H]

theorem Covers.relabel_through (p r t : G) :
    (D.relabel e).through (e p) (e r) (e t) = D.through p r t := by
  simp only [through,constraints,e.injective.eq_iff,relabel_row]

end BinaryCircle.Plane
