import BinaryHecke.Elliptic

/-! # Coordinates of an ordinary elliptic curve in characteristic two -/

namespace BinaryHecke.Anti

variable {E K : Type*} [AddCommGroup E] [Field K] {q d : ℕ}

/-- The affine coordinate equation and Frobenius law used in the geometric
part of the reduction. The values of the coordinates at zero are ignored. -/
structure Ordinary (D : Elliptic.Data q d E K) (A C : K) where
  y : E → K
  coord : ∀ V, V ≠ 0 → y (D.π V) = y V ^ q
  neg : ∀ V, V ≠ 0 → y (-V) = y V + D.x V
  affine : ∀ V, V ≠ 0 →
    y V ^ 2 + D.x V * y V = (D.x V)^3 + A * (D.x V)^2 + C^2
  realize : ∀ z w : K, z ≠ 0 → w^2 + z*w = z^3 + A*z^2 + C^2 →
    ∃ V : E, V ≠ 0 ∧ D.x V = z ∧ y V = w

end BinaryHecke.Anti
