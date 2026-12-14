import BinaryTwo.Basic
import BinaryHermite.MinimumSystem

/-!
# Coefficient representation of a pair of interpolating polynomials

The two coefficient vectors have the common prescribed length `d*s+1`.
The polynomial view of the vectors is used only in correctness statements.
-/

namespace BinaryTwo

open Polynomial

abbrev Pair (d s : ℕ) (K : Type*) := (Fin (d*s+1) → K) × (Fin (d*s+1) → K)

variable {d s : ℕ} {K : Type*} [Field K]

noncomputable def toPoly (p : Pair d s K) : K[X] × K[X] :=
  (BinaryHermite.polynomial p.1, BinaryHermite.polynomial p.2)

theorem toPoly_coeff (p : Pair d s K) (i : Fin (d*s+1)) :
    (toPoly p).1.coeff i.val = p.1 i ∧ (toPoly p).2.coeff i.val = p.2 i :=
  ⟨BinaryHermite.polynomial_coeff _ _,BinaryHermite.polynomial_coeff _ _⟩

theorem toPoly_degree (p : Pair d s K) :
    (toPoly p).1.natDegree ≤ d*s ∧ (toPoly p).2.natDegree ≤ d*s :=
  ⟨BinaryHermite.polynomial_degree _,BinaryHermite.polynomial_degree _⟩

end BinaryTwo
