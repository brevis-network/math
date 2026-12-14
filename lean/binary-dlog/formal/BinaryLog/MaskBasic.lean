import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Field.Defs

/-!
# Affine masks and the digit safety condition

All digit counts are ordinary natural numbers. The encoding from the
finite field to a digit set is arbitrary.
-/

namespace BinaryLog.Mask

open Finset

/-- A base-`B` remainder close to either edge of its interval. -/
def bad (d B v : ℕ) : Prop :=
  v % B < d + 3 ∨ B ≤ v % B + d + 3

instance (d B v : ℕ) : Decidable (bad d B v) := by
  unfold bad
  infer_instance

/-- At each binary scale the number of unsafe positions is small. -/
def Good (d k : ℕ) (v : Fin d → ℕ) : Prop :=
  ∀ b < k, 4 * (univ.filter (fun i => bad d (2 ^ b) (v i))).card < 2 ^ (k-b)

instance (d k : ℕ) (v : Fin d → ℕ) : Decidable (Good d k v) := by
  unfold Good
  infer_instance

/-- Encode the evaluations of a linear polynomial at `d` distinct points. -/
def mask {d k : ℕ} {F : Type*} [Field F]
    (enc : F ≃ Fin (2 ^ k)) (ξ : Fin d ↪ F) (m : F × F) (i : Fin d) : ℕ :=
  (enc (m.1 * ξ i + m.2)).val

end BinaryLog.Mask
