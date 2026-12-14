import Mathlib.FieldTheory.Finite.Basic

/-!
# Scalar counts for the Kummer circle relation

The argument order throughout is x, y, x', y'.
-/

namespace BinaryKummer

variable {F : Type*} [Field F]

def tau (t : F) : F := t + t⁻¹

def delta (x y x' y' : F) : F := x * y' + x' * y

def rad (x y x' y' : F) : F := (1 + x*y) * (1 + x'*y')

def weight (x y x' y' : F) : F := x*y + x'*y'

def jac (t : Fˣ) (x y : F) : F := (t:F)*x + y/(t:F)

def solves (j : Fˣ) (x y x' y' : F) (st : Fˣ × Fˣ) : Prop :=
  tau (st.1:F) = jac st.2 x y ∧ tau ((st.1 / j : Fˣ):F) = jac st.2 x' y'

variable [DecidableEq F]

instance (j : Fˣ) (x y x' y' : F) (st : Fˣ × Fˣ) : Decidable (solves j x y x' y' st) := by
  unfold solves
  infer_instance

def countN [Fintype F] (j : Fˣ) (x y x' y' : F) : ℕ :=
  (Finset.univ.filter (solves j x y x' y')).card

def edge (j : Fˣ) (x x' : F) : ℕ :=
  if x = (j:F)*x' ∧ x ≠ 0 then 1 else 0

def countB (j : Fˣ) (x y x' y' : F) : ℕ :=
  edge j x x' + edge j x' x + edge j y y' + edge j y' y

def countE (x y x' y' : F) : ℕ :=
  (if x = 0 ∧ x' = 0 then 1 else 0) + (if y = 0 ∧ y' = 0 then 1 else 0)

def diag (x y x' y' : F) : ℕ := if x = x' ∧ y = y' then 1 else 0

def artin [Fintype F] (x : F) : ℕ :=
  (Finset.univ.filter (fun w : F => w^2+w = x)).card

end BinaryKummer
