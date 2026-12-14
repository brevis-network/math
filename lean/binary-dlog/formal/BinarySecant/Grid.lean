import BinarySecant.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finset.Prod

/-! # Entries of the weighted grid -/

namespace BinarySecant

variable {I : Type*} [DecidableEq I]

def bit (R : Type*) [CommRing R] (i j : I) : R := if i=j then 1 else 0

def plot (R : Type*) [CommRing R] (σ : Equiv.Perm I) (a : I × I) : R :=
  bit R (σ a.1) a.2

variable {R : Type*} [CommRing R]

def edge (h : Rˣ) (i j : I) (a : I × I) : R :=
  (h⁻¹).val * (bit R i a.1 + bit R j a.2) - bit R i a.1 * bit R j a.2

def weight (h : Rˣ) (S : Finset (I × I)) (a : I × I) : R :=
  if a ∈ S then h.val else 1

def height (h : Rˣ) (S : Finset (I × I)) (w : I → R) (a : I × I) : R :=
  (if a ∈ S then (h⁻¹).val else 1) * (w a.1 + w a.2)

theorem weight_mul_height (h : Rˣ) (S : Finset (I × I)) (w : I → R) (a : I × I) :
    weight h S a * height h S w a = w a.1 + w a.2 := by
  by_cases ha : a ∈ S <;> simp [weight,height,ha,← mul_assoc]

end BinarySecant
