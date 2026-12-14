import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-! Coordinates on the short model of a complex period lattice. -/
noncomputable section
namespace BinaryCM

def x (L : PeriodPair) (z : ℂ) : ℂ := L.weierstrassP z
def y (L : PeriodPair) (z : ℂ) : ℂ := L.derivWeierstrassP z / 2
def A (L : PeriodPair) : ℂ := -L.g₂ / 4
def B (L : PeriodPair) : ℂ := -L.g₃ / 4

def Step (L M : PeriodPair) (T : ℂ) : Prop :=
  T ∉ L.lattice ∧ 2 * T ∈ L.lattice ∧
    ∀ z : ℂ, z ∈ M.lattice ↔ z ∈ L.lattice ∨ z - T ∈ L.lattice

def Scale (L M : PeriodPair) (μ : ℂ) : Prop :=
  μ ≠ 0 ∧ ∀ z : ℂ, z ∈ M.lattice ↔ μ * z ∈ L.lattice

end BinaryCM
