import BinaryCM.Path
import Mathlib.RingTheory.Valuation.ValuationSubring

noncomputable section
namespace BinaryCM

def sj (L : PeriodPair) : ℂ :=
  1728 * (4*A L ^ 3) / (4*A L ^ 3 + 27*B L ^ 2)

def Edge (j k u : ℂ) : Prop :=
  u ≠ 0 ∧ j * u = (u+16)^3 ∧ k * u^2 = (u+256)^3

def HasNeighbours (j : ℂ) (s : Set ℂ) : Prop :=
  j = 0 ∨ j = 1728 ∨
    ∃ k ∈ s, ∃ l ∈ s, ∃ u v : ℂ, Edge j k u ∧ Edge j l v ∧ u ≠ v

def Closed (j : ℂ) : Prop :=
  ∃ s : Set ℂ, s.Finite ∧ j ∈ s ∧ ∀ i ∈ s, HasNeighbours i s

end BinaryCM
