import BinaryCM.Periods

/-! Cyclic degree-two isogeny paths written as complex lattices. -/
noncomputable section
namespace BinaryCM

structure Path (L : PeriodPair) (μ : ℂ) (e : ℕ) where
  lat : ℕ → PeriodPair
  start : lat 0 = L
  stop : Scale L (lat e) μ
  forward : ∀ i < e, ∃ T : ℂ, Step (lat i) (lat (i+1)) T
  backward : ∀ i < e, ∀ T : ℂ, Step (lat i) (lat (i+1)) T →
    ∃ (M : PeriodPair) (U κ : ℂ), Step (lat i) M U ∧
      Scale (lat ((i + e - 1) % e)) M κ ∧ U - T ∉ (lat i).lattice

structure Roots (μ ν : ℂ) (t : ℤ) (e : ℕ) : Prop where
  pos : 0 < e
  odd : Odd t
  sum : μ + ν = (t : ℂ)
  mul : μ * ν = (2:ℂ)^e
  im : μ.im ≠ 0

def FixedPeriod (L : PeriodPair) (μ z : ℂ) (m : ℕ) : Prop :=
  μ*z - z ∈ L.lattice ∧
    ∀ i : ℕ, (i:ℂ)*z ∈ L.lattice ↔ m ∣ i

end BinaryCM
