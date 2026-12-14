import BinaryKummer.Counts

/-! # Coordinates on the norm-one circle -/

namespace BinaryKummer

variable {F K U : Type*} [Field F] [Field K] [CommGroup U]

/-- An embedding of the small field and a faithful norm-one subgroup.
The trace coordinate is represented in the small field. -/
structure Circle (F K U : Type*) [Field F] [Field K] [CommGroup U] (q : ℕ) where
  e : F →+* K
  u : U →* K
  inj : Function.Injective u
  conj : ∀ i, (u i)^q = u (i⁻¹)
  tr : U → F
  tr_eq : ∀ i, e (tr i) = u i + u (i⁻¹)

namespace Circle

variable {q : ℕ}

def X (A : Circle F K U q) (c : Fˣ) (i a : U) : F :=
  ((c:F) * A.tr (i/a) + (c:F)⁻¹ * A.tr (i*a)) / (tau (c:F))^2

def Y (A : Circle F K U q) (c : Fˣ) (i a : U) : F := A.X c i (a⁻¹)

def D (A : Circle F K U q) (c : Fˣ) (i : U) : F :=
  1 + (A.tr i)^2 / (tau (c:F))^2

end Circle

end BinaryKummer
