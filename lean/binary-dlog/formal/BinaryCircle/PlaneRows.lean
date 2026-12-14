import BinaryCircle.PlaneNormalize

/-! # Linear constraints on bilinear plane coefficients -/

namespace BinaryCircle.Plane

abbrev Row (K : Type*) := Fin 4 → K

variable {K : Type*} [Field K]

def hit (B : Raw K) (r : Row K) := B.e*r 0 + B.t*r 1 + B.u*r 2 + B.f*r 3

def Free (r s t : Row K) : Prop :=
  ∀ a b c : K, (∀ i, a*r i+b*s i+c*t i=0) → a=0 ∧ b=0 ∧ c=0

end BinaryCircle.Plane
