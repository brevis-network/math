import BinaryCircle.PlaneNormalize

/-!
# Polarization and proportionality for bilinear grids

Both notions apply to coefficient vectors before choosing projective
representatives. The determinant is written in characteristic-two form.
-/

namespace BinarySecant

open BinaryCircle.Plane

variable {k : Type*} [Field k]

/-- The polarization of the determinant in characteristic two. -/
def polar (F G : Raw k) : k := F.e*G.f+F.f*G.e+F.t*G.u+F.u*G.t

/-- The characteristic-two determinant. -/
def singular (F : Raw k) : k := F.e*F.f+F.t*F.u

/-- The two forms differ by a nonzero factor. -/
def similar (F G : Raw k) : Prop := ∃ a : k, a ≠ 0 ∧ F = G.scale a

end BinarySecant

