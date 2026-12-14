import BinaryCircle.WeightEvaluate
import BinaryCircle.Projective
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Local parameters on the affine Weierstrass curve

The map on the function field extends expansion of regular affine
functions at the point. The order-one element fixes the normalization
of the discrete valuation.
-/

noncomputable section

namespace BinaryCircle.Weight

variable {K J : Type*} [Field K] [Field J]

/-- A change of projective target coordinate in the function field. -/
def mobius (ι : K →+* J) (M : Plane.Mobius K) (x : J) : J :=
  (ι M.a*x + ι M.b) / (ι M.c*x + ι M.d)

namespace Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : Affine K}


structure Expansion (R F S : Type*) [CommRing R] [Field F] [Algebra R F] [Field S]
    [Algebra (PowerSeries K) S] (res : R →+* K) where
  e : R →+* PowerSeries K
  constant : ∀ a, PowerSeries.constantCoeff (e a) = res a
  linear : ∃ a, (e a).order = 1
  field : F →+* S
  extend : ∀ a, field (algebraMap R F a) = algebraMap (PowerSeries K) S (e a)

abbrev Parameter (P : W.Point) (hP : P ≠ 0) :=
  Expansion W.CoordinateRing W.FunctionField (FractionRing (PowerSeries K)) (ev P hP)

end Divisors.Weierstrass
end BinaryCircle.Weight
