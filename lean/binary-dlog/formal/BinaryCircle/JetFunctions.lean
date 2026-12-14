import BinaryCircle.EvaluateAt
import BinaryCircle.Projective

/-! # Rational functions for a translated horizontal projection -/

noncomputable section

namespace BinaryCircle.Plane.Local

open WeierstrassCurve WeierstrassCurve.Affine BinaryHecke.Model
open BinaryCircle.Weight.Divisors.Weierstrass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A c : k}

def fieldX (W : Affine K) : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W 0)

def fieldY (W : Affine K) : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.YClass W (Polynomial.C 0))

/-- The horizontal coordinate following translation by -H. -/
def shiftedX [DecidableEq K] (H : BinaryHecke.Model.Point K A c) :
    ((curve A c)⁄K).FunctionField :=
  let W := (curve A c)⁄K
  let ι := coefficient W
  if H = 0 then fieldX W else
    let r := (fieldY W + ι (y H + x H))/(fieldX W + ι (x H))
    r^2 + r + fieldX W + ι (x H) + ι (algebraMap k K A)

end BinaryCircle.Plane.Local

end
