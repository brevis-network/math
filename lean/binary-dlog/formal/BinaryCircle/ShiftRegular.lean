import BinaryCircle.JetFunctions
import BinaryCircle.Parameter
import BinaryCircle.Double
import BinaryCircle.RegularFinite

/-!
# Regular values of translated horizontal coordinates

Away from the fourth extension every quadratic translating point
has a distinct abscissa. The secant formula then gives the regular
value of the translated function. A projective change of coordinate
can be applied at every point where its label is finite.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine
open BinaryCircle.Plane.Local

variable {L : Type*} [Field L] {W : Affine L}

theorem ev_Y {x y : L} (h : W.Nonsingular x y) :
    ev (.some x y h) (Point.some_ne_zero h) (CoordinateRing.YClass W (Polynomial.C 0)) = y := by
  let e := ev (.some x y h) (Point.some_ne_zero h)
  have hy : e (CoordinateRing.YClass W (Polynomial.C y)) = 0 := by
    rw [← RingHom.mem_ker, ev_kernel]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hd : CoordinateRing.YClass W (Polynomial.C 0) =
      CoordinateRing.YClass W (Polynomial.C y) + algebraMap L W.CoordinateRing y := by
    rw [CoordinateRing.YClass, CoordinateRing.YClass,
      IsScalarTower.algebraMap_apply L (Polynomial L) W.CoordinateRing, Polynomial.algebraMap_eq]
    change _ = _ + CoordinateRing.mk W (Polynomial.C (Polynomial.C y))
    simp only [map_sub, map_zero, sub_zero, sub_add_cancel]
  rw [hd, map_add, hy, zero_add, ev_scalar]

theorem Regular.mobius {P : W.Point} (hP : P ≠ 0) {f : W.FunctionField} {x : L}
    (hv : Regular (ev P hP) f x) (M : Plane.Mobius L) (hd : M.c*x+M.d ≠ 0) :
    Regular (ev P hP) (Weight.mobius (coefficient W) M f) ((M.a*x+M.b)/(M.c*x+M.d)) :=
  (((regular_coeff hP M.a).mul hv).add (regular_coeff hP M.b)).div
    (((regular_coeff hP M.c).mul hv).add (regular_coeff hP M.d)) hd

end BinaryCircle.Weight.Divisors.Weierstrass

namespace BinaryCircle.Plane.Local

open BinaryHecke.Model BinaryCircle.Weight.Divisors.Weierstrass
open scoped WeierstrassCurve.Affine

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {A C : k}

theorem fieldX_regular {U : Point L A C} (hu : U ≠ 0) :
    Regular (ev U hu) (fieldX ((curve A C)⁄L)) (x U) := by
  cases U with
  | zero => exact (hu rfl).elim
  | some z w h =>
    have he := Regular.ofRing (J := ((curve A C)⁄L).FunctionField)
      (ev (.some z w h) hu) (WeierstrassCurve.Affine.CoordinateRing.XClass _ 0)
    rw [ev_X, sub_zero] at he
    exact he

theorem fieldY_regular {U : Point L A C} (hu : U ≠ 0) :
    Regular (ev U hu) (fieldY ((curve A C)⁄L)) (y U) := by
  cases U with
  | zero => exact (hu rfl).elim
  | some z w h =>
    have he := Regular.ofRing (J := ((curve A C)⁄L).FunctionField)
      (ev (.some z w h) hu) (WeierstrassCurve.Affine.CoordinateRing.YClass _ (Polynomial.C 0))
    rw [ev_Y] at he
    exact he

variable [DecidableEq L] [CharP L 2]

theorem shiftedX_regular {U H : Point L A C} (hu : U ≠ 0)
    (hsep : H ≠ 0 → x U + x H ≠ 0) :
    Regular (ev U hu) (shiftedX H) (x (U-H)) := by
  by_cases hh : H = 0
  · subst H
    rw [sub_zero, shiftedX]
    simpa only [if_true] using fieldX_regular hu
  have hsec := (secant U (-H) hu (neg_ne_zero.mpr hh) (by rw [x_neg]; exact hsep hh)).2
  rw [y_neg, x_neg] at hsec
  rw [sub_eq_add_neg, hsec, shiftedX]
  simp only [if_neg hh, sq]
  have hr := ((fieldY_regular hu).add (regular_coeff hu (y H + x H))).div
    ((fieldX_regular hu).add (regular_coeff hu (x H))) (hsep hh)
  exact ((((hr.mul hr).add hr).add (fieldX_regular hu)).add
    (regular_coeff hu (x H))).add (regular_coeff hu (algebraMap k L A))

variable [Fintype k]

omit [CharP L 2] in
theorem away_separation {U H : Point L A C}
    (hu : π L A C (π L A C (π L A C (π L A C U))) ≠ U)
    (hh : π L A C (π L A C H) = H) :
    U ≠ H ∧ U ≠ -H := by
  constructor <;> rintro rfl
  · exact hu (by rw [hh, hh])
  · exact hu (by simp only [map_neg, hh])

theorem shiftedX_away {U H : Point L A C}
    (hu : π L A C (π L A C (π L A C (π L A C U))) ≠ U)
    (hh : π L A C (π L A C H) = H) :
    Regular (ev U (ne_zero_of_away hu)) (shiftedX H) (x (U-H)) := by
  apply shiftedX_regular
  intro h hzero
  have hs := away_separation hu hh
  exact (pair U H (ne_zero_of_away hu) h (CharTwo.add_eq_zero.mp hzero)).elim hs.1 hs.2

def coordFunction (M : Mobius L) (H : Point L A C) : ((curve A C)⁄L).FunctionField :=
  Weight.mobius (coefficient ((curve A C)⁄L)) M (shiftedX H)

theorem coordFunction_regular {U H : Point L A C}
    (hu : π L A C (π L A C (π L A C (π L A C U))) ≠ U)
    (hh : π L A C (π L A C H) = H) (M : Mobius L)
    {c : L} (hv : cover M H U = some c) :
    Regular (ev U (ne_zero_of_away hu)) (coordFunction M H) c := by
  have hn := sub_ne_zero.mpr (away_separation hu hh).1
  rw [cover, abscissa_of_ne_zero hn, direction] at hv
  simp only [Mobius.apply, mul_one] at hv
  split at hv
  · contradiction
  next hd =>
    rw [← Option.some.inj hv]
    exact (shiftedX_away hu hh).mobius _ M hd

omit [Fintype k] [CharP L 2] in
theorem cover_shift (M : Mobius L) (H R U : Point L A C) :
    cover M (H-R) U = cover M H (U+R) := by
  rw [cover, cover, show U-(H-R) = U+R-H by abel]

theorem coordFunction_shift_regular {U H R : Point L A C}
    (hu : π L A C (π L A C (π L A C (π L A C U))) ≠ U)
    (hh : π L A C (π L A C H) = H) (hr : π L A C R = R) (M : Mobius L)
    {c : L} (hv : cover M H (U+R) = some c) :
    Regular (ev U (ne_zero_of_away hu)) (coordFunction M (H-R)) c :=
  coordFunction_regular hu (by rw [map_sub, map_sub, hh, hr, hr]) M
    ((cover_shift M H R U).trans hv)

end BinaryCircle.Plane.Local
