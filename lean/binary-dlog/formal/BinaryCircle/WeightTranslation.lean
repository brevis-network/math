import BinaryCircle.WeightGeneric
import BinaryCircle.WeightShift
import BinaryCircle.JetOrdinate

/-!
# The translation action on the binary function field

Write T for the generic point. Evaluation at T+Q defines a field
endomorphism since this point cannot be constant. Its effect on T
and on constant points shows the group law, including inverse
translations. We also give the explicit two secant formulas.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass.Translation

open WeierstrassCurve BinaryHecke BinaryHecke.Model BinaryCircle.Plane.Local
open scoped WeierstrassCurve.Affine

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {A C : k}

local notation "W" => ((curve A C)⁄L)
local notation "FF" => Affine.FunctionField ((curve A C)⁄L)

theorem model_eq {M : Type*} [Field M] [Algebra k M] [Algebra L M] [IsScalarTower k L M]
    (z w : M) :
    (w^2 + (algebraMap L M (WeierstrassCurve.a₁ W)*z + algebraMap L M (WeierstrassCurve.a₃ W))*w =
      z^3 + algebraMap L M (WeierstrassCurve.a₂ W)*z^2 + algebraMap L M (WeierstrassCurve.a₄ W)*z +
        algebraMap L M (WeierstrassCurve.a₆ W)) ↔
      Kloosterman.eqn (algebraMap k M A) (algebraMap k M C) z w := by
  change (w^2 + (algebraMap L M (algebraMap k L 1)*z + algebraMap L M (algebraMap k L 0))*w =
    z^3 + algebraMap L M (algebraMap k L A)*z^2 + algebraMap L M (algebraMap k L 0)*z +
    algebraMap L M (algebraMap k L (C^2))) ↔ _
  simp only [Kloosterman.eqn,← IsScalarTower.algebraMap_apply,map_zero,map_one,map_pow,
    one_mul,zero_mul,add_zero]

theorem generic_equation :
    Kloosterman.eqn (algebraMap k FF A) (algebraMap k FF C) (fieldX W) (fieldY W) := by
  apply (model_eq (A := A) (C := C) (L := L) _ _).mp
  have h := Generic.field_equation W
  simp only [Generic.coeff_alg] at h
  exact h

variable [CharP k 2] (hc : C ≠ 0)

def generic : Point FF A C := (realize hc _ _ generic_equation).choose

theorem generic_ne : generic (A := A) (L := L) hc ≠ 0 :=
  (realize hc _ _ generic_equation).choose_spec.1

theorem generic_x : x (generic hc) = fieldX W :=
  (realize hc _ _ generic_equation).choose_spec.2.1

theorem generic_y : y (generic hc) = fieldY W :=
  (realize hc _ _ generic_equation).choose_spec.2.2

variable [DecidableEq L]

def moved (Q : Point L A C) := generic hc + Model.extend L FF A C Q

theorem moved_nonconstant (Q R : Point L A C) : moved hc Q ≠ Model.extend L FF A C R := by
  intro h
  have he : generic hc = Model.extend L FF A C (R-Q) := by
    rw [map_sub]
    exact eq_sub_iff_add_eq.mpr h
  have hh := congrArg Model.x he
  rw [generic_x,extend_x] at hh
  exact Generic.nonconstant W (x (R-Q)) (hh.trans (Generic.coeff_alg _ _).symm)

theorem moved_ne (Q : Point L A C) : moved hc Q ≠ 0 :=
  fun h => moved_nonconstant hc Q 0 (h.trans (map_zero _).symm)

omit [DecidableEq L] in
include hc in
theorem base_elliptic : (W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  change IsUnit (((curve A C).map (algebraMap k L)).Δ)
  rw [WeierstrassCurve.map_Δ,Model.discriminant]
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap k L).injective).mpr (pow_ne_zero _ hc))

theorem moved_avoids (Q : Point L A C) (z w : L) (h : (W).Nonsingular z w)
    (hz : x (moved hc Q) = algebraMap L FF z)
    (hw : y (moved hc Q) = algebraMap L FF w) : False := by
  apply moved_nonconstant hc Q (.some z w h)
  have hn := moved_ne hc Q
  generalize moved hc Q = P at hz hw hn ⊢
  cases P with
  | zero => exact (hn rfl).elim
  | some a b h' =>
    unfold Model.extend Affine.Point.baseChange
    rw [Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨hz,hw⟩

variable [IsAlgClosed L]

def shift (Q : Point L A C) : FF →+* FF :=
  let : (W).IsElliptic := base_elliptic hc
  Generic.field W (x (moved hc Q)) (y (moved hc Q))
    ((model_eq (L := L) _ _).mpr (Model.affine _ (moved_ne hc Q))) (moved_avoids hc Q)

theorem on_X (Q : Point L A C) : shift hc Q (fieldX W) = x (moved hc Q) := by
  let : (W).IsElliptic := base_elliptic hc
  unfold shift
  exact Generic.on_X _ _ _ _ _

theorem on_Y (Q : Point L A C) : shift hc Q (fieldY W) = y (moved hc Q) := by
  let : (W).IsElliptic := base_elliptic hc
  unfold shift
  exact Generic.on_Y _ _ _ _ _

theorem on_constants (Q : Point L A C) (a : L) :
    shift hc Q (coefficient W a) = coefficient W a := by
  let : (W).IsElliptic := base_elliptic hc
  unfold shift
  exact (Generic.on_constant _ _ _ _ _ _).trans (Generic.coeff_alg _ _).symm


def shiftAlg (Q : Point L A C) : FF →ₐ[L] FF where
  __ := shift hc Q
  commutes' a := by
    change shift hc Q (algebraMap L FF a) = algebraMap L FF a
    rw [← Generic.coeff_alg, on_constants]

def onPoint (Q : Point L A C) : Point FF A C →+ Point FF A C :=
  Affine.Point.map (W' := curve A C) (shiftAlg hc Q)

theorem x_onPoint (Q : Point L A C) (P : Point FF A C) :
    x (onPoint hc Q P) = shift hc Q (x P) := by
  cases P with
  | zero => exact (map_zero _).symm
  | some a b h => rfl

theorem y_onPoint (Q : Point L A C) (P : Point FF A C) :
    y (onPoint hc Q P) = shift hc Q (y P) := by
  cases P with
  | zero => exact (map_zero _).symm
  | some a b h => rfl

theorem on_generic (Q : Point L A C) :
    onPoint hc Q (generic hc) = moved hc Q := by
  have ha : x (onPoint hc Q (generic hc)) = x (moved hc Q) := by
    rw [x_onPoint,generic_x,on_X]
  have hb : y (onPoint hc Q (generic hc)) = y (moved hc Q) := by
    rw [y_onPoint,generic_y,on_Y]
  have ht : onPoint hc Q (generic hc) ≠ 0 := fun he =>
    generic_ne hc (Affine.Point.map_injective (W' := curve A C) (shiftAlg hc Q)
      (he.trans (map_zero _).symm))
  have hu := moved_ne hc Q
  generalize onPoint hc Q (generic hc) = T at ha hb ht ⊢
  generalize moved hc Q = U at ha hb hu ⊢
  cases T with
  | zero => exact (ht rfl).elim
  | some _ _ _ =>
    cases U with
    | zero => exact (hu rfl).elim
    | some _ _ _ => rw [Affine.Point.some.injEq]; exact ⟨ha,hb⟩

theorem on_extend (Q R : Point L A C) :
    onPoint hc Q (Model.extend L FF A C R) = Model.extend L FF A C R := by
  cases R with
  | zero => rfl
  | some z w h =>
    unfold Model.extend Affine.Point.baseChange onPoint
    rw [Affine.Point.map_some,Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨(shiftAlg hc Q).commutes z,(shiftAlg hc Q).commutes w⟩

theorem on_moved (Q R : Point L A C) : onPoint hc Q (moved hc R) = moved hc (Q+R) := by
  rw [moved,map_add,on_generic,on_extend,moved,moved,map_add,add_assoc]

theorem law (Q R : Point L A C) (f : FF) :
    shift hc Q (shift hc R f) = shift hc (Q+R) f := by
  have he : (shift hc Q).comp (shift hc R) = shift hc (Q+R) := by
    apply Generic.field_ext
    · intro a
      rw [RingHom.comp_apply,on_constants,on_constants,on_constants]
    · rw [RingHom.comp_apply,on_X,← x_onPoint,on_moved,on_X]
    · rw [RingHom.comp_apply,on_Y,← y_onPoint,on_moved,on_Y]
  exact DFunLike.congr_fun he f

theorem zero (f : FF) : shift hc (0 : Point L A C) f = f := by
  have he : shift hc (0 : Point L A C) = RingHom.id FF := by
    apply Generic.field_ext
    · exact on_constants hc 0
    · rw [on_X,moved,map_zero,add_zero,generic_x,RingHom.id_apply]
    · rw [on_Y,moved,map_zero,add_zero,generic_y,RingHom.id_apply]
  exact DFunLike.congr_fun he f

def equiv (Q : Point L A C) : FF ≃+* FF where
  __ := shift hc Q
  invFun := shift hc (-Q)
  left_inv f := by
    change shift hc (-Q) (shift hc Q f) = f
    rw [law,neg_add_cancel,zero]
  right_inv f := by
    change shift hc Q (shift hc (-Q) f) = f
    rw [law,add_neg_cancel,zero]

omit [IsAlgClosed L] in
theorem avoids (Q : Point L A C) :
    x (generic hc) + x (Model.extend L FF A C Q) ≠ 0 := by
  let : CharP FF 2 := charP_of_injective_ringHom (algebraMap k FF).injective 2
  rw [generic_x,extend_x,← Generic.coeff_alg,Ne,CharTwo.add_eq_zero]
  exact Generic.nonconstant _ _

theorem on_horizontal (Q : Point L A C) (hq : Q ≠ 0) :
    shift hc Q (fieldX W) =
      let r := (fieldY W + coefficient W (y Q)) / (fieldX W + coefficient W (x Q))
      r^2+r+fieldX W+coefficient W (x Q)+coefficient W (algebraMap k L A) := by
  let : CharP FF 2 := charP_of_injective_ringHom (algebraMap k FF).injective 2
  have hq' : Model.extend L FF A C Q ≠ 0 :=
    fun h => hq (Model.extend_injective (h.trans (map_zero _).symm))
  have he := (Model.secant _ _ (generic_ne hc) hq' (avoids hc Q)).2
  rw [generic_x,generic_y,extend_x,extend_y,IsScalarTower.algebraMap_apply k L FF A] at he
  simp only [on_X,Generic.coeff_alg]
  exact he

theorem on_vertical (Q : Point L A C) (hq : Q ≠ 0) :
    shift hc Q (fieldY W) =
      let r := (fieldY W + coefficient W (y Q)) / (fieldX W + coefficient W (x Q))
      fieldY W + shift hc Q (fieldX W) + r * (shift hc Q (fieldX W) + fieldX W) := by
  let : CharP FF 2 := charP_of_injective_ringHom (algebraMap k FF).injective 2
  have hq' : Model.extend L FF A C Q ≠ 0 :=
    fun h => hq (Model.extend_injective (h.trans (map_zero _).symm))
  have he := secant_y _ _ (generic_ne hc) hq' (avoids hc Q)
  rw [generic_x,generic_y,extend_x,extend_y] at he
  simp only [on_Y,on_X,Generic.coeff_alg]
  exact he

end BinaryCircle.Weight.Divisors.Weierstrass.Translation
