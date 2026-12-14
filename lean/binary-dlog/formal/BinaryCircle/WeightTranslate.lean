import BinaryCircle.WeightTranslation
import BinaryCircle.TranslationRegular
import BinaryCircle.WeightAlong

/-!
# Translation of actual rational functions

The generic-point translation gives the correct residues by the
two secant formulas. Regularity and inverse translation recover the
order at all pairs of affine points. The common-origin argument then
gives the full divisor. Translation by a rational point commutes with
the coefficient Frobenius.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve BinaryHecke BinaryHecke.Model BinaryCircle.Plane.Local FreeAbelianGroup
open scoped WeierstrassCurve.Affine

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {A C : k}
  [CharP k 2] [CharP L 2] [IsAlgClosed L] [DecidableEq L]

local notation "W" => ((curve A C)⁄L)
local notation "FF" => Affine.FunctionField ((curve A C)⁄L)

namespace Translation

variable (hc : C ≠ 0)

theorem regular (P Q : Point L A C) (hp : P ≠ 0) (hp' : P+Q ≠ 0)
    (f : FF) (a : L) (hf : Regular (ev (P+Q) hp') f a) :
    Regular (ev P hp) (shift hc Q f) a :=
  translation_regular hc (shift hc) (law hc) (on_constants hc) (on_horizontal hc) (on_vertical hc)
    P Q hp hp' f a hf

theorem regular_iff (P Q : Point L A C) (hp : P ≠ 0) (hp' : P+Q ≠ 0)
    (f : FF) (a : L) :
    Regular (ev (P+Q) hp') f a ↔ Regular (ev P hp) (shift hc Q f) a := by
  refine ⟨regular hc P Q hp hp' f a,fun h => ?_⟩
  have hne : P+Q+(-Q) ≠ 0 := by simpa using hp
  have hh := regular hc (P+Q) (-Q) hp' hne (shift hc Q f) a (by simpa using h)
  rwa [law,neg_add_cancel,zero] at hh

omit [CharP L 2] in
include hc in
theorem one_order [(W).IsElliptic] (P : Point L A C) (hp : P ≠ 0) :
    ∃ f, orders P f = 1 := by
  let _ := infinite_points (L := L) A hc
  obtain ⟨Q,h⟩ := ((Set.finite_singleton P).insert 0).exists_notMem
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at h
  exact order_one hp h.1 (Ne.symm h.2)

theorem affine_order [(W).IsElliptic] (Q P : Point L A C)
    (f : FFˣ) (hp : P ≠ 0) (hp' : P+Q ≠ 0) :
    coeff P (divisor (Units.map (shift hc Q).toMonoidHom f)) = coeff (P+Q) (divisor f) := by
  apply orders_preserved hp' hp (one_order hc _ hp') (one_order hc _ hp) (equiv hc Q)
  intro g
  exact exists_congr (regular_iff hc P Q hp hp' g.val)

theorem shift_divisor [(W).IsElliptic] (Q : Point L A C) (f : FFˣ) :
    divisor (Units.map (shift hc Q).toMonoidHom f) = shifted Q (divisor f) := by
  refine all_shifted (fun (R : Point L A C) (g : FFˣ) => Units.map (shift hc R).toMonoidHom g) divisor
    (by intro R T g; apply Units.ext; exact law hc R T g.val) (affine_order hc)
    (fun g => (rep_divisor g).2) (fun g => ?_) (unbounded hc) Q f
  exact (principal_target _).mp ⟨g,(rep_divisor g).1⟩

theorem shift_rep (Q : Point L A C) {f : FFˣ} {Z : FreeAbelianGroup (Point L A C)}
    (h : Rep f Z) : Rep (Units.map (shift hc Q).toMonoidHom f) (shifted Q Z) := by
  let : (W).IsElliptic := base_elliptic hc
  rw [← h.divisor_eq,← shift_divisor hc]
  exact rep_divisor _

section Coefficients

variable {B : Affine L} (σ : L ≃+* L) (hW : B.map σ.toRingHom = B)

omit [CharP L 2] [IsAlgClosed L] [DecidableEq L] in
theorem act_X : coefficientAction σ hW (fieldX B) = fieldX B := by
  change IsFractionRing.ringEquivOfRingEquiv (K := B.FunctionField) (L := B.FunctionField)
    (coefEquiv σ hW)
    (algebraMap B.CoordinateRing B.FunctionField (Affine.CoordinateRing.XClass B 0)) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap,coefEquiv_X,map_zero]
  rfl

omit [CharP L 2] [IsAlgClosed L] [DecidableEq L] in
theorem act_Y : coefficientAction σ hW (fieldY B) = fieldY B := by
  change IsFractionRing.ringEquivOfRingEquiv (K := B.FunctionField) (L := B.FunctionField)
    (coefEquiv σ hW)
    (algebraMap B.CoordinateRing B.FunctionField (Affine.CoordinateRing.YClass B (Polynomial.C 0))) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap,coefEquiv_Y,map_zero]
  rfl

end Coefficients


omit [CharP L 2] in
theorem commute (σ : L ≃+* L) (hw : ((curve A C)⁄L).map σ.toRingHom = ((curve A C)⁄L)) (Q : Point L A C)
    (hx : σ (x Q) = x Q) (hy : σ (y Q) = y Q) (ha : σ (algebraMap k L A) = algebraMap k L A)
    (f : FF) : coefficientAction σ hw (shift hc Q f) = shift hc Q (coefficientAction σ hw f) := by
  by_cases h : Q = 0
  · rw [h,zero,zero]
  have he : (coefficientAction σ hw).comp (shift hc Q) =
      (shift hc Q).comp (coefficientAction σ hw) := by
    apply Generic.field_ext
    · intro a
      rw [RingHom.comp_apply,RingHom.comp_apply,on_constants,act_coeff,on_constants]
    · simp only [RingHom.comp_apply,act_X,on_horizontal hc Q h,map_add,map_pow,map_div₀,
        act_Y,act_coeff,hx,hy,ha]
    · simp only [RingHom.comp_apply,act_Y,on_vertical hc Q h,on_horizontal hc Q h,map_add,
        map_mul,map_pow,map_div₀,act_X,act_coeff,hx,hy,ha]
  exact DFunLike.congr_fun he f

omit [CharP L 2] in
theorem shift_fixed (σ : L ≃+* L) (hw : ((curve A C)⁄L).map σ.toRingHom = ((curve A C)⁄L)) (Q : Point L A C)
    (hx : σ (x Q) = x Q) (hy : σ (y Q) = y Q) (ha : σ (algebraMap k L A) = algebraMap k L A)
    {f : FFˣ} (hf : action σ hw f = f) :
    action σ hw (Units.map (shift hc Q).toMonoidHom f) = Units.map (shift hc Q).toMonoidHom f := by
  apply Units.ext
  exact (commute hc σ hw Q hx hy ha f.val).trans
    (congrArg (shift hc Q) (show coefficientAction σ hw f.val = f.val from congrArg Units.val hf))

end Translation

end BinaryCircle.Weight.Divisors.Weierstrass
