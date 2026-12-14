import BinaryCircle.Parameter
import BinaryCircle.JetFunctions
import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Substitution into the coordinate ring

The two affine series define a ring homomorphism by the Weierstrass
equation. An order-one image rules out a nonzero kernel, since the
coordinate ring is integral over a polynomial ring in one variable.
This permits extension to fractions without an extra assumption.
-/

noncomputable section

namespace BinaryCircle.Plane.Local

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open BinaryCircle.Weight.Divisors.Weierstrass

variable {K : Type*} [Field K] {W : Affine K}

def substitution (W : Affine K) (Z Y : PowerSeries K)
    (h : Y^2 + (PowerSeries.C W.a₁*Z + PowerSeries.C W.a₃)*Y =
      Z^3 + PowerSeries.C W.a₂*Z^2 + PowerSeries.C W.a₄*Z + PowerSeries.C W.a₆) :
    W.CoordinateRing →+* PowerSeries K :=
  AdjoinRoot.lift (eval₂RingHom PowerSeries.C Z) Y (by
    simp only [Affine.polynomial,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,
      coe_eval₂RingHom,sub_eq_zero,h])

section Substitution

variable {Z Y : PowerSeries K}
    (h : Y^2 + (PowerSeries.C W.a₁*Z + PowerSeries.C W.a₃)*Y =
      Z^3 + PowerSeries.C W.a₂*Z^2 + PowerSeries.C W.a₄*Z + PowerSeries.C W.a₆)

theorem subst_X (a : K) :
    substitution W Z Y h (CoordinateRing.XClass W a) = Z - PowerSeries.C a := by
  rw [substitution,CoordinateRing.XClass,CoordinateRing.mk,AdjoinRoot.lift_mk,eval₂_C,
    coe_eval₂RingHom,eval₂_sub,eval₂_X,eval₂_C]

theorem subst_Y (a : K) :
    substitution W Z Y h (CoordinateRing.YClass W (C a)) = Y - PowerSeries.C a := by
  rw [substitution,CoordinateRing.YClass,CoordinateRing.mk,AdjoinRoot.lift_mk,eval₂_sub,
    eval₂_X,eval₂_C,coe_eval₂RingHom,eval₂_C]

theorem subst_scalar (a : K) :
    substitution W Z Y h (algebraMap K W.CoordinateRing a) = PowerSeries.C a := by
  change substitution W Z Y h (AdjoinRoot.of W.polynomial (C a)) = _
  rw [substitution,AdjoinRoot.lift_of,coe_eval₂RingHom,eval₂_C]

private theorem ev_Y_root {z w : K} (hw : W.Nonsingular z w) :
    ev (.some z w hw) (Point.some_ne_zero hw) (AdjoinRoot.root W.polynomial) = w := by
  have hzero : ev (.some z w hw) (Point.some_ne_zero hw) (CoordinateRing.YClass W (C w)) = 0 := by
    rw [← RingHom.mem_ker,ev_kernel]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [CoordinateRing.YClass,map_sub,map_sub,sub_eq_zero] at hzero
  exact hzero.trans (ev_scalar _ w)

theorem subst_constant {z w : K} (hw : W.Nonsingular z w)
    (hz : PowerSeries.constantCoeff Z = z) (hy : PowerSeries.constantCoeff Y = w)
    (a : W.CoordinateRing) :
    PowerSeries.constantCoeff (substitution W Z Y h a) =
      ev (.some z w hw) (Point.some_ne_zero hw) a := by
  have he : PowerSeries.constantCoeff.comp (substitution W Z Y h) =
      ev (.some z w hw) (Point.some_ne_zero hw) := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro u
        change PowerSeries.constantCoeff (substitution W Z Y h (algebraMap K W.CoordinateRing u)) =
          ev (.some z w hw) (Point.some_ne_zero hw) (algebraMap K W.CoordinateRing u)
        rw [subst_scalar,PowerSeries.constantCoeff_C,ev_scalar]
      · have h₁ := subst_X h 0
        have h₂ := ev_X hw 0
        rw [CoordinateRing.XClass,map_zero,sub_zero,map_zero,sub_zero] at h₁
        rw [CoordinateRing.XClass,map_zero,sub_zero,sub_zero] at h₂
        exact (congrArg PowerSeries.constantCoeff h₁).trans (hz.trans h₂.symm)
    · rw [RingHom.comp_apply,substitution,AdjoinRoot.lift_root,hy,ev_Y_root]
  exact DFunLike.congr_fun he a

end Substitution

theorem injective_of_linear (e : W.CoordinateRing →+* PowerSeries K)
    (h : ∃ a, (e a).order = 1) : Function.Injective e := by
  let _ : Module.Finite (Polynomial K) W.CoordinateRing :=
    Module.Finite.of_basis (CoordinateRing.basis W)
  let _ : Algebra.IsIntegral (Polynomial K) W.CoordinateRing :=
    Algebra.IsIntegral.of_finite _ _
  let _ : Ring.DimensionLEOne W.CoordinateRing :=
    Ring.DimensionLEOne.of_isIntegral (Polynomial K) _
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hker
  have hm := (RingHom.ker_isPrime e).isMaximal hker
  let f := PowerSeries.constantCoeff.comp e
  have hle : RingHom.ker e ≤ RingHom.ker f := by
    intro a ha
    unfold f
    rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp ha,map_zero]
  have he := hm.eq_of_le (RingHom.ker_ne_top f) hle
  obtain ⟨a,ha⟩ := h
  have hv : a ∈ RingHom.ker f := by
    unfold f
    rw [RingHom.mem_ker,RingHom.comp_apply,← PowerSeries.order_ne_zero_iff_constCoeff_eq_zero,ha]
    exact one_ne_zero
  rw [← he,RingHom.mem_ker] at hv
  simp [hv] at ha

/-- Package the extension into the field of formal fractions. -/
def parameterOf (P : W.Point) (hp : P ≠ 0) (e : W.CoordinateRing →+* PowerSeries K)
    (he : ∀ a, PowerSeries.constantCoeff (e a) = ev P hp a) (hl : ∃ a, (e a).order = 1) :
    Parameter P hp where
  e := e
  constant := he
  linear := hl
  field := IsFractionRing.lift (g := (algebraMap (PowerSeries K)
    (FractionRing (PowerSeries K))).comp e)
      ((IsFractionRing.injective _ _).comp (injective_of_linear e hl))
  extend a := IsFractionRing.lift_algebraMap _ a

end BinaryCircle.Plane.Local

end
