import BinaryCircle.WeightPrincipal
import BinaryCircle.JetFunctions

/-!
# Evaluating the function field at a nonconstant point

A point in an extension field which does not come from the
algebraically closed ground field gives an injection of the coordinate
ring. A nonzero kernel would contain one of the finite point ideals.
This permits evaluation of all fractions at the generic point and
at any translate of that point.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass.Generic

open WeierstrassCurve WeierstrassCurve.Affine BinaryCircle.Plane.Local Polynomial
open scoped Polynomial.Bivariate

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {W : Affine K}

theorem coeff_alg (W : Affine K) (a : K) :
    coefficient W a = algebraMap K W.FunctionField a :=
  (IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField a).symm

theorem field_equation (W : Affine K) :
    fieldY W ^2 + (coefficient W W.a₁ * fieldX W + coefficient W W.a₃) * fieldY W =
      fieldX W ^3 + coefficient W W.a₂ * fieldX W ^2 + coefficient W W.a₄ * fieldX W +
        coefficient W W.a₆ := by
  have h : CoordinateRing.mk W W.polynomial = 0 := AdjoinRoot.mk_self
  have hh := congrArg (algebraMap W.CoordinateRing W.FunctionField) h
  simp only [Affine.polynomial, map_sub, map_add, map_mul, map_pow, map_zero] at hh
  simp only [fieldX,fieldY,CoordinateRing.XClass,CoordinateRing.YClass,map_zero,sub_zero]
  exact sub_eq_zero.mp hh

theorem nonconstant (W : Affine K) (a : K) : fieldX W ≠ coefficient W a := by
  intro he
  apply CoordinateRing.XClass_ne_zero (W' := W) a
  apply IsFractionRing.injective W.CoordinateRing W.FunctionField
  rw [map_zero]
  have hx : CoordinateRing.XClass W a = CoordinateRing.XClass W 0 -
      algebraMap K W.CoordinateRing a := by
    change _ = _ - CoordinateRing.mk W (C (C a))
    simp only [CoordinateRing.XClass,map_sub,map_zero,sub_zero]
  rw [hx,map_sub]
  exact sub_eq_zero.mpr he

omit [Algebra K L] in
theorem field_ext {φ ψ : W.FunctionField →+* L}
    (hc : ∀ a, φ (coefficient W a) = ψ (coefficient W a))
    (hx : φ (fieldX W) = ψ (fieldX W))
    (hy : φ (fieldY W) = ψ (fieldY W)) : φ = ψ := by
  apply IsFractionRing.ringHom_ext (A := W.CoordinateRing)
  have he : φ.comp (algebraMap W.CoordinateRing W.FunctionField) =
      ψ.comp (algebraMap W.CoordinateRing W.FunctionField) := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · exact hc
      · simp only [fieldX,CoordinateRing.XClass,map_zero,sub_zero] at hx
        exact hx
    · simp only [fieldY,CoordinateRing.YClass,map_zero,sub_zero] at hy
      exact hy
  exact DFunLike.congr_fun he

variable (W) (u v : L)
  (h : v^2 + (algebraMap K L W.a₁*u + algebraMap K L W.a₃)*v =
    u^3 + algebraMap K L W.a₂*u^2 + algebraMap K L W.a₄*u + algebraMap K L W.a₆)

def substitute : W.CoordinateRing →+* L :=
  AdjoinRoot.lift (eval₂RingHom (algebraMap K L) u) v (by
    simp only [Affine.polynomial,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,
      coe_eval₂RingHom,sub_eq_zero,h])

theorem subs_X (a : K) :
    substitute W u v h (CoordinateRing.XClass W a) = u - algebraMap K L a := by
  rw [substitute,CoordinateRing.XClass,CoordinateRing.mk,AdjoinRoot.lift_mk,eval₂_C,
    coe_eval₂RingHom,eval₂_sub,eval₂_X,eval₂_C]

theorem subs_Y (a : K) :
    substitute W u v h (CoordinateRing.YClass W (C a)) = v - algebraMap K L a := by
  rw [substitute,CoordinateRing.YClass,CoordinateRing.mk,AdjoinRoot.lift_mk,eval₂_sub,
    eval₂_X,eval₂_C,coe_eval₂RingHom,eval₂_C]

theorem subs_scalar (a : K) :
    substitute W u v h (algebraMap K W.CoordinateRing a) = algebraMap K L a := by
  change substitute W u v h (AdjoinRoot.of W.polynomial (C a)) = _
  rw [substitute,AdjoinRoot.lift_of,coe_eval₂RingHom,eval₂_C]

variable [IsAlgClosed K] [W.IsElliptic]
  (hn : ∀ x y : K, W.Nonsingular x y → u = algebraMap K L x → v = algebraMap K L y → False)

include hn in
theorem subs_injective : Function.Injective (substitute W u v h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra ha'
  obtain ⟨s,hs,he⟩ := factor_ideal W (Ideal.span {a}) (mt Ideal.span_singleton_eq_bot.mp ha')
  have hlo : Ideal.span {a} ≤ RingHom.ker (substitute W u v h) :=
    Ideal.span_singleton_le_iff_mem _ |>.mpr ha
  rw [he,(RingHom.ker_isPrime _).multiset_prod_le] at hlo
  obtain ⟨_,hm,hI⟩ := hlo
  obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hm
  cases P with
  | zero => exact hs hP
  | some x y hx =>
    have he₁ : substitute W u v h (CoordinateRing.XClass W x) = 0 :=
      hI (Ideal.subset_span (Set.mem_insert _ _))
    have he₂ : substitute W u v h (CoordinateRing.YClass W (C y)) = 0 :=
      hI (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [subs_X] at he₁
    rw [subs_Y] at he₂
    exact hn x y hx (sub_eq_zero.mp he₁) (sub_eq_zero.mp he₂)

def field : W.FunctionField →+* L := IsFractionRing.lift (subs_injective W u v h hn)

theorem on_ring (a : W.CoordinateRing) :
    field W u v h hn (algebraMap W.CoordinateRing W.FunctionField a) = substitute W u v h a :=
  IsFractionRing.lift_algebraMap _ _

theorem on_X : field W u v h hn (fieldX W) = u := by
  rw [fieldX,on_ring,subs_X,map_zero,sub_zero]

theorem on_Y : field W u v h hn (fieldY W) = v := by
  rw [fieldY,on_ring,subs_Y,map_zero,sub_zero]

theorem on_constant (a : K) : field W u v h hn (coefficient W a) = algebraMap K L a := by
  rw [coefficient,RingHom.comp_apply,on_ring,subs_scalar]

end BinaryCircle.Weight.Divisors.Weierstrass.Generic
