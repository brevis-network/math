import BinaryCircle.WeightIdeals

/-!
# Frobenius on point ideals and on the function field

The coefficient automorphism fixes the Weierstrass equation and
the indeterminates. It sends the point ideal at U to the point ideal
at πU. This verifies all the action assumptions of fixed_generator.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine FreeAbelianGroup
open scoped nonZeroDivisors Polynomial.Bivariate
open Polynomial

variable {k : Type*} [Field k] {W : Affine k}
  (σ : k ≃+* k) (hW : W.map σ.toRingHom = W)

def coefMap : W.CoordinateRing →+* W.CoordinateRing :=
  AdjoinRoot.lift ((AdjoinRoot.of W.polynomial).comp (mapRingHom σ.toRingHom))
    (AdjoinRoot.root W.polynomial)
    (by rw [← eval₂_map, ← Affine.map_polynomial, hW, AdjoinRoot.eval₂_root])

theorem coefMap_mk (f : k[X][Y]) :
    coefMap σ hW (CoordinateRing.mk W f) = CoordinateRing.mk W (f.map (mapRingHom σ.toRingHom)) := by
  rw [coefMap, AdjoinRoot.lift_mk, ← eval₂_map]
  exact AdjoinRoot.aeval_eq _

theorem coefMap_smul (p : k[X]) (x : W.CoordinateRing) :
    coefMap σ hW (p • x) = p.map σ.toRingHom • coefMap σ hW x := by
  rw [CoordinateRing.smul, map_mul, coefMap_mk, map_C, CoordinateRing.smul]
  rfl

theorem coefMap_bijective : Function.Bijective (coefMap σ hW) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨p,a,rfl⟩ := CoordinateRing.exists_smul_basis_eq x
    simp only [map_add, coefMap_smul, map_one, coefMap_mk, map_X] at hx
    obtain ⟨hp,ha⟩ := CoordinateRing.smul_basis_eq_zero hx
    rw [Polynomial.map_eq_zero_iff σ.injective] at hp ha
    rw [hp, ha, zero_smul, zero_smul, add_zero]
  · intro x
    obtain ⟨p,a,rfl⟩ := CoordinateRing.exists_smul_basis_eq x
    refine ⟨p.map σ.symm.toRingHom • 1 + a.map σ.symm.toRingHom • CoordinateRing.mk W Y,?_⟩
    simp only [map_add, coefMap_smul, map_one, coefMap_mk, map_X, Polynomial.map_map]
    have hi : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id k :=
      RingHom.ext (fun x => σ.apply_symm_apply x)
    rw [hi, Polynomial.map_id, Polynomial.map_id]

def coefEquiv : W.CoordinateRing ≃+* W.CoordinateRing :=
  RingEquiv.ofBijective _ (coefMap_bijective σ hW)

theorem coefEquiv_apply (x : W.CoordinateRing) : coefEquiv σ hW x = coefMap σ hW x := rfl

theorem coefEquiv_X (x : k) :
    coefEquiv σ hW (CoordinateRing.XClass W x) = CoordinateRing.XClass W (σ x) := by
  rw [coefEquiv_apply]
  rw [CoordinateRing.XClass, coefMap_mk, map_C, coe_mapRingHom, Polynomial.map_sub, map_X, map_C]
  rfl

theorem coefEquiv_Y (y : k) :
    coefEquiv σ hW (CoordinateRing.YClass W (C y)) = CoordinateRing.YClass W (C (σ y)) := by
  rw [coefEquiv_apply]
  rw [CoordinateRing.YClass, coefMap_mk, Polynomial.map_sub, map_X, map_C, coe_mapRingHom, map_C]
  rfl

theorem coefEquiv_scalar (c : k) :
    coefEquiv σ hW (algebraMap k W.CoordinateRing c) = algebraMap k W.CoordinateRing (σ c) := by
  rw [coefEquiv_apply]
  rw [IsScalarTower.algebraMap_apply k k[X] W.CoordinateRing,
    IsScalarTower.algebraMap_apply k k[X] W.CoordinateRing,
    Polynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, coefMap_smul, map_C, map_one]
  exact (Algebra.algebraMap_eq_smul_one _).symm


def action : W.FunctionFieldˣ →* W.FunctionFieldˣ :=
  Units.map (IsFractionRing.ringEquivOfRingEquiv (K := W.FunctionField) (L := W.FunctionField)
    (coefEquiv σ hW)).toRingHom

def idealAction : Ideals W →* Ideals W :=
  Units.map (FractionalIdeal.ringEquivOfRingEquiv W.FunctionField W.FunctionField
    (coefEquiv σ hW)).toRingHom

theorem action_constant (c : kˣ) :
    action σ hW (scalar W c) = scalar W (Units.map σ.toRingHom c) := by
  apply Units.ext
  change IsFractionRing.ringEquivOfRingEquiv (K := W.FunctionField) (L := W.FunctionField)
    (coefEquiv σ hW)
    (algebraMap W.CoordinateRing W.FunctionField (algebraMap k W.CoordinateRing c.val)) =
      algebraMap W.CoordinateRing W.FunctionField (algebraMap k W.CoordinateRing (σ c.val))
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, coefEquiv_scalar]

theorem action_generator (f : W.FunctionFieldˣ) :
    idealAction σ hW (toPrincipalIdeal W.CoordinateRing W.FunctionField f) =
      toPrincipalIdeal W.CoordinateRing W.FunctionField (action σ hW f) := by
  apply Units.ext
  rw [coe_toPrincipalIdeal]
  change FractionalIdeal.ringEquivOfRingEquiv W.FunctionField W.FunctionField (coefEquiv σ hW)
    (toPrincipalIdeal W.CoordinateRing W.FunctionField f).val = _
  rw [coe_toPrincipalIdeal, FractionalIdeal.ringEquivOfRingEquiv_spanSingleton]
  rfl

theorem action_finite {x y : k} (h : W.Nonsingular x y)
    (h' : W.Nonsingular (σ x) (σ y)) :
    idealAction σ hW (ideal (.some x y h)) = ideal (.some _ _ h') := by
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv W.FunctionField W.FunctionField (coefEquiv σ hW)
    (CoordinateRing.XYIdeal' h).val = (CoordinateRing.XYIdeal' h').val
  rw [CoordinateRing.XYIdeal'_eq, CoordinateRing.XYIdeal'_eq,
    CoordinateRing.XYIdeal, CoordinateRing.XYIdeal,
    Ideal.span_insert, Ideal.span_insert,
    FractionalIdeal.coeIdeal_sup, FractionalIdeal.coeIdeal_sup, map_add]
  simp only [FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.ringEquivOfRingEquiv_spanSingleton,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, coefEquiv_X, coefEquiv_Y]


variable [DecidableEq k] {π : W.Point →+ W.Point} {q : ℕ}
  (hσ : ∀ x : k, σ x = x^q)
  (hπ : ∀ x y (h : W.Nonsingular x y), ∃ h' : W.Nonsingular (σ x) (σ y),
    π (.some x y h) = .some _ _ h')

include hπ in
theorem action_point (U : W.Point) :
    idealAction σ hW (ideal U) = ideal (π U) := by
  cases U with
  | zero =>
    rw [← Point.zero_def, map_zero]
    exact map_one _
  | some x y h =>
    obtain ⟨h',he⟩ := hπ x y h
    rw [he]
    exact action_finite σ hW h h'

omit [DecidableEq k] in
include hσ in
theorem action_pow (c : kˣ) : action σ hW (scalar W c) = scalar W (c^q) := by
  rw [action_constant]
  apply congrArg (scalar W)
  exact Units.ext (hσ c.val)

include hπ in
theorem action_rep {Z : FreeAbelianGroup W.Point} {f : W.FunctionFieldˣ}
    (he : Represents id Z f) : Represents id (conjugate π Z) (action σ hW f) := by
  have hm : (idealAction σ hW).toAdditive.comp (product (id : W.Point → W.Point)) =
      (product id).comp (conjugate π) := by
    apply lift_ext
    intro x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, product, conjugate, map_of_apply,
      lift_apply_of, lift_apply_of]
    exact action_point σ hW hπ x
  rw [Represents, ← action_generator, he]
  exact DFunLike.congr_fun hm Z

include hπ hσ in
theorem principal_frobenius [IsAlgClosed k] (hq : 1 < q) (Z : Div π) (hr : fr π Z = Z)
    (hc : cls π Z = 0) :
    ∃ f : W.FunctionFieldˣ, Represents Subtype.val Z f ∧ action σ hW f = f :=
  fixed_generator (action σ hW) (action_pow σ hW hσ) (idealAction σ hW)
    (action_generator σ hW) (action_point σ hW hπ) hq Z hr hc

end BinaryCircle.Weight.Divisors.Weierstrass
