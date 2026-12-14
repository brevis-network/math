import BinaryCircle.WeightSource
import BinaryCircle.WeightGeometric

/-!
# The vertical line on a Weierstrass model

The divisor and the value of X−x(U) follow from mathlib's point
ideal factorization and from reduction modulo the point ideal at P.
The argument covers a repeated zero when U is a point of order two.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine FreeAbelianGroup

variable {k : Type*} [Field k] {W : Affine k}

def vertical (W : Affine k) (x : k) : W.FunctionFieldˣ :=
  Units.mk0 (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x))
    ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
      (CoordinateRing.XClass_ne_zero _))

theorem vertical_ideal {x y : k} (h : W.Nonsingular x y) :
    toPrincipalIdeal W.CoordinateRing W.FunctionField (vertical W x) =
      ideal (.some x y h) * ideal (-Point.some x y h) := by
  apply Units.ext
  rw [mul_comm,Units.val_mul, Point.neg_some, ideal, ideal, CoordinateRing.XYIdeal'_eq,
    CoordinateRing.XYIdeal'_eq, ← FractionalIdeal.coeIdeal_mul, CoordinateRing.XYIdeal_neg_mul h,
    CoordinateRing.XIdeal, FractionalIdeal.coeIdeal_span_singleton, coe_toPrincipalIdeal]
  rfl

theorem vertical_rep {x y : k} (h : W.Nonsingular x y) :
    Rep (vertical W x) (of (Point.some x y h) + of (-Point.some x y h) - 2 • of (0 : W.Point)) := by
  constructor
  · rw [Represents, vertical_ideal h, product, map_sub, map_add, map_nsmul,
      lift_apply_of, lift_apply_of, lift_apply_of, toMul_sub, toMul_add, toMul_nsmul]
    change _ = _ / (1 : Ideals W)^2
    rw [one_pow,div_one]
    rfl
  · rw [deg₁, map_sub, map_add, map_nsmul, lift_apply_of, lift_apply_of, lift_apply_of]
    decide

theorem vertical_action (σ : k ≃+* k) (hW : W.map σ.toRingHom = W) (x : k) :
    action σ hW (vertical W x) = vertical W (σ x) := by
  apply Units.ext
  change IsFractionRing.ringEquivOfRingEquiv (K := W.FunctionField) (L := W.FunctionField)
    (coefEquiv σ hW)
    (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x)) =
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W (σ x))
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, coefEquiv_X]

theorem At.ring_value {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {e : R →+* k} {f : Kˣ} {c : kˣ} {a : R}
    (h : At e f c) (hf : f.val = algebraMap R K a) : c.val = e a := by
  obtain ⟨x,b,hb,he,hx⟩ := h
  rw [hf,← map_mul] at he
  rw [IsFractionRing.injective R K he, map_mul] at hx
  exact mul_right_cancel₀ hb hx.symm

theorem vertical_eval {a b : k} (h : W.Nonsingular a b) {x : k} {c : kˣ}
    (he : At (ev (.some a b h) (Point.some_ne_zero h)) (vertical W x) c) :
    c.val = a-x :=
  (he.ring_value (a := CoordinateRing.XClass W x) rfl).trans (ev_X h x)

variable [DecidableEq k] {π : W.Point →+ W.Point}

theorem vertical_source {x y : k} (h : W.Nonsingular x y)
    (hu : π (π (π (π (.some x y h)))) = .some x y h) :
    Represents Subtype.val (pt π (.some x y h) + pt π (-Point.some x y h) - 2 • pt π 0)
      (vertical W x) := by
  rw [pt_of hu, pt_of (by simp only [map_neg,hu]), pt_of (by simp), Represents, vertical_ideal h,
    product, map_sub, map_add, map_nsmul, lift_apply_of, lift_apply_of, lift_apply_of,
    toMul_sub, toMul_add, toMul_nsmul]
  change _ = _ / (1 : Ideals W)^2
  rw [one_pow,div_one]
  rfl

variable (σ : k ≃+* k) (hW : W.map σ.toRingHom = W)
  (hπ : ∀ x y (h : W.Nonsingular x y), ∃ h' : W.Nonsingular (σ x) (σ y),
    π (.some x y h) = .some _ _ h')

include hπ in
theorem vertical_rational {x y : k} (h : W.Nonsingular x y)
    (hu : π (.some x y h) = -Point.some x y h) :
    ∃ f : rational π (action σ hW), rational.fn f = vertical W x ∧
      rational.divisor f = pt π (.some x y h) + pt π (-Point.some x y h) - 2 • pt π 0 := by
  have hx : σ x = x := by
    obtain ⟨h',he⟩ := hπ x y h
    rw [he,Point.neg_some,Point.some.injEq] at hu
    exact hu.1
  have hh : π (π (π (π (.some x y h)))) = .some x y h := by
    simp only [hu,map_neg,neg_neg]
  refine ⟨⟨(vertical W x,Multiplicative.ofAdd _),vertical_source h hh,?_,?_⟩,rfl,rfl⟩
  · change degree π (_ + _ - 2 • pt π 0) = 0
    rw [map_sub,map_add,map_nsmul,degree_origin,pt_of hh,
      pt_of (by simp only [map_neg,hh]),degree,lift_apply_of,lift_apply_of]
    decide
  · exact (vertical_action σ hW x).trans (congrArg (vertical W) hx)

include hπ in
theorem vertical_readout [CharP k 2] {J : Type*} [Field J] (e : J →+* k)
    {a b : k} (h : W.Nonsingular a b)
    (hP : π (π (π (π (.some a b h)))) ≠ .some a b h)
    (V : rational π (action σ hW) →* Jˣ)
    (hv : ∀ f, rational.emb e (V f) = rational.raw hP f)
    {x y : k} (ht : W.Nonsingular x y) (hu : π (.some x y ht) = -Point.some x y ht) :
    ∃ f, rational.divisor f = pt π (.some x y ht) + pt π (-Point.some x y ht) - 2 • pt π 0 ∧
      e (V f).val = a+x := by
  obtain ⟨f,hf,hd⟩ := vertical_rational σ hW hπ ht hu
  refine ⟨f,hd,?_⟩
  have he := rational.at_raw hP f
  rw [hf,← hv] at he
  exact (vertical_eval h he).trans (CharTwo.sub_eq_add _ _)

end BinaryCircle.Weight.Divisors.Weierstrass
