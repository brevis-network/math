import BinaryCircle.WeightMaximal
import BinaryCircle.WeightGeometric

/-!
# The divisor map on the entire Weierstrass function field

Factor numerator and denominator into finite point ideals. Subtract
the resulting degree at the origin. Existence and uniqueness give
a canonical homomorphism on all nonzero rational functions, with
kernel the nonzero scalars.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine FreeAbelianGroup
open scoped nonZeroDivisors

variable {k : Type*} [Field k] {W : Affine k}

def finiteDiv (s : Multiset W.Point) : FreeAbelianGroup W.Point := (s.map of).sum

def fromRing (a : W.CoordinateRing) (ha : a ≠ 0) : W.FunctionFieldˣ :=
  Units.mk0 (algebraMap W.CoordinateRing W.FunctionField a)
    ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr ha)

theorem finite_product (s : Multiset W.Point) :
    ((product id (finiteDiv s)).toMul).val =
      ((s.map integral).prod : Ideal W.CoordinateRing) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [finiteDiv,Multiset.map_zero,Multiset.sum_zero,map_zero,
      Multiset.map_zero,Multiset.prod_zero,Ideal.one_eq_top]
    rfl
  | @cons x s ih =>
    rw [finiteDiv,Multiset.map_cons,Multiset.sum_cons,map_add, toMul_add, Units.val_mul,
      Multiset.map_cons,Multiset.prod_cons,FractionalIdeal.coeIdeal_mul]
    change (product id (of x)).toMul.val * (product id (finiteDiv s)).toMul.val = _
    rw [ih, product, lift_apply_of]
    exact congrArg (fun z : FractionalIdeal W.CoordinateRing⁰ W.FunctionField => z * ((s.map integral).prod : Ideal W.CoordinateRing)) (integral_coe x).symm

theorem finite_rep (a : W.CoordinateRing) (ha : a ≠ 0) (s : Multiset W.Point)
    (hs : Ideal.span {a} = (s.map integral).prod) :
    Represents id (finiteDiv s) (fromRing a ha) := by
  apply Units.ext
  rw [coe_toPrincipalIdeal,finite_product,← hs,FractionalIdeal.coeIdeal_span_singleton]
  rfl

theorem Represents.complete {f : W.FunctionFieldˣ} {Z : FreeAbelianGroup W.Point}
    (h : Represents id Z f) :
    Rep f (Z - deg₁ W.Point Z • of (0 : W.Point)) := by
  constructor
  · rw [Represents, h, map_sub, map_zsmul]
    have hz : product id (of (0 : W.Point)) = 0 := by rw [product,lift_apply_of]; rfl
    rw [hz,smul_zero,sub_zero]
  · rw [map_sub,map_zsmul,deg₁,lift_apply_of,smul_eq_mul,mul_one,sub_self]

theorem fraction (f : W.FunctionFieldˣ) :
    ∃ a b : W.CoordinateRing, ∃ (ha : a ≠ 0) (hb : b ≠ 0),
      fromRing a ha / fromRing b hb = f := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective W.CoordinateRing f.val
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_div] at he
    exact f.ne_zero he.symm
  refine ⟨a,b,ha,mem_nonZeroDivisors_iff_ne_zero.mp hb,Units.ext ?_⟩
  rw [Units.val_div_eq_div_val]
  exact he

variable [IsAlgClosed k] [W.IsElliptic]

theorem ring_rep (a : W.CoordinateRing) (ha : a ≠ 0) : ∃ Z, Rep (fromRing a ha) Z := by
  obtain ⟨s,_,hs⟩ := factor_ideal W (Ideal.span {a}) (mt Ideal.span_singleton_eq_bot.mp ha)
  exact ⟨_,(finite_rep a ha s hs).complete⟩

theorem rep_exists (f : W.FunctionFieldˣ) : ∃ Z, Rep f Z := by
  obtain ⟨a,b,ha,hb,rfl⟩ := fraction f
  obtain ⟨A,hA⟩ := ring_rep a ha
  obtain ⟨B,hB⟩ := ring_rep b hb
  rw [div_eq_mul_inv]
  exact ⟨_,hA.mul hB.inv⟩

def divisor (f : W.FunctionFieldˣ) : FreeAbelianGroup W.Point := (rep_exists f).choose

theorem rep_divisor (f : W.FunctionFieldˣ) : Rep f (divisor f) := (rep_exists f).choose_spec

variable [DecidableEq k]

theorem Rep.divisor_eq {f : W.FunctionFieldˣ} {Z : FreeAbelianGroup W.Point}
    (h : Rep f Z) : divisor f = Z := (rep_divisor f).unique h

theorem divisor_mul (f g : W.FunctionFieldˣ) : divisor (f*g) = divisor f + divisor g :=
  ((rep_divisor f).mul (rep_divisor g)).divisor_eq

theorem divisor_inv (f : W.FunctionFieldˣ) : divisor f⁻¹ = -divisor f :=
  (rep_divisor f).inv.divisor_eq

theorem divisor_div (f g : W.FunctionFieldˣ) : divisor (f/g) = divisor f - divisor g := by
  rw [div_eq_mul_inv,divisor_mul,divisor_inv,sub_eq_add_neg]

theorem divisor_one : divisor (1 : W.FunctionFieldˣ) = 0 := Rep.one.divisor_eq

theorem divisor_zero_iff (f : W.FunctionFieldˣ) :
    divisor f = 0 ↔ ∃ c, scalar W c = f := by
  constructor
  · intro h
    have he := (rep_divisor f).1
    rw [h,Represents,map_zero] at he
    exact (principal_one_iff _).mp he
  · rintro ⟨c,rfl⟩
    have h := (Represents.one (id : W.Point → W.Point)).scale c
    rw [mul_one] at h
    exact (show Rep (scalar W c) 0 from ⟨h,map_zero _⟩).divisor_eq

end BinaryCircle.Weight.Divisors.Weierstrass
