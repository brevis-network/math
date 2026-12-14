import BinaryCircle.WeightIdeals

/-!
# Uniqueness of the geometric divisor from its affine ideals

Every finite point ideal is maximal. Distinct points have distinct
ideals by injectivity of the map into the ideal class group. Clearing
negative exponents, primality shows that no nonzero coefficient away
from infinity can occur in a divisor with trivial ideal product.
Its degree then determines the order at the origin.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine FreeAbelianGroup
open scoped nonZeroDivisors

variable {k P : Type*} [Field k] [DecidableEq k] {W : Affine k}

def integral : W.Point → Ideal W.CoordinateRing
  | .zero => ⊤
  | .some x y _ => CoordinateRing.XYIdeal W x (Polynomial.C y)

omit [DecidableEq k] in
theorem integral_coe (x : W.Point) :
    FractionalIdeal.coeIdealHom W.CoordinateRing⁰ W.FunctionField (integral x) = (ideal x).val := by
  cases x <;> rfl

theorem integral_injective : Function.Injective (integral (W := W)) := by
  intro x y h
  have he : ideal x = ideal y := Units.ext (by rw [← integral_coe, ← integral_coe, h])
  apply Point.toClass_injective
  rw [← ideal_class, ← ideal_class, he]

omit [DecidableEq k] in
theorem integral_max {x : W.Point} (hx : x ≠ 0) : (integral x).IsMaximal := by
  cases x with
  | zero => exact (hx rfl).elim
  | some x y h =>
    apply Ideal.Quotient.maximal_of_isField
    exact (CoordinateRing.quotientXYIdealEquiv h.left).toMulEquiv.isField (Field.toIsField k)

theorem integral_le {x y : W.Point} (hx : x ≠ 0) (h : integral y ≤ integral x) : y = x := by
  by_cases hy : y = 0
  · subst y
    exact ((integral_max hx).ne_top (top_unique h)).elim
  · exact integral_injective ((integral_max hy).eq_of_le (integral_max hx).ne_top h)

omit [DecidableEq k] in
theorem product_expansion (p : P → W.Point) (Z : FreeAbelianGroup P) :
    (product p Z).toMul = ∏ x ∈ Z.support, ideal (p x) ^ (coeff x Z) := by
  conv_lhs => rw [Z.eq_sum_support_coeff_smul_of, map_sum, toMul_sum]
  apply Finset.prod_congr rfl
  intro x _
  rw [map_zsmul, product, lift_apply_of, toMul_zsmul]
  rfl

omit [DecidableEq k] in
theorem parts_equal (p : P → W.Point) (Z : FreeAbelianGroup P)
    (he : product p Z = 0) :
    (∏ x ∈ Z.support, integral (p x) ^ (coeff x Z).toNat) =
      ∏ x ∈ Z.support, integral (p x) ^ (-(coeff x Z)).toNat := by
  have hu : (∏ x ∈ Z.support, ideal (p x) ^ (coeff x Z).toNat) =
      ∏ x ∈ Z.support, ideal (p x) ^ (-(coeff x Z)).toNat := by
    rw [← div_eq_one, ← Finset.prod_div_distrib]
    refine Eq.trans ?_ (show (product p Z).toMul = 1 by rw [he]; rfl)
    rw [product_expansion]
    apply Finset.prod_congr rfl
    intro x _
    rw [← zpow_natCast, ← zpow_natCast, div_eq_mul_inv, ← zpow_sub, Int.toNat_sub_toNat_neg]
  have hv := congrArg Units.val hu
  rw [Units.coe_prod, Units.coe_prod] at hv
  apply FractionalIdeal.coeIdeal_inj (K := W.FunctionField) |>.mp
  change FractionalIdeal.coeIdealHom W.CoordinateRing⁰ W.FunctionField _ =
    FractionalIdeal.coeIdealHom W.CoordinateRing⁰ W.FunctionField _
  simp only [map_prod, map_pow, integral_coe]
  simpa only [Units.val_pow_eq_pow_val] using hv

theorem positive_impossible {p : P → W.Point} (hp : Function.Injective p)
    {Z : FreeAbelianGroup P} (he : product p Z = 0) {x : P} (hx : p x ≠ 0)
    (h : 0 < coeff x Z) : False := by
  have hm := integral_max hx
  have hi : (integral (p x)).IsPrime := hm.isPrime
  have hlo : (∏ y ∈ Z.support, integral (p y) ^ (coeff y Z).toNat) ≤ integral (p x) :=
    hi.prod_le.mpr ⟨x, (mem_support_iff _ _).mpr h.ne', Ideal.pow_le_self (by omega)⟩
  rw [parts_equal p Z he] at hlo
  obtain ⟨y, _, hy⟩ := hi.prod_le.mp hlo
  have hxy : y = x := hp (integral_le hx (Ideal.IsPrime.le_of_pow_le hy))
  rw [hxy, show (-coeff x Z).toNat = 0 by omega, pow_zero, Ideal.one_eq_top] at hy
  exact hm.ne_top (top_unique hy)

theorem order_zero {p : P → W.Point} (hp : Function.Injective p)
    {Z : FreeAbelianGroup P} (he : product p Z = 0) {x : P} (hx : p x ≠ 0) :
    coeff x Z = 0 := by
  rcases lt_trichotomy 0 (coeff x Z) with h|h|h
  · exact (positive_impossible hp he hx h).elim
  · exact h.symm
  · exact (positive_impossible hp (Z := -Z) (by rw [map_neg,he,neg_zero]) hx
      (by rw [map_neg]; exact neg_pos.mpr h)).elim

theorem trivial_divisor {p : P → W.Point} (hp : Function.Injective p)
    {Z : FreeAbelianGroup P} (he : product p Z = 0) (hd : deg₁ P Z = 0) : Z = 0 := by
  by_cases h : ∃ x, p x = 0
  · obtain ⟨x,hx⟩ := h
    have hs : ∀ y ∈ Z.support, y = x := by
      intro y hy
      apply hp
      rw [hx]
      by_contra h
      exact (mem_support_iff _ _).mp hy (order_zero hp he h)
    have e : Z = deg₁ P Z • of x := by
      conv_lhs => rw [Z.eq_sum_support_coeff_smul_of]
      conv_rhs => rw [Z.eq_sum_support_coeff_smul_of, map_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro y hy
      rw [map_zsmul, deg₁, lift_apply_of, smul_eq_mul, mul_one, hs y hy]
    rw [e, hd, zero_smul]
  · apply support_eq_empty.mp
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_support_iff _ _).mp hx (order_zero hp he (fun h' => h ⟨x,h'⟩))

theorem Represents.unique {p : P → W.Point} (hp : Function.Injective p)
    {X Y : FreeAbelianGroup P} {f : W.FunctionFieldˣ}
    (hx : Represents p X f) (hy : Represents p Y f)
    (dx : deg₁ P X = 0) (dy : deg₁ P Y = 0) : X = Y := by
  apply sub_eq_zero.mp
  apply trivial_divisor hp
  · rw [map_sub, sub_eq_zero]
    exact Additive.toMul.injective (hx.symm.trans hy)
  · rw [map_sub, dx, dy,sub_self]

end BinaryCircle.Weight.Divisors.Weierstrass
