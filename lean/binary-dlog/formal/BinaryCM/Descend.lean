import BinaryCM.GoodModelChange
import BinaryCM.DescendFinite

/-!
# A rational generator from a fixed horizontal coordinate

The ordinary normalization and the shear are combined in one admissible
change of variables. The shear sends the generator to ordinate zero,
and leaves the constant coefficient equal to the normalized discriminant.
-/

noncomputable section
namespace BinaryCM

open WeierstrassCurve

variable {K : Type*} [Field K] {m : ℕ} {a : K}

namespace Descend

/-- The inverse coordinates of a distinguished point, with its order. -/
private theorem transport [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) {x y u : K} (h : W.toAffine.Nonsingular x y)
    (ho : addOrderOf (Affine.Point.some _ _ h) = m)
    (hx : u * (C.u : K)^2 + C.r = x) (hy : u * C.s * (C.u : K)^2 + C.t = y) :
    ∃ hs : (C • W).toAffine.Nonsingular u 0,
      addOrderOf (Affine.Point.some _ _ hs) = m := by
  let e := Change.equiv W C
  obtain ⟨Q, hQ⟩ := e.surjective (.some x y h)
  have hord := (e.addOrderOf_eq Q).symm.trans ((congrArg addOrderOf hQ).trans ho)
  cases Q with
  | zero => exact (Affine.Point.some_ne_zero h (hQ.symm.trans (map_zero e))).elim
  | some z v hs =>
    have hz : z * (C.u : K)^2 + C.r = x := congrArg xcoord hQ
    have hv : v * (C.u : K)^3 + (z * C.s * (C.u : K)^2 + C.t) = y := congrArg ycoord hQ
    have hzu : z = u :=
      mul_right_cancel₀ (pow_ne_zero _ C.u.ne_zero) (add_right_cancel (hz.trans hx.symm))
    subst z
    rw [hy, add_eq_right] at hv
    have hv0 := (mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ C.u.ne_zero)
    subst v
    exact ⟨hs, hord⟩

private def change (ha : a ≠ 0) (s : K) : VariableChange K :=
  ⟨Units.mk0 a ha, 1/a, s, 1/a^3⟩

variable [CharP K 2]

private theorem normal (ha : a ≠ 0) (s : K) :
    (change ha s • model a).IsCharTwoJNeZeroNF := by
  have h3 : (3 : K) = 1 := by
    linear_combination CharTwo.two_eq_zero (R := K)
  constructor
  · simp [change, variableChange_a₁, model, CharTwo.two_eq_zero, ha]
  · simp [change, variableChange_a₃, model, CharTwo.two_eq_zero, ha,
      CharTwo.add_self_eq_zero]
  · simp only [change, variableChange_a₄, model, CharTwo.two_eq_zero, h3]
    field_simp
    ring_nf
    simp [CharTwo.two_eq_zero]

private theorem discr (a : K) : (model a).Δ = a^3 + 1 := by
  rw [Δ_of_char_two, b₈_of_char_two]
  simp [model, add_comm]

private theorem constant (ha : a ≠ 0) (s : K) :
    (change ha s • model a).a₆ = (a^3 + 1) / a^12 := by
  have := normal ha s
  rw [← Δ_of_isCharTwoJNeZeroNF_of_char_two, variableChange_Δ, discr,
    Units.val_inv_eq_inv_val, inv_pow, div_eq_inv_mul]
  rfl

/-- A vanishing shifted horizontal coordinate would make the point
equal to its own negative. -/
private theorem shifted_ne [DecidableEq K] (ha : a ≠ 0) {x y : K}
    (h : (model a).toAffine.Nonsingular x y)
    (ho : 2 < addOrderOf (Affine.Point.some _ _ h)) : (x + 1/a) / a^2 ≠ 0 := by
  refine div_ne_zero ?_ (pow_ne_zero _ ha)
  intro hx
  rw [CharTwo.add_eq_zero] at hx
  have hy : y = (model a).toAffine.negY x y := by
    simp [Affine.negY, toAffine, model, hx, ha, CharTwo.neg_eq, CharTwo.sub_eq_add,
      add_assoc, CharTwo.add_self_eq_zero]
  have hz : (2 : ℕ) • Affine.Point.some _ _ h = 0 := by
    rw [two_nsmul, Affine.Point.add_self_of_Y_eq hy]
  exact ho.not_ge (Nat.le_of_dvd (by decide) (addOrderOf_dvd_of_nsmul_eq_zero hz))

end Descend

open Descend

/-- Descend a generator from the algebraically closed residue field
to any binary finite field of the specified cardinality. -/
theorem descend {k : Type*} [Field k] [Fintype k] [DecidableEq k] [CharP k 2]
    [DecidableEq K] [CharP K 2] [IsAlgClosed K]
    (hm : Nat.card k < m) (ha : a ≠ 0) (ha3 : a^3 ≠ 1)
    (P : (model a).toAffine.Point) (hP : addOrderOf P = m)
    (hB : ((a^3 + 1) / a^12) ^ Nat.card k = (a^3 + 1) / a^12)
    (hU : ((xcoord P + 1/a) / a^2) ^ Nat.card k = (xcoord P + 1/a) / a^2) :
    BinarySecant.PointAt k m m := by
  have hq : 1 < Nat.card k := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have he : (model a).IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, discr, Ne, CharTwo.add_eq_zero]
    exact ha3
  cases P with
  | zero =>
    change addOrderOf (0 : (model a).toAffine.Point) = m at hP
    rw [addOrderOf_zero] at hP
    omega
  | some x y h =>
    let u := (x + 1/a) / a^2
    have hu : u ≠ 0 := shifted_ne ha h (by rw [hP]; omega)
    let s := (y + 1/a^3) / (u * a^2)
    have hn := normal ha s
    have hx : u * a^2 + 1/a = x := by
      unfold u
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 ha), add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    have hy : u * s * a^2 + 1/a^3 = y := by
      unfold s
      rw [mul_comm u, mul_assoc,
        div_mul_cancel₀ _ (mul_ne_zero hu (pow_ne_zero _ ha)), add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    obtain ⟨hs, ho⟩ := transport (model a) (change ha s) h hP hx hy
    exact of_normal hm (change ha s • model a) u hu (by rw [constant]; exact hB) hU hs ho

end BinaryCM
