import BinaryHecke.Model

/-!
# Multiplication on the abscissae

The two formulas needed for the binary recurrence follow from the
secant and tangent formulas on the ordinary curve.
-/

namespace BinaryHecke.Model

open WeierstrassCurve
open scoped WeierstrassCurve.Affine

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A C : k}

theorem x_eq_zero_iff (P : Point K A C) : x P = 0 ↔ 2 • P = 0 := by
  rw [two_nsmul,add_eq_zero_iff_eq_neg]
  cases P with
  | zero => exact iff_of_true rfl rfl
  | some z w h =>
    rw [Affine.Point.neg_some,Affine.Point.some.injEq]
    have he : ((curve A C)⁄K).negY z w = w + z := y_neg (.some z w h : Point K A C)
    rw [he]
    simp [x]

/-- Differential addition, valid away from coincident abscissae. -/
theorem sum_diff (P Q : Point K A C) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hne : x P + x Q ≠ 0) :
    x (P+Q) + x (P-Q) = x P * x Q / (x P + x Q)^2 := by
  have h := (secant _ _ hp (neg_ne_zero.mpr hq) (by rw [x_neg]; exact hne)).2
  rw [x_neg,y_neg] at h
  rw [sub_eq_add_neg,(secant _ _ hp hq hne).2,h]
  field_simp
  grind

omit [DecidableEq K] in
private theorem tangent {z w a c : K} (hz : z ≠ 0) (hw : Kloosterman.eqn a c z w) :
    ((z^2+w)/z)^2 + (z^2+w)/z + a = (z+c/z)^2 := by
  unfold Kloosterman.eqn at hw
  rw [div_pow,CharTwo.add_sq,CharTwo.add_sq]
  field_simp
  grind

/-- The duplication map follows from the tangent at the given point. -/
theorem double (P : Point K A C) (hp : P ≠ 0) (hx : x P ≠ 0) :
    x (2 • P) = (x P + algebraMap k K C / x P)^2 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some z w h =>
    change z ≠ 0 at hx
    let W := (curve A C)⁄K
    have he : W.negY z w = w + z := y_neg (.some z w h : Point K A C)
    have hy : w ≠ W.negY z w := by rw [he]; simpa using hx
    have h3 : (3 : K) = 1 := by
      rw [show (3 : K) = 2+1 by norm_num,CharTwo.two_eq_zero,zero_add]
    have hs : W.slope z z w w = (z^2+w)/z := by
      rw [Affine.slope_of_Y_ne rfl hy,he,h3,CharTwo.two_eq_zero (R:=K),
        CharTwo.sub_eq_add,CharTwo.sub_eq_add,CharTwo.add_cancel_left]
      simp [W,curve,baseChange,map]
    rw [two_nsmul,Affine.Point.add_self_of_Y_ne hy]
    change W.addX z z (W.slope z z w w) = (z + algebraMap k K C / z)^2
    rw [hs,Affine.addX,CharTwo.sub_eq_add,CharTwo.sub_eq_add,CharTwo.sub_eq_add,
      CharTwo.add_cancel_right]
    have h1 : W.a₁ = 1 := map_one (algebraMap k K)
    rw [h1,one_mul]
    exact tangent hx ((equation_ext A C z w).mp h.1)

end BinaryHecke.Model
