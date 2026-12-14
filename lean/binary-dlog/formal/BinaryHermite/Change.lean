import BinaryHecke.TraceModel

/-!
# Additivity of a Weierstrass change of variables without shear

The change used to put an ordinary binary curve into normal form has
no shear. For such a change, slopes scale by u, including tangent
slopes. The secant and tangent formulas therefore give a group
isomorphism on the rational points, preserving the order of each point.
-/

namespace BinaryHermite.Change

open WeierstrassCurve BinaryHecke.Model

variable {k : Type*} [Field k] (W : WeierstrassCurve k) (V : VariableChange k)
  (hs : V.s = 0)

private def X (V : VariableChange k) (x : k) := x*(V.u:k)^2+V.r
private def Y (V : VariableChange k) (y : k) := y*(V.u:k)^3+V.t

private theorem X_inj : Function.Injective (X V) :=
  fun _ _ he => mul_right_cancel₀ (pow_ne_zero _ V.u.ne_zero) (add_right_cancel he)

private theorem Y_inj : Function.Injective (Y V) :=
  fun _ _ he => mul_right_cancel₀ (pow_ne_zero _ V.u.ne_zero) (add_right_cancel he)

include hs

private theorem neg_y (x y : k) :
    W.toAffine.negY (X V x) (Y V y) = Y V ((V • W).toAffine.negY x y) := by
  simp only [X,Y,Affine.negY,toAffine,variableChange_a₁,variableChange_a₃,hs,
    Units.val_inv_eq_inv_val]
  have hu := V.u.ne_zero
  field_simp
  ring

private theorem add_x (x z l : k) :
    W.toAffine.addX (X V x) (X V z) (V.u*l) = X V ((V • W).toAffine.addX x z l) := by
  simp only [X,Affine.addX,toAffine,variableChange_a₁,variableChange_a₂,hs,
    Units.val_inv_eq_inv_val]
  have hu := V.u.ne_zero
  field_simp
  ring

private theorem add_y (x z y l : k) :
    W.toAffine.addY (X V x) (X V z) (Y V y) (V.u*l) =
      Y V ((V • W).toAffine.addY x z y l) := by
  rw [Affine.addY,Affine.negAddY,add_x W V hs]
  have hl :
      V.u*l*(X V ((V • W).toAffine.addX x z l) - X V x) + Y V y =
        Y V ((V • W).toAffine.negAddY x z y l) := by
    unfold X Y Affine.negAddY
    ring
  rw [hl,neg_y W V hs]
  rfl

private theorem tangent_num (x y : k) :
    3*(X V x)^2 + 2*W.a₂*X V x + W.a₄ - W.a₁*Y V y =
      (V.u:k)^4 * (3*x^2 + 2*(V • W).a₂*x + (V • W).a₄ - (V • W).a₁*y) := by
  simp only [X,Y,variableChange_a₁,variableChange_a₂,variableChange_a₄,hs,
    Units.val_inv_eq_inv_val]
  have hu := V.u.ne_zero
  field_simp
  ring

variable [DecidableEq k]

private theorem slope (x z y w : k)
    (hne : ¬(x = z ∧ y = (V • W).toAffine.negY z w)) :
    W.toAffine.slope (X V x) (X V z) (Y V y) (Y V w) =
      V.u * (V • W).toAffine.slope x z y w := by
  have hu := V.u.ne_zero
  by_cases h : x = z
  · have hy : y ≠ (V • W).toAffine.negY z w := fun he => hne ⟨h,he⟩
    have hy' : Y V y ≠ W.toAffine.negY (X V z) (Y V w) := by
      rw [neg_y W V hs]
      exact (Y_inj V).ne hy
    rw [Affine.slope_of_Y_ne (congrArg (X V) h) hy',Affine.slope_of_Y_ne h hy,
      neg_y W V hs]
    have hnum := tangent_num W V hs x y
    change 3*(X V x)^2 + 2*W.toAffine.a₂*X V x + W.toAffine.a₄ - W.toAffine.a₁*Y V y =
      (V.u:k)^4 * (3*x^2 + 2*(V • W).toAffine.a₂*x + (V • W).toAffine.a₄ -
        (V • W).toAffine.a₁*y) at hnum
    rw [hnum]
    simp only [Y,add_sub_add_right_eq_sub,← sub_mul]
    rw [mul_comm (_ - _) ((V.u:k)^3),show (V.u:k)^4 = (V.u:k)^3*V.u from pow_succ _ 3,
      mul_assoc ((V.u:k)^3),mul_div_mul_left _ _ (pow_ne_zero _ hu),mul_div_assoc]
  rw [Affine.slope_of_X_ne ((X_inj V).ne h),Affine.slope_of_X_ne h]
  simp only [X,Y,add_sub_add_right_eq_sub,← sub_mul]
  rw [mul_comm (_ - _) ((V.u:k)^2),mul_comm (_ - _) ((V.u:k)^3),pow_succ _ 2,
    mul_assoc ((V.u:k)^2),mul_div_mul_left _ _ (pow_ne_zero _ hu),mul_div_assoc]

variable [W.IsElliptic]

omit [DecidableEq k] in
private theorem some (x y : k) (h : (V • W).toAffine.Nonsingular x y) :
    changePointEquiv W V hs (.some x y h) = .some (X V x) (Y V y)
      (Affine.equation_iff_nonsingular.mp ((change_equation W V hs x y).mp h.1)) := rfl

private theorem add (P Q : (V • W).toAffine.Point) :
    changePointEquiv W V hs (P + Q) = changePointEquiv W V hs P + changePointEquiv W V hs Q := by
  cases P with
  | zero => rfl
  | some x y h₁ =>
    cases Q with
    | zero => rfl
    | some z w h₂ =>
      by_cases he : x = z ∧ y = (V • W).toAffine.negY z w
      · have hy : Y V y = W.toAffine.negY (X V z) (Y V w) := by rw [neg_y W V hs,he.2]
        rw [Affine.Point.add_of_Y_eq he.1 he.2,some,some,
          Affine.Point.add_of_Y_eq (congrArg (X V) he.1) hy]
        rfl
      have he' : ¬(X V x = X V z ∧ Y V y = W.toAffine.negY (X V z) (Y V w)) := by
        rw [neg_y W V hs]
        exact fun h => he ⟨X_inj V h.1,Y_inj V h.2⟩
      rw [Affine.Point.add_some he,some,some,some,Affine.Point.add_some he',
        Affine.Point.some.injEq]
      rw [slope W V hs x z y w he,add_x W V hs,add_y W V hs]
      exact ⟨rfl,rfl⟩

/-- Additive equivalence on rational points, valid in every characteristic. -/
def equiv : (V • W).toAffine.Point ≃+ W.toAffine.Point where
  toEquiv := changePointEquiv W V hs
  map_add' := add W V hs

end BinaryHermite.Change
