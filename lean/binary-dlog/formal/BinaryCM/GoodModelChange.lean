import BinaryCM.Base

/-!
# The point group under an admissible change of Weierstrass coordinates

The shear term adds a constant to the slope of each nonvertical line.
We check this for tangents as well as secants, so the induced equivalence
preserves the whole group law, including doubling.
-/

noncomputable section
namespace BinaryCM.Change

open WeierstrassCurve

variable {k : Type*} [Field k] (W : WeierstrassCurve k) (V : VariableChange k)

private def X (V : VariableChange k) (x : k) := x * (V.u : k)^2 + V.r
private def Y (V : VariableChange k) (x y : k) :=
  y * (V.u : k)^3 + (x * V.s * (V.u : k)^2 + V.t)

private lemma equation (x y : k) :
    (V • W).toAffine.Equation x y ↔ W.toAffine.Equation (X V x) (Y V x y) := by
  rw [Affine.equation_iff_variableChange x y,
    Affine.equation_iff_variableChange (X V x) (Y V x y),
    Affine.equation_zero, Affine.equation_zero]
  change (VariableChange.mk 1 x 0 y • (V • W)).a₆ = 0 ↔
    (VariableChange.mk 1 (X V x) 0 (Y V x y) • W).a₆ = 0
  rw [← mul_smul, variableChange_a₆, variableChange_a₆, VariableChange.mul_def]
  simp [X, Y, add_assoc]

private def pointEquiv [W.IsElliptic] : (V • W).toAffine.Point ≃ W.toAffine.Point := by
  let e := Equiv.prodShear
    ((Equiv.mulRight₀ ((V.u : k)^2) (pow_ne_zero _ V.u.ne_zero)).trans (Equiv.addRight V.r))
    (fun x : k => (Equiv.mulRight₀ ((V.u : k)^3) (pow_ne_zero _ V.u.ne_zero)).trans
      (Equiv.addRight (x * V.s * (V.u : k)^2 + V.t)))
  let h : {p : k × k // (V • W).toAffine.Equation p.1 p.2} ≃
      {p : k × k // W.toAffine.Equation p.1 p.2} :=
    Equiv.subtypeEquiv e fun p => equation W V p.1 p.2
  exact (V • W).toAffine.pointEquiv.trans
    ((Equiv.optionCongr h).trans W.toAffine.pointEquiv.symm)

private lemma X_inj : Function.Injective (X V) :=
  fun _ _ he => mul_right_cancel₀ (pow_ne_zero _ V.u.ne_zero) (add_right_cancel he)

private lemma Y_inj (x : k) : Function.Injective (Y V x) :=
  fun _ _ he => mul_right_cancel₀ (pow_ne_zero _ V.u.ne_zero) (add_right_cancel he)

private lemma neg_y (x y : k) :
    W.toAffine.negY (X V x) (Y V x y) = Y V x ((V • W).toAffine.negY x y) := by
  simp only [X, Y, Affine.negY, toAffine, variableChange_a₁, variableChange_a₃,
    Units.val_inv_eq_inv_val]
  have hu := V.u.ne_zero
  field_simp
  ring

private lemma add_x (x z l : k) :
    W.toAffine.addX (X V x) (X V z) (V.u * l + V.s) =
      X V ((V • W).toAffine.addX x z l) := by
  simp only [X, Affine.addX, toAffine, variableChange_a₁, variableChange_a₂,
    Units.val_inv_eq_inv_val]
  have hu := V.u.ne_zero
  field_simp
  ring

private lemma add_y (x z y l : k) :
    W.toAffine.addY (X V x) (X V z) (Y V x y) (V.u * l + V.s) =
      Y V ((V • W).toAffine.addX x z l) ((V • W).toAffine.addY x z y l) := by
  rw [Affine.addY, Affine.negAddY, add_x W V]
  have hl :
      (V.u * l + V.s) * (X V ((V • W).toAffine.addX x z l) - X V x) + Y V x y =
        Y V ((V • W).toAffine.addX x z l) ((V • W).toAffine.negAddY x z y l) := by
    unfold X Y Affine.negAddY
    ring
  rw [hl, neg_y W V]
  rfl

private lemma tangent_num (x y : k) :
    3 * (X V x)^2 + 2 * W.toAffine.a₂ * X V x + W.toAffine.a₄ - W.toAffine.a₁ * Y V x y =
      (V.u : k)^4 * (3*x^2 + 2*(V • W).toAffine.a₂*x + (V • W).toAffine.a₄ -
        (V • W).toAffine.a₁*y) + V.s * (V.u : k)^3 * (y - (V • W).toAffine.negY x y) := by
  simp only [X, Y, Affine.negY, toAffine, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, Units.val_inv_eq_inv_val]
  have hu := V.u.ne_zero
  field_simp
  ring

variable [DecidableEq k]

private lemma slope {x z y w : k} (h₁ : (V • W).toAffine.Equation x y)
    (h₂ : (V • W).toAffine.Equation z w)
    (hne : ¬(x = z ∧ y = (V • W).toAffine.negY z w)) :
    W.toAffine.slope (X V x) (X V z) (Y V x y) (Y V z w) =
      V.u * (V • W).toAffine.slope x z y w + V.s := by
  have hu := V.u.ne_zero
  by_cases h : x = z
  · subst z
    have hy : y ≠ (V • W).toAffine.negY x w := fun he => hne ⟨rfl, he⟩
    have hy' : Y V x y ≠ W.toAffine.negY (X V x) (Y V x w) := by
      rw [neg_y W V]
      exact (Y_inj V x).ne hy
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy, neg_y W V, tangent_num W V]
    have hw := Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst w
    have hd := sub_ne_zero.mpr hy
    simp only [Y, add_sub_add_right_eq_sub, ← sub_mul]
    field_simp
  rw [Affine.slope_of_X_ne ((X_inj V).ne h), Affine.slope_of_X_ne h]
  have hd := sub_ne_zero.mpr h
  have he : X V x - X V z = (x - z) * (V.u : k)^2 := by unfold X; ring
  rw [he]
  unfold Y
  field_simp
  ring

variable [W.IsElliptic]

omit [DecidableEq k] in
private lemma some (x y : k) (h : (V • W).toAffine.Nonsingular x y) :
    pointEquiv W V (.some x y h) = .some (X V x) (Y V x y)
      (Affine.equation_iff_nonsingular.mp ((equation W V x y).mp h.1)) := rfl

private lemma add (P Q : (V • W).toAffine.Point) :
    pointEquiv W V (P + Q) = pointEquiv W V P + pointEquiv W V Q := by
  cases P with
  | zero => rfl
  | some x y h₁ =>
    cases Q with
    | zero => rfl
    | some z w h₂ =>
      by_cases he : x = z ∧ y = (V • W).toAffine.negY z w
      · have hy : Y V x y = W.toAffine.negY (X V z) (Y V z w) := by
          rw [neg_y W V, he.1, he.2]
        rw [Affine.Point.add_of_Y_eq he.1 he.2, some, some,
          Affine.Point.add_of_Y_eq (congrArg (X V) he.1) hy]
        rfl
      have he' : ¬(X V x = X V z ∧ Y V x y = W.toAffine.negY (X V z) (Y V z w)) := by
        rw [neg_y W V]
        rintro ⟨hx, hy⟩
        have h := X_inj V hx
        subst z
        exact he ⟨rfl, Y_inj V x hy⟩
      rw [Affine.Point.add_some he, some, some, some, Affine.Point.add_some he',
        Affine.Point.some.injEq, slope W V h₁.1 h₂.1 he, add_x W V, add_y W V]
      exact ⟨rfl, rfl⟩

/-- Every admissible change, with arbitrary shear, acts additively on points. -/
def equiv : (V • W).toAffine.Point ≃+ W.toAffine.Point where
  toEquiv := pointEquiv W V
  map_add' := add W V

lemma equiv_xcoord (P : (V • W).toAffine.Point) (hp : P ≠ 0) :
    xcoord (equiv W V P) = (V.u : k)^2 * xcoord P + V.r := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    change x * (V.u : k)^2 + V.r = (V.u : k)^2 * x + V.r
    rw [mul_comm]

end BinaryCM.Change
