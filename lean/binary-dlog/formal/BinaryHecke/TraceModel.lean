import BinaryHecke.PointOrder
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Reducing the existence input to prescribed odd traces

The external trace realization statement concerns arbitrary elliptic
Weierstrass curves. Even order implies a nontrivial point of order two
and forces a₁ to be nonzero. Mathlib's variable change then gives the
ordinary model, and the induced bijection preserves the point count.
-/

namespace BinaryHecke.Model

open WeierstrassCurve

/-- The trace realization input for ordinary elliptic curves in
characteristic two. Only the existence of a Weierstrass curve is used. -/
def RealizesTraces (k : Type*) [Field k] : Prop :=
  ∀ t : ℤ, Odd t → t^2 ≤ 4 * (Nat.card k : ℤ) →
    ∃ W : WeierstrassCurve k, W.IsElliptic ∧
      (Nat.card W.toAffine.Point : ℤ) = (Nat.card k : ℤ) + 1 - t

variable {k : Type*} [Field k]

theorem change_equation (W : WeierstrassCurve k) (V : VariableChange k)
    (hs : V.s = 0) (x y : k) :
    (V • W).toAffine.Equation x y ↔
      W.toAffine.Equation (x*(V.u:k)^2+V.r) (y*(V.u:k)^3+V.t) := by
  rw [Affine.equation_iff_variableChange x y,
    Affine.equation_iff_variableChange (x*(V.u:k)^2+V.r) (y*(V.u:k)^3+V.t),
    Affine.equation_zero,Affine.equation_zero]
  change ((VariableChange.mk 1 x 0 y) • (V • W)).a₆ = 0 ↔
    (VariableChange.mk 1 (x*(V.u:k)^2+V.r) 0 (y*(V.u:k)^3+V.t) • W).a₆ = 0
  rw [← mul_smul,variableChange_a₆,variableChange_a₆,VariableChange.mul_def]
  simp [hs]

/-- Point bijection for a variable change with no shear. -/
def changePointEquiv (W : WeierstrassCurve k) [W.IsElliptic]
    (V : VariableChange k) (hs : V.s = 0) :
    (V • W).toAffine.Point ≃ W.toAffine.Point := by
  let e := Equiv.prodCongr
    ((Equiv.mulRight₀ ((V.u:k)^2) (pow_ne_zero _ V.u.ne_zero)).trans (Equiv.addRight V.r))
    ((Equiv.mulRight₀ ((V.u:k)^3) (pow_ne_zero _ V.u.ne_zero)).trans (Equiv.addRight V.t))
  let h : {p : k × k // (V • W).toAffine.Equation p.1 p.2} ≃
      {p : k × k // W.toAffine.Equation p.1 p.2} :=
    Equiv.subtypeEquiv e fun p => change_equation W V hs p.1 p.2
  exact (V • W).toAffine.pointEquiv.trans
    ((Equiv.optionCongr h).trans W.toAffine.pointEquiv.symm)

variable [Fintype k] [CharP k 2] [DecidableEq k]

private theorem first_nonzero (W : WeierstrassCurve k) [W.IsElliptic]
    (he : 2 ∣ Nat.card W.toAffine.Point) : W.a₁ ≠ 0 := by
  have : Finite W.toAffine.Point := by
    classical
    exact Finite.of_injective (β:=Option {p : k × k // W.toAffine.Nonsingular p.1 p.2})
      _ W.toAffine.nonsingularPointEquiv.injective
  obtain ⟨P,hP⟩ := exists_prime_addOrderOf_dvd_card' 2 he
  have hne : P ≠ 0 := by intro hz; rw [hz,addOrderOf_zero] at hP; omega
  have h2 : 2 • P = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hP.dvd
  rw [two_nsmul,add_eq_zero_iff_eq_neg] at h2
  intro h1
  have h3 : W.a₃ = 0 := by
    cases P with
    | zero => exact (hne rfl).elim
    | some x y h =>
      rw [Affine.Point.neg_some,Affine.Point.some.injEq] at h2
      have h' : y = -y - W.a₁*x - W.a₃ := h2.2
      rw [h1,zero_mul,sub_zero,CharTwo.neg_eq,CharTwo.sub_eq_add] at h'
      exact add_eq_left.mp h'.symm
  have hn := (isElliptic_iff W).mp inferInstance
  exact hn.ne_zero (by simp [Δ_of_char_two,h1,h3])

/-- The variable change to the ordinary model may be chosen without a shear. -/
theorem normalForm (W : WeierstrassCurve k) [W.IsElliptic]
    (he : 2 ∣ Nat.card W.toAffine.Point) :
    ∃ V : VariableChange k, V.s = 0 ∧ ∃ A c : k, c ≠ 0 ∧ V • W = curve A c := by
  have h₁ := first_nonzero W he
  let V := W.toCharTwoJNeZeroNF h₁
  let U := V • W
  have hU : U.IsCharTwoJNeZeroNF := W.toCharTwoJNeZeroNF_spec h₁
  have hd : U.Δ ≠ 0 := ((isElliptic_iff U).mp inferInstance).ne_zero
  rw [Δ_of_isCharTwoJNeZeroNF_of_char_two] at hd
  obtain ⟨c,hc⟩ := (Finite.injective_iff_surjective.mp CharTwo.sq_injective) U.a₆
  change c^2 = U.a₆ at hc
  have hc' : c ≠ 0 := by intro hz; apply hd; rw [← hc,hz]; simp
  have hform : U = curve U.a₂ c :=
    WeierstrassCurve.ext hU.a₁ rfl hU.a₃ hU.a₄ hc.symm
  exact ⟨V,rfl,U.a₂,c,hc',hform⟩

/-- Every elliptic curve of even order has the ordinary form with the
same number of points. -/
theorem ordinary_of_even (W : WeierstrassCurve k) [W.IsElliptic]
    (he : 2 ∣ Nat.card W.toAffine.Point) :
    ∃ A c : k, c ≠ 0 ∧ Kloosterman.count A c = Nat.card W.toAffine.Point := by
  obtain ⟨V,hs,A,c,hc,hform⟩ := normalForm W he
  refine ⟨A,c,hc,?_⟩
  calc
    _ = Nat.card (Point k A c) := (card _ hc).symm
    _ = Nat.card (curve A c).Point := rfl
    _ = Nat.card (V • W).toAffine.Point := congrArg
      (fun B : WeierstrassCurve k => Nat.card B.toAffine.Point) hform.symm
    _ = _ := Nat.card_congr (changePointEquiv W V hs)

/-- Extract normal-form coefficients at the exact prescribed cardinality. -/
theorem RealizesTraces.at_order (R : RealizesTraces k) {H : ℕ}
    (he : 2 ∣ H) (ht : Odd ((Nat.card k : ℤ)+1-H))
    (hb : ((Nat.card k : ℤ)+1-H)^2 ≤ 4 * (Nat.card k : ℤ)) :
    ∃ A c : k, c ≠ 0 ∧ Kloosterman.count A c = H := by
  obtain ⟨W,hW,hcard⟩ := R _ ht hb
  have h : Nat.card W.toAffine.Point = H := by omega
  rw [← h] at he ⊢
  exact ordinary_of_even W he

end BinaryHecke.Model
