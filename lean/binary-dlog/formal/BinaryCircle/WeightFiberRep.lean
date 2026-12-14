import BinaryCircle.WeightFiber

/-!
# Ground-field representatives on the full geometric curve

For a rational divisor of degree zero and zero point sum the ideal
criterion gives a geometric generator. Dividing its conjugate by the
generator gives a scalar. Rescaling by a root of this scalar makes
the generator fixed. No fourth-extension restriction is needed on
the support of the pullback.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine FreeAbelianGroup

variable {L : Type*} [Field L] [DecidableEq L] {W : Affine L} {q : ℕ}

theorem full_iff (π : W.Point →+ W.Point) (Z : Div π) (f : W.FunctionFieldˣ) :
    Rep f (FreeAbelianGroup.map Subtype.val Z) ↔
      Represents Subtype.val Z f ∧ degree π Z = 0 := by
  have hp : (product (id : W.Point → W.Point)).comp
      (FreeAbelianGroup.map (Subtype.val : Fourth π → W.Point)) = product Subtype.val := by
    apply lift_ext
    intro x
    rw [AddMonoidHom.comp_apply,map_of_apply,product,product,lift_apply_of,lift_apply_of]
    rfl
  have hd : (deg₁ W.Point).comp (FreeAbelianGroup.map (Subtype.val : Fourth π → W.Point)) =
      degree π := by
    apply lift_ext
    intro x
    rw [AddMonoidHom.comp_apply,map_of_apply,deg₁,degree,lift_apply_of,lift_apply_of]
  unfold Rep Represents
  rw [← AddMonoidHom.comp_apply,← AddMonoidHom.comp_apply (deg₁ W.Point),hp,hd]

variable [IsAlgClosed L] {π : W.Point →+ W.Point}

theorem principal_full (σ : L ≃+* L) (hW : W.map σ.toRingHom = W)
    (hσ : ∀ x : L, σ x = x^q)
    (hπ : ∀ x y (h : W.Nonsingular x y), ∃ h' : W.Nonsingular (σ x) (σ y),
      π (.some x y h) = .some _ _ h')
    (hq : 1 < q) (Z : FreeAbelianGroup W.Point) (hr : Divisors.conjugate π Z = Z)
    (hd : deg₁ W.Point Z = 0) (hc : cls₁ W.Point Z = 0) :
    ∃ f, Rep f Z ∧ action σ hW f = f := by
  obtain ⟨g,hg⟩ := (principal_target Z).mpr hc
  have he := action_rep σ hW hπ hg
  rw [hr] at he
  obtain ⟨b,hb⟩ := hg.ratio he
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (b⁻¹).val (n := q-1) (by omega)
  have hn : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : q-1 ≠ 0)] at hx
    exact (b⁻¹).ne_zero hx.symm
  let u := Units.mk0 x hn
  have hroot : u^(q-1) = b⁻¹ := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hx)
  have hpow : u^q * b = u := by
    calc
      _ = u * u^(q-1) * b := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      _ = u := by rw [hroot,mul_assoc,inv_mul_cancel,mul_one]
  refine ⟨scalar W u * g,⟨hg.scale u,hd⟩,?_⟩
  rw [map_mul,action_pow σ hW hσ,← hb,← mul_assoc,← map_mul,hpow]


theorem principal_pull {E : Type*} [AddCommGroup E] {π₀ : E →+ E}
    {ν : W.Point →+ E} [Fintype ν.ker] (hs : Function.Surjective ν)
    (hν : ∀ U, ν (π U) = π₀ (ν U)) (hk : ∀ i : ν.ker, π i.val = i.val)
    (σ : L ≃+* L) (hW : W.map σ.toRingHom = W) (hσ : ∀ x : L, σ x = x^q)
    (hπ : ∀ x y (h : W.Nonsingular x y), ∃ h' : W.Nonsingular (σ x) (σ y),
      π (.some x y h) = .some _ _ h')
    (hq : 1 < q) (Z : Div π₀) (hr : fr π₀ Z = Z)
    (hd : degree π₀ Z = 0) (hc : cls π₀ Z = 0) :
    ∃ f, Rep f (pullDiv π₀ hs Z) ∧ action σ hW f = f := by
  obtain ⟨hd',hc'⟩ := pull_zero hs Z hd hc
  exact principal_full σ hW hσ hπ hq _ (pull_fixed hs Z hr hν hk) hd' hc'

end BinaryCircle.Weight.Divisors.Weierstrass
