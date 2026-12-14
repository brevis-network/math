import BinaryHecke.QuotientFibres

/-!
# Equality of point counts by a pair of compositions

Given a commuting square and surjectivity of the upper and left maps,
the kernels of both composites can be counted as products. This gives
rational and anti-rational point counts for isogenous curves when the
respective Lang map on the source is surjective.
-/

namespace BinaryHecke.QuotientCount

open BinaryHecke.Elliptic BinaryHecke.QuotientFibres

variable {E E' E'' K : Type*} [AddCommGroup E] [AddCommGroup E']
  [AddCommGroup E''] [Field K] {q d : ℕ}

private theorem composition (f : E →+ E') (g : E' →+ E'') (hf : Function.Surjective f) :
    Nat.card {Z : E // g (f Z)=0} =
      Nat.card {V : E' // g V=0} * Nat.card {U : E // f U=0} := by
  choose h hh using hf
  let e : {Z : E // g (f Z)=0} ≃ {V : E' // g V=0} × {U : E // f U=0} :=
    { toFun := fun Z =>
        (⟨f Z.val,Z.property⟩,⟨Z.val-h (f Z.val),by rw [map_sub,hh,sub_self]⟩)
      invFun := fun p =>
        ⟨p.2.val+h p.1.val,by rw [map_add,p.2.property,zero_add,hh,p.1.property]⟩
      left_inv := by
        intro Z
        exact Subtype.ext (sub_add_cancel _ _)
      right_inv := by
        rintro ⟨⟨V,hV⟩,⟨U,hU⟩⟩
        apply Prod.ext <;> apply Subtype.ext <;>
          simp only [map_add,hU,zero_add,hh,add_sub_cancel_right] }
  rw [Nat.card_congr e,Nat.card_prod]

theorem commute (φ : E →+ E') (a : E →+ E) (b : E' →+ E')
    (hφ : Function.Surjective φ) (ha : Function.Surjective a)
    (hk : 0 < Nat.card {Z : E // φ Z=0}) (hc : ∀ U, φ (a U)=b (φ U)) :
    Nat.card {Z : E // a Z=0} = Nat.card {V : E' // b V=0} := by
  apply Nat.eq_of_mul_eq_mul_left hk
  rw [← composition a φ ha,mul_comm (Nat.card {Z : E // φ Z=0}),← composition φ b hφ]
  simp only [hc]

variable {D : Data q d E K} (U : Quotient D E')
    (hφ : Function.Surjective U.φ)

private theorem positive_kernel : 0 < Nat.card {Z : E // U.φ Z=0} := by
  have hd : 0 < d := lt_trans (by decide) D.large
  rw [fibre_card U.φ hd D.order U.kernel ⟨0,map_zero _⟩]
  exact hd

include hφ in
theorem fixed (h : Function.Surjective (D.π - AddMonoidHom.id E)) :
    Nat.card {Z : E // D.π Z=Z} = Nat.card {V : E' // U.π' V=V} := by
  have he := commute U.φ _ (U.π' - AddMonoidHom.id E') hφ h (positive_kernel U)
    (fun Z => by simp [U.comm])
  simpa only [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_eq_zero] using he

include hφ in
theorem anti (h : Function.Surjective (D.π + AddMonoidHom.id E)) :
    Nat.card {Z : E // D.π Z= -Z} = Nat.card {V : E' // U.π' V= -V} := by
  have he := commute U.φ _ (U.π' + AddMonoidHom.id E') hφ h (positive_kernel U)
    (fun Z => by simp [U.comm])
  simpa only [AddMonoidHom.add_apply,AddMonoidHom.id_apply,add_eq_zero_iff_eq_neg] using he

end BinaryHecke.QuotientCount
