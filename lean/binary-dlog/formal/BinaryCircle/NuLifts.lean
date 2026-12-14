import BinaryCircle.Nu

/-!
# Indexing the norm fibre by the kernel of ν

The reference lift is an arbitrary point above P. Each translate by
a point of the kernel is a different lift. Arithmetic Frobenius adds the
same marked point at each of these lifts. The formula for the size of
the kernel is obtained by splitting the composite on point groups.
-/

namespace BinaryCircle.Nu

open BinaryHecke.Elliptic

variable {E E₁ F : Type*} [AddCommGroup E] [AddCommGroup E₁] [Field F] {q d : ℕ}
  {D : BinaryHecke.Elliptic.Data q d E F} (U : Quotient D E₁)
  (hs : Function.Surjective U.φ) (hπ : Function.Surjective (D.π-AddMonoidHom.id E))

noncomputable def Y₀ : E₁ := (ν_surjective U hs hπ D.P).choose

theorem Y₀_spec : ν U hs (Y₀ U hs hπ)=D.P :=
  (ν_surjective U hs hπ D.P).choose_spec

noncomputable def lifts (i : (ν U hs).ker) : E₁ := Y₀ U hs hπ+i.val

theorem lifts_spec (i : (ν U hs).ker) : ν U hs (lifts U hs hπ i)=D.P := by
  rw [lifts,map_add,Y₀_spec,AddMonoidHom.mem_ker.mp i.property,add_zero]

theorem lifts_injective : Function.Injective (lifts U hs hπ) :=
  fun _ _ h => Subtype.ext (add_left_cancel h)

theorem lifts_onto (Y : E₁) (hy : ν U hs Y=D.P) : ∃ i, lifts U hs hπ i=Y := by
  have hh : Y-Y₀ U hs hπ ∈ (ν U hs).ker := by
    rw [AddMonoidHom.mem_ker,map_sub,hy,Y₀_spec,sub_self]
  exact ⟨⟨_,hh⟩,add_sub_cancel _ _⟩

theorem lifts_shift (i : (ν U hs).ker) :
    U.π' (lifts U hs hπ i)=lifts U hs hπ i+U.A :=
  sub_eq_iff_eq_add'.mp (lift_orbit U hs (lifts_spec U hs hπ i))

theorem lifts_away (hd : 4 < d) (i : (ν U hs).ker) :
    U.π' (U.π' (U.π' (U.π' (lifts U hs hπ i)))) ≠ lifts U hs hπ i :=
  lift_away U hs (lifts_spec U hs hπ i) (by decide : 0 < 4) hd

noncomputable def lifts_equiv :
    (ν U hs).ker ≃ {Y : E₁ // ν U hs Y=D.P} :=
  Equiv.ofBijective (fun i => ⟨lifts U hs hπ i,lifts_spec U hs hπ i⟩) (by
    constructor
    · exact fun _ _ h => lifts_injective U hs hπ (congrArg Subtype.val h)
    · rintro ⟨Y,hy⟩
      obtain ⟨i,hi⟩ := lifts_onto U hs hπ Y hy
      exact ⟨i,Subtype.ext hi⟩)

theorem kernel_size : Nat.card (ν U hs).ker * d = Nat.card (G D.π) := by
  obtain ⟨s,h⟩ := Classical.axiomOfChoice hs
  let e : G D.π ≃ (ν U hs).ker × U.φ.ker :=
    { toFun := fun X =>
        (⟨U.φ X, AddMonoidHom.mem_ker.mpr (by rw [ν_phi,rat,sub_self])⟩,
          ⟨X.val-s (U.φ X),AddMonoidHom.mem_ker.mpr (by rw [map_sub,h,sub_self])⟩)
      invFun := fun p =>
        ⟨p.2.val+s p.1.val,(mem_G _ _).mpr (by
          apply sub_eq_zero.mp
          rw [← ν_phi U hs,map_add,AddMonoidHom.mem_ker.mp p.2.property,zero_add,h]
          exact AddMonoidHom.mem_ker.mp p.1.property)⟩
      left_inv := fun X => Subtype.ext (sub_add_cancel _ _)
      right_inv := by
        rintro ⟨⟨V,hV⟩,⟨W,hW⟩⟩
        have hw := AddMonoidHom.mem_ker.mp hW
        apply Prod.ext <;> apply Subtype.ext <;>
          simp only [map_add,hw,zero_add,h,add_sub_cancel_right] }
  have hk : Nat.card U.φ.ker=d :=
    BinaryHecke.QuotientFibres.fibre_card U.φ (lt_trans (by decide) D.large)
      D.order U.kernel ⟨0,map_zero _⟩
  rw [Nat.card_congr e,Nat.card_prod,hk]

theorem kernel_fixed (i : (ν U hs).ker) : U.π' i=i.val := by
  apply sub_eq_zero.mp
  rw [← phi_ν U hs,AddMonoidHom.mem_ker.mp i.property,map_zero]

end BinaryCircle.Nu
