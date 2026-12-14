import BinaryCircle.NuBasic

/-!
# Factoring the Lang endomorphism and indexing its rational image

Given the cyclic quotient of geometric point groups and surjectivity of
its point map, ν is obtained by descending π−1. The two compositions,
the kernel, the action on rational points and the Frobenius orbit over
the Lang point are computed explicitly.
-/

namespace BinaryCircle.Nu

open BinaryHecke.Elliptic

variable {E E₁ F : Type*} [AddCommGroup E] [AddCommGroup E₁] [Field F] {q d : ℕ}
  {D : BinaryHecke.Elliptic.Data q d E F} (U : Quotient D E₁) (hs : Function.Surjective U.φ)

private theorem desc {X Y : E} (he : U.φ X = U.φ Y) : D.π X-X=D.π Y-Y := by
  obtain ⟨i,hi⟩ := (U.kernel (X-Y)).mp (by rw [map_sub,he,sub_self])
  have hh : D.π (X-Y)=X-Y := by rw [hi,map_nsmul,D.fixed]
  rw [map_sub] at hh
  rw [← sub_eq_zero,show D.π X-X-(D.π Y-Y)=(D.π X-D.π Y)-(X-Y) by abel,hh,sub_self]

/-- The lift is used only to define the descended homomorphism. -/
noncomputable def ν : E₁ →+ E where
  toFun Y := D.π (hs Y).choose - (hs Y).choose
  map_zero' := by
    rw [desc U (Y:=0) (by rw [(hs 0).choose_spec,map_zero]),map_zero,sub_self]
  map_add' X Y := by
    have h : U.φ (hs (X+Y)).choose=U.φ ((hs X).choose+(hs Y).choose) := by
      rw [(hs (X+Y)).choose_spec,map_add,(hs X).choose_spec,(hs Y).choose_spec]
    rw [desc U h,map_add]
    abel

@[simp] theorem ν_phi (X : E) : ν U hs (U.φ X)=D.π X-X :=
  desc U (hs (U.φ X)).choose_spec

@[simp] theorem phi_ν (Y : E₁) : U.φ (ν U hs Y)=U.π' Y-Y := by
  obtain ⟨X,rfl⟩ := hs Y
  rw [ν_phi,map_sub,U.comm]

theorem ν_comm (Y : E₁) : ν U hs (U.π' Y)=D.π (ν U hs Y) := by
  obtain ⟨X,rfl⟩ := hs Y
  rw [U.comm,ν_phi,ν_phi,map_sub]

theorem ν_surjective (h : Function.Surjective (D.π-AddMonoidHom.id E)) :
    Function.Surjective (ν U hs) := by
  intro Y
  obtain ⟨X,hX⟩ := h Y
  exact ⟨U.φ X,(ν_phi U hs X).trans hX⟩

def K₀ : AddSubgroup E₁ := (G D.π).map U.φ

theorem ν_eq_zero (Y : E₁) : ν U hs Y=0 ↔ Y ∈ K₀ U := by
  constructor
  · intro h
    obtain ⟨X,rfl⟩ := hs Y
    rw [ν_phi,sub_eq_zero] at h
    exact ⟨X,(mem_G _ _).mpr h,rfl⟩
  · rintro ⟨X,hX,rfl⟩
    rw [ν_phi,(mem_G _ _).mp hX,sub_self]

theorem ν_kernel : (ν U hs).ker=K₀ U := by
  ext Y
  exact ν_eq_zero U hs Y

theorem ν_marked : ν U hs U.A=D.Q := by
  rw [Quotient.A,ν_phi,D.lang,add_sub_cancel_left]

theorem phi_anti {X : E} (hx : D.π X= -X) : U.π' (U.φ X)= -U.φ X := by
  rw [U.comm,hx,map_neg]

theorem lift_orbit {Y : E₁} (h : ν U hs Y=D.P) : U.π' Y-Y=U.A := by
  rw [← phi_ν U hs,h,Quotient.A]

theorem lift_period {Y : E₁} (h : ν U hs Y=D.P) (i : ℕ) :
    (⇑U.π')^[i] Y=Y ↔ addOrderOf U.A ∣ i := by
  have hi : (⇑U.π')^[i] Y=Y+i • U.A := by
    induction i with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,map_add,map_nsmul,U.fixed_A,
        sub_eq_iff_eq_add'.mp (lift_orbit U hs h),succ_nsmul]
      abel
  rw [hi,add_eq_left,addOrderOf_dvd_iff_nsmul_eq_zero]

theorem lift_away {Y : E₁} (h : ν U hs Y=D.P) {i : ℕ} (hi : 0 < i) (hi' : i < d) :
    (⇑U.π')^[i] Y ≠ Y := by
  intro he
  exact hi'.not_ge (Nat.le_of_dvd hi (U.divides_order.trans ((lift_period U hs h i).mp he)))

def markG : G U.π' := ⟨U.A,(mem_G _ _).mpr U.fixed_A⟩
def mark : Gamma U.π' := inclG U.π' (markG U)

theorem mark_anti : sigma U.π' (mark U)= -mark U := sigma_rat _ _

theorem mark_distinct : mark U ≠ -mark U := by
  intro he
  have hh : U.A= -U.A := congrArg (fun x : Gamma U.π' => x.val) he
  have hz : 2 • U.A=0 := by rw [two_nsmul,add_eq_zero_iff_eq_neg]; exact hh
  exact D.large.not_ge (Nat.le_of_dvd (by decide) (U.divides_of_nsmul hz))

theorem ν_rational (V : G U.π') : ∃ i : ℕ, ν U hs V=i • D.Q :=
  (U.kernel _).mp (by rw [phi_ν,rat,sub_self])

variable [NeZero d]

omit [NeZero d] in
private theorem index_eq {i j : ℕ} (h : i • D.Q=j • D.Q) : (i:ZMod d)=j := by
  rw [nsmul_eq_nsmul_iff_modEq,D.order] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

/-- The unique index of a rational point modulo the image of E(k). -/
noncomputable def iota : G U.π' →+ ZMod d where
  toFun V := ((ν_rational U hs V).choose : ZMod d)
  map_zero' := by
    rw [← Nat.cast_zero (R:=ZMod d)]
    apply index_eq (D:=D)
    rw [← (ν_rational U hs 0).choose_spec,AddSubgroup.coe_zero,map_zero,zero_smul]
  map_add' V W := by
    rw [← Nat.cast_add]
    apply index_eq (D:=D)
    rw [← (ν_rational U hs (V+W)).choose_spec,AddSubgroup.coe_add,map_add,add_nsmul,
      ← (ν_rational U hs V).choose_spec,← (ν_rational U hs W).choose_spec]

theorem iota_spec (V : G U.π') : ν U hs V=(iota U hs V).val • D.Q := by
  rw [(ν_rational U hs V).choose_spec]
  apply nsmul_eq_nsmul_iff_modEq.mpr
  rw [D.order]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (ZMod.natCast_zmod_val _).symm

theorem iota_zero (V : G U.π') : iota U hs V=0 ↔ ν U hs V=0 := by
  rw [iota_spec]
  constructor
  · intro h
    rw [h,ZMod.val_zero,zero_smul]
  · intro h
    have hh := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [D.order] at hh
    rw [← ZMod.natCast_zmod_val (iota U hs V)]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hh

theorem iota_mark : iota U hs (markG U)=1 := by
  have he : (iota U hs (markG U)).val • D.Q=1 • D.Q := by
    rw [← iota_spec,one_smul]
    exact ν_marked U hs
  simpa using index_eq (D:=D) he

theorem iota_surjective : Function.Surjective (iota U hs) := by
  intro j
  refine ⟨j.val • markG U,?_⟩
  rw [map_nsmul,iota_mark,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

theorem iota_coset (V : G U.π') (i : ℕ) :
    iota U hs V=(i:ZMod d) ↔ (V.val-i • U.A) ∈ K₀ U := by
  rw [← ν_eq_zero U hs,map_sub,map_nsmul,ν_marked,sub_eq_zero,iota_spec U hs V,
    nsmul_eq_nsmul_iff_modEq,D.order,← ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val]

noncomputable def j : Gamma U.π' →+ ZMod d := (iota U hs).comp (norm U.π')

omit [NeZero d] in
theorem j_spec (V : Gamma U.π') : j U hs V=iota U hs (norm U.π' V) := rfl

omit [NeZero d] in
theorem j_frob (V : Gamma U.π') : j U hs (frob U.π' V)=j U hs V := by
  rw [j_spec,j_spec,norm_frob]

omit [NeZero d] in
theorem j_T (V : T U.π') : j U hs (inclT U.π' V)=0 := by
  rw [j_spec,norm_T,map_zero]

omit [NeZero d] in
theorem j_G (V : G U.π') : j U hs (inclG U.π' V)=iota U hs V+iota U hs V := by
  rw [j_spec,norm_G,map_add]

theorem j_mark : j U hs (mark U)=1+1 := by rw [mark,j_G,iota_mark]

theorem j_anti (V : Gamma U.π') (h : D.π (ν U hs V)= -ν U hs V) : j U hs V=0 := by
  rw [j_spec,iota_zero,norm_val,map_add,ν_comm,h,add_neg_cancel]

theorem anti_lift (hπ : Function.Surjective (D.π-AddMonoidHom.id E))
    (X : T D.π) :
    ∃ Y : Gamma U.π', ν U hs Y=X.val ∧ (tr U.π' Y:E₁)= -U.φ X ∧ j U hs Y=0 := by
  obtain ⟨Y,hY⟩ := ν_surjective U hs hπ X.val
  have he : U.π' Y-Y=U.φ X := by rw [← phi_ν U hs,hY]
  have hm := congrArg U.π' he
  rw [map_sub,phi_anti U (anti _ X),← he,neg_sub] at hm
  have hΓ : Y ∈ Gamma U.π' := (mem_Gamma _ _).mpr (sub_left_inj.mp hm)
  refine ⟨⟨Y,hΓ⟩,hY,?_,j_anti U hs _ ?_⟩
  · change Y-U.π' Y= -U.φ X
    rw [← neg_sub,he]
  · change D.π (ν U hs Y)= -ν U hs Y
    rw [hY,anti]

end BinaryCircle.Nu
