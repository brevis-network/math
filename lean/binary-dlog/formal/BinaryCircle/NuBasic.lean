import BinaryCircle.Basic
import BinaryHecke.CoordinateTrace

/-!
# The rational, anti-rational and quadratic point groups

All groups are subgroups of a single geometric point group. The ordinary
Frobenius is π, while the involution on the quadratic point group is −π.
The two surjectivity inputs are the Lang maps of the ordinary curve and
of its twist. They are available for the concrete binary models.
-/

namespace BinaryCircle.Nu

variable {E : Type*} [AddCommGroup E] (π : E →+ E)

def G : AddSubgroup E := (π-AddMonoidHom.id E).ker
def T : AddSubgroup E := (π+AddMonoidHom.id E).ker
def Gamma : AddSubgroup E := (π.comp π-AddMonoidHom.id E).ker

@[simp] theorem mem_G (x : E) : x ∈ G π ↔ π x=x := by
  simp only [G,AddMonoidHom.mem_ker,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_eq_zero]

@[simp] theorem mem_T (x : E) : x ∈ T π ↔ π x= -x := by
  simp only [T,AddMonoidHom.mem_ker,AddMonoidHom.add_apply,AddMonoidHom.id_apply,
    add_eq_zero_iff_eq_neg]

@[simp] theorem mem_Gamma (x : E) : x ∈ Gamma π ↔ π (π x)=x := by
  simp only [Gamma,AddMonoidHom.mem_ker,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,
    AddMonoidHom.comp_apply,sub_eq_zero]

theorem rat (x : G π) : π x=x := (mem_G π _).mp x.property
theorem anti (x : T π) : π x= -(x:E) := (mem_T π _).mp x.property
theorem square (x : Gamma π) : π (π x)=x := (mem_Gamma π _).mp x.property

def inclT : T π →+ Gamma π where
  toFun x := ⟨x,(mem_Gamma π _).mpr (by rw [anti,map_neg,anti,neg_neg])⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def inclG : G π →+ Gamma π where
  toFun x := ⟨x,(mem_Gamma π _).mpr (by rw [rat,rat])⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def frob : Gamma π →+ Gamma π where
  toFun x := ⟨π x,(mem_Gamma π _).mpr (by rw [square])⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add π _ _)

def sigma : Gamma π →+ Gamma π := -frob π

def tr : Gamma π →+ T π where
  toFun x := ⟨x.val-π x.val,(mem_T π _).mpr (by rw [map_sub,square,neg_sub])⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp only [AddSubgroup.coe_add,map_add]; abel)

def norm : Gamma π →+ G π where
  toFun x := ⟨x.val+π x.val,(mem_G π _).mpr (by rw [map_add,square,add_comm])⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp only [AddSubgroup.coe_add,map_add]; abel)

@[simp] theorem tr_val (x : Gamma π) : (tr π x:E)=x.val-π x.val := rfl
@[simp] theorem norm_val (x : Gamma π) : (norm π x:E)=x.val+π x.val := rfl
@[simp] theorem sigma_val (x : Gamma π) : (sigma π x:E)= -π x.val := rfl
@[simp] theorem frob_val (x : Gamma π) : (frob π x:E)=π x.val := rfl
@[simp] theorem inclT_val (x : T π) : (inclT π x:E)=(x:E) := rfl
@[simp] theorem inclG_val (x : G π) : (inclG π x:E)=(x:E) := rfl

theorem sigma_rat (x : G π) : sigma π (inclG π x)= -inclG π x := by
  apply Subtype.ext
  rw [sigma_val,inclG_val,rat]
  rfl

theorem tr_frob (x : Gamma π) : tr π (frob π x)= -tr π x := by
  apply Subtype.ext
  rw [tr_val,frob_val,AddSubgroup.coe_neg,tr_val,square,neg_sub]

theorem norm_frob (x : Gamma π) : norm π (frob π x)=norm π x := by
  apply Subtype.ext
  rw [norm_val,frob_val,norm_val,square,add_comm]

theorem norm_T (x : T π) : norm π (inclT π x)=0 := by
  apply Subtype.ext
  rw [norm_val,inclT_val,anti,add_neg_cancel]
  rfl

theorem norm_G (x : G π) : norm π (inclG π x)=x+x := by
  apply Subtype.ext
  rw [norm_val,inclG_val,rat]
  rfl

def geometry : BinaryCircle.Geometry (T π) (Gamma π) where
  ι := inclT π
  σ := sigma π
  tr := tr π
  inj := fun _ _ h => Subtype.ext (congrArg (fun x : Gamma π => x.val) h)
  invol x := by
    apply Subtype.ext
    rw [sigma_val,sigma_val,map_neg,square,neg_neg]
  fixed x := by
    constructor
    · intro h
      have he : -π x.val=x.val := congrArg Subtype.val h
      exact ⟨⟨x.val,(mem_T π _).mpr (neg_eq_iff_eq_neg.mp he)⟩,rfl⟩
    · rintro ⟨t,rfl⟩
      apply Subtype.ext
      rw [sigma_val,inclT_val,anti,neg_neg]
  tr_spec x := Subtype.ext (sub_eq_add_neg _ _)

theorem tr_surjective (h : Function.Surjective (π-AddMonoidHom.id E)) :
    Function.Surjective (tr π) := by
  intro t
  obtain ⟨U,hU⟩ := h (-t.val)
  rw [AddMonoidHom.sub_apply,AddMonoidHom.id_apply] at hU
  have he : π U= -t.val+U := sub_eq_iff_eq_add.mp hU
  refine ⟨⟨U,(mem_Gamma π _).mpr ?_⟩,Subtype.ext ?_⟩
  · rw [he,map_add,map_neg,anti,neg_neg,he]; abel
  · change U-π U=t.val
    rw [← neg_sub,hU,neg_neg]

theorem norm_surjective (h : Function.Surjective (π+AddMonoidHom.id E)) :
    Function.Surjective (norm π) := by
  intro v
  obtain ⟨U,hU⟩ := h v.val
  rw [AddMonoidHom.add_apply,AddMonoidHom.id_apply] at hU
  have he : π U=v.val-U := eq_sub_of_add_eq hU
  refine ⟨⟨U,(mem_Gamma π _).mpr ?_⟩,Subtype.ext ?_⟩
  · rw [he,map_sub,rat,he]; abel
  · exact (add_comm _ _).trans hU

theorem lift_T (h : Function.Surjective (π-AddMonoidHom.id E)) (a : T π) :
    ∃ U : Gamma π, π U-U.val=a.val := by
  obtain ⟨U,hU⟩ := tr_surjective π h (-a)
  have hv := congrArg Subtype.val hU
  rw [tr_val,AddSubgroup.coe_neg] at hv
  exact ⟨U,by rw [← neg_sub,hv,neg_neg]⟩

def kerEquiv : (tr π).ker ≃ G π where
  toFun x := ⟨x.val.val,(mem_G π _).mpr (by
    have h := congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property)
    rw [tr_val,AddSubgroup.coe_zero,sub_eq_zero] at h
    exact h.symm)⟩
  invFun x := ⟨inclG π x,AddMonoidHom.mem_ker.mpr (Subtype.ext (by
    rw [tr_val,inclG_val,rat,sub_self]; rfl))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem ker_card : Nat.card (tr π).ker=Nat.card (G π) := Nat.card_congr (kerEquiv π)

theorem gammasize (h : Function.Surjective (π-AddMonoidHom.id E)) :
    Nat.card (Gamma π) = Nat.card (G π) * Nat.card (T π) := by
  choose s hs using tr_surjective π h
  let e : Gamma π ≃ (tr π).ker × T π :=
    { toFun := fun x => (⟨x-s (tr π x),AddMonoidHom.mem_ker.mpr (by
        rw [map_sub,hs,sub_self])⟩,tr π x)
      invFun := fun p => p.1.val+s p.2
      left_inv := fun _ => sub_add_cancel _ _
      right_inv := by
        rintro ⟨⟨x,hx⟩,y⟩
        have hx' := AddMonoidHom.mem_ker.mp hx
        apply Prod.ext
        · apply Subtype.ext
          simp only [map_add,hx',zero_add,hs,add_sub_cancel_right]
        · simp only [map_add,hx',zero_add,hs] }
  rw [Nat.card_congr e,Nat.card_prod,ker_card]

end BinaryCircle.Nu
