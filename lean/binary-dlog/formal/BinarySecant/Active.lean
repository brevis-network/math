import BinarySecant.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.List.Dedup

/-!
# The nonzero elements of the odd subgroup

When the rational group has order 4k+2 the subgroup of doubles has
odd order. Multiplication by k+1 inverts doubling on that subgroup.
Thus both doubling and quadrupling permute its nonzero elements and
the nonzero two-torsion point lies in the other coset.
-/

namespace BinarySecant

variable {T : Type*} [AddCommGroup T]

def Doubles (T : Type*) [AddCommGroup T] : AddSubgroup T :=
  (nsmulAddMonoidHom (α:=T) 2).range

theorem mem_doubles {x : T} : x ∈ Doubles T ↔ ∃ t : T, 2 • t = x := Iff.rfl

theorem active_iff {x : T} : active x ↔ x ≠ 0 ∧ x ∈ Doubles T := Iff.rfl

/-- The pencil center may be any representative of the nontrivial
coset. Its multiple by half the group order is the two-torsion point. -/
structure Window (Z : T) : Prop where
  size : Nat.card T % 4 = 2
  not_double : ∀ x : T, 2 • x ≠ Z

namespace Active

theorem ne (r : Active T) : r.val ≠ 0 := r.property.1

theorem mem (r : Active T) : r.val ∈ Doubles T := r.property.2

theorem is_double (r : Active T) : ∃ t : T, 2 • t = r.val := r.property.2

instance : InvolutiveNeg (Active T) where
  neg_neg r := Subtype.ext (neg_neg r.val)

theorem neg_involutive : Function.Involutive (Neg.neg : Active T → Active T) :=
  fun _ => neg_neg _

end Active

section Enumeration

variable [DecidableEq T]

instance [Fintype T] : DecidablePred (active (T:=T)) := by
  intro x
  unfold active
  infer_instance

/-- Enumerate nonzero doubles in one pass over the rational labels,
then remove the duplicates. Only one preimage is needed per output. -/
def activeList (ts : List T) : List (Active T) :=
  (ts.filterMap fun t =>
    if h : 2 • t ≠ 0 then some (⟨2 • t,h,t,rfl⟩ : Active T) else none).dedup

theorem activeList_nodup (ts : List T) : (activeList ts).Nodup :=
  List.nodup_dedup _

theorem activeList_length (ts : List T) : (activeList ts).length ≤ ts.length :=
  (List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _)

theorem activeList_covers {ts : List T} (ht : ∀ t, t ∈ ts) :
    ∀ r : Active T, r ∈ activeList ts := by
  intro r
  obtain ⟨t,he⟩ := r.is_double
  rw [activeList,List.mem_dedup,List.mem_filterMap]
  refine ⟨t,ht t,?_⟩
  rw [dif_pos (show 2 • t ≠ 0 by rw [he]; exact r.ne)]
  exact congrArg some (Subtype.ext he)

theorem activeList_card [Finite T] {ts : List T} (ht : ∀ t, t ∈ ts) :
    (activeList ts).length = Nat.card (Active T) := by
  let _ : Fintype (Active T) := Fintype.ofFinite _
  have he : (activeList ts).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun r => List.mem_toFinset.mpr (activeList_covers ht r)
  rw [← List.toFinset_card_of_nodup (activeList_nodup ts),he,Finset.card_univ,
    Nat.card_eq_fintype_card]

end Enumeration

namespace Window

variable {Z : T} (H : Window Z)

include H

theorem finite : Finite T :=
  Nat.finite_of_card_ne_zero (by have := H.size; omega)

theorem z_out : Z ∉ Doubles T := by
  rintro ⟨x,hx⟩
  exact H.not_double x hx

theorem ne : Z ≠ 0 := fun h => H.not_double 0 ((smul_zero _).trans h.symm)

theorem torsion_ne : (Nat.card T / 2) • Z ≠ 0 := by
  intro h
  apply H.not_double ((Nat.card T / 4 + 1) • Z)
  rw [← mul_nsmul,show (Nat.card T / 4 + 1) * 2 = Nat.card T / 2 + 1 by
    have := H.size; omega,add_nsmul,h,one_smul,zero_add]

theorem twice_half (x : T) : 2 • ((Nat.card T / 2) • x) = 0 := by
  rw [← mul_nsmul,show Nat.card T / 2 * 2 = Nat.card T by have := H.size; omega]
  exact card_nsmul_eq_zero'

/-- The whole two-torsion subgroup has order two. Its order is a
power of two by the exponent bound, and cannot be divisible by four. -/
theorem kernel_card : Nat.card (nsmulAddMonoidHom (α:=T) 2).ker = 2 := by
  let _ := H.finite
  let S := (nsmulAddMonoidHom (α:=T) 2).ker
  let W : S := ⟨(Nat.card T / 2) • Z,AddMonoidHom.mem_ker.mpr (H.twice_half Z)⟩
  have hw : W ≠ 0 := fun he => H.torsion_ne (congrArg Subtype.val he)
  have ht : IsPGroup 2 (Multiplicative S) := by
    intro g
    refine ⟨1,?_⟩
    rw [pow_one]
    change 2 • g.toAdd = (0:S)
    exact Subtype.ext (AddMonoidHom.mem_ker.mp g.toAdd.property)
  obtain ⟨j,hj⟩ := IsPGroup.iff_card.mp ht
  have he : Nat.card S = 2^j := (Nat.card_congr Multiplicative.ofAdd).trans hj
  rcases j with _|_|j
  · have hs := (Nat.card_eq_one_iff_unique.mp he).1
    exact (hw (hs.elim _ _)).elim
  · exact he
  · have h : 4 ∣ Nat.card T :=
      dvd_trans (show 4 ∣ Nat.card S by rw [he]; exact pow_dvd_pow 2 (by omega : 2 ≤ j+2))
        S.card_addSubgroup_dvd_card
    have := H.size
    omega

theorem unique (x : T) (hx : 2 • x = 0) : x = 0 ∨ x = (Nat.card T / 2) • Z := by
  classical
  let _ := H.finite
  let S := (nsmulAddMonoidHom (α:=T) 2).ker
  let _ : Fintype S := Fintype.ofFinite _
  let W : S := ⟨(Nat.card T / 2) • Z,AddMonoidHom.mem_ker.mpr (H.twice_half Z)⟩
  have hw : W ≠ 0 := fun he => H.torsion_ne (congrArg Subtype.val he)
  have hall : ({0,W} : Finset S) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hw.symm,← Nat.card_eq_fintype_card]
    exact H.kernel_card.symm
  let y : S := ⟨x,AddMonoidHom.mem_ker.mpr hx⟩
  have hy : y ∈ ({0,W} : Finset S) := hall.symm ▸ Finset.mem_univ y
  rcases Finset.mem_insert.mp hy with h|h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h))

theorem unique_torsion : ∃! w : T, w ≠ 0 ∧ 2 • w = 0 :=
  ⟨_,⟨H.torsion_ne,H.twice_half Z⟩,fun x hx => (H.unique x hx.2).resolve_left hx.1⟩

theorem card : Nat.card (Doubles T) = Nat.card T / 2 := by
  have h := (nsmulAddMonoidHom (α:=T) 2).ker.card_mul_index
  rw [AddSubgroup.index_ker,H.kernel_card] at h
  change 2 * Nat.card (Doubles T) = Nat.card T at h
  omega

theorem odd : Odd (Nat.card (Doubles T)) := by
  rw [H.card,Nat.odd_iff]
  have := H.size
  omega

theorem card_active : Nat.card (Active T) = Nat.card T / 2 - 1 := by
  classical
  let _ : Finite T := H.finite
  let _ : Fintype (Active T) := Fintype.ofFinite _
  let _ : Fintype (Doubles T) := Fintype.ofFinite _
  let e : Active T ≃ {x : Doubles T // x ≠ 0} := {
    toFun r := ⟨⟨r.val,r.mem⟩,fun h => r.ne (congrArg Subtype.val h)⟩
    invFun x := ⟨x.val.val,fun h => x.property (Subtype.ext h),x.val.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have h := Nat.card_congr ((Equiv.optionCongr e).trans (Equiv.optionSubtypeNe 0))
  rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card,H.card] at h
  omega

theorem annihilate {x : T} (hx : x ∈ Doubles T) : (Nat.card T / 2) • x = 0 := by
  obtain ⟨t,rfl⟩ := mem_doubles.mp hx
  rw [← mul_nsmul,show 2 * (Nat.card T / 2) = Nat.card T by have := H.size; omega]
  exact card_nsmul_eq_zero'

/-- An explicit inverse works uniformly for every double. -/
theorem halve {x : T} (hx : x ∈ Doubles T) :
    (Nat.card T / 4 + 1) • (2 • x) = x := by
  rw [← mul_nsmul,show 2 * (Nat.card T / 4 + 1) = Nat.card T / 2 + 1 by
    have := H.size; omega,add_nsmul,H.annihilate hx,one_smul,zero_add]

theorem two_inj {x y : T} (hx : x ∈ Doubles T) (hy : y ∈ Doubles T)
    (h : 2 • x = 2 • y) : x = y :=
  (H.halve hx).symm.trans ((congrArg (fun z => (Nat.card T / 4 + 1) • z) h).trans (H.halve hy))

theorem two_eq_zero {x : T} (hx : x ∈ Doubles T) : 2 • x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact H.two_inj hx (Doubles T).zero_mem (h.trans (smul_zero _).symm)
  · rintro rfl
    exact smul_zero _

theorem double_z_ne (x : T) : Z ≠ 2 • x := (H.not_double x).symm

theorem half_card_kernel (x : T) :
    (Nat.card T / 2) • x = 0 ∨ (Nat.card T / 2) • x = (Nat.card T / 2) • Z :=
  H.unique _ (H.twice_half x)

theorem mem_iff_half_card {x : T} :
    x ∈ Doubles T ↔ (Nat.card T / 2) • x = 0 := by
  refine ⟨H.annihilate,fun h => mem_doubles.mpr ⟨(Nat.card T / 4 + 1) • x,?_⟩⟩
  rw [← mul_nsmul,show (Nat.card T / 4 + 1) * 2 = Nat.card T / 2 + 1 by
    have := H.size; omega,add_nsmul,h,one_smul,zero_add]

theorem outside_iff {x : T} :
    x ∉ Doubles T ↔ (Nat.card T / 2) • x = (Nat.card T / 2) • Z :=
  ⟨fun h => (H.half_card_kernel x).resolve_left (mt H.mem_iff_half_card.mpr h),
    fun h hx => H.torsion_ne (h.symm.trans (H.annihilate hx))⟩

theorem other_coset (x : T) : Z - x ∈ Doubles T ↔ x ∉ Doubles T := by
  rw [H.mem_iff_half_card,H.outside_iff,nsmul_sub,
    sub_eq_zero,eq_comm]

theorem cosets (x : T) : (∃ t : T, 2 • t = x) ∨ (∃ t : T, 2 • t = Z - x) := by
  by_cases h : x ∈ Doubles T
  · exact Or.inl (mem_doubles.mp h)
  · exact Or.inr (mem_doubles.mp ((H.other_coset x).mpr h))

theorem active_iff_half_card {x : T} :
    active x ↔ x ≠ 0 ∧ (Nat.card T / 2) • x = 0 := by
  rw [active_iff,H.mem_iff_half_card]

theorem ne_z (r : Active T) : r.val ≠ Z := fun h => H.z_out (h ▸ r.mem)

theorem two_ne (r : Active T) : 2 • r.val ≠ 0 := mt (H.two_eq_zero r.mem).mp r.ne

theorem four_ne (r : Active T) : 4 • r.val ≠ 0 := by
  rw [show (4:ℕ) = 2*2 by decide,mul_nsmul]
  exact mt (H.two_eq_zero ((Doubles T).nsmul_mem r.mem 2)).mp (H.two_ne r)

theorem two_sub_ne (r s : Active T) (h : r ≠ s) : 2 • (r.val - s.val) ≠ 0 := by
  rw [nsmul_sub]
  exact fun he => h (Subtype.ext (H.two_inj r.mem s.mem (sub_eq_zero.mp he)))

theorem two_add_ne (r s : Active T) (h : r ≠ -s) : 2 • (r.val + s.val) ≠ 0 := by
  rw [← sub_neg_eq_add]
  exact H.two_sub_ne r (-s) h

theorem ne_neg (r : Active T) : r ≠ -r := by
  intro h
  apply H.two_ne r
  rw [two_nsmul,add_eq_zero_iff_eq_neg]
  exact congrArg Subtype.val h

theorem active_two {x : T} : active (2 • x) ↔ x ≠ 0 ∧ x ≠ (Nat.card T / 2) • Z := by
  constructor
  · intro h
    exact ⟨fun he => h.1 (by rw [he,smul_zero]),fun he => h.1 (by rw [he,H.twice_half])⟩
  · rintro ⟨h,h'⟩
    exact ⟨fun he => (H.unique x he).elim h h',x,rfl⟩

theorem add_ne_z (x : T) : x + x ≠ Z := by
  rw [← two_nsmul]
  exact H.not_double x

theorem disjoint (x : T) : Z - x ≠ x := by
  intro h
  exact H.add_ne_z x (sub_eq_iff_eq_add.mp h).symm

theorem double_ne (r s : Active T) (h : r ≠ s) : 2 • r.val ≠ 2 • s.val :=
  fun he => h (Subtype.ext (H.two_inj r.mem s.mem he))

theorem double_ne_neg (r s : Active T) (h : r ≠ -s) : 2 • r.val ≠ -(2 • s.val : T) := by
  rw [← smul_neg]
  exact H.double_ne r (-s) h

theorem edges_ne (r s : Active T) (h : r ≠ s) : r.val + r.val ≠ s.val + s.val := by
  simpa only [two_nsmul] using H.double_ne r s h

theorem edges_opp (r s : Active T) (h : r ≠ -s) :
    r.val + r.val ≠ -(s.val + s.val) := by
  simpa only [two_nsmul] using H.double_ne_neg r s h

theorem half_two (r : Active T) : 2 • ((Nat.card T / 4 + 1) • r.val) = r.val := by
  rw [smul_comm,H.halve r.mem]

theorem active_half (r : Active T) : active ((Nat.card T / 4 + 1) • r.val) := by
  refine active_iff.mpr ⟨?_,(Doubles T).nsmul_mem r.mem _⟩
  intro he
  have h := H.half_two r
  rw [he,smul_zero] at h
  exact r.ne h.symm

/-- The inverse is given by a known integer, without a search. -/
noncomputable def double : Equiv.Perm (Active T) where
  toFun r := ⟨2 • r.val,H.two_ne r,r.val,rfl⟩
  invFun r := ⟨(Nat.card T / 4 + 1) • r.val,H.active_half r⟩
  left_inv r := Subtype.ext (H.halve r.mem)
  right_inv r := Subtype.ext (H.half_two r)

@[simp] theorem double_val (r : Active T) : (H.double r).val = 2 • r.val := rfl

@[simp] theorem double_symm_val (r : Active T) :
    (H.double.symm r).val = (Nat.card T / 4 + 1) • r.val := rfl

@[simp] theorem double_neg (r : Active T) : H.double (-r) = -H.double r :=
  Subtype.ext (smul_neg (2:ℕ) r.val)

noncomputable def four : Equiv.Perm (Active T) := H.double.trans H.double

@[simp] theorem four_val (r : Active T) : (H.four r).val = 4 • r.val := by
  rw [show (4:ℕ) = 2*2 by decide,mul_nsmul]
  rfl

@[simp] theorem four_neg (r : Active T) : H.four (-r) = -H.four r := by
  change H.double (H.double (-r)) = -H.double (H.double r)
  rw [H.double_neg,H.double_neg]

theorem active_surj (r : Active T) : ∃ s : Active T, 2 • s.val = r.val :=
  ⟨H.double.symm r,H.half_two r⟩

theorem four_surj (r : Active T) : ∃ s : Active T, 4 • s.val = r.val :=
  ⟨H.four.symm r,by rw [← H.four_val,Equiv.apply_symm_apply]⟩

theorem index_injective : Function.Injective (index (T:=T)) :=
  fun r s h => Subtype.ext (H.two_inj r.mem s.mem h)

theorem index_active (r : Active T) : active (index r) := (H.double r).property

theorem index_eq_neg_iff (r s : Active T) : index r = -index s ↔ r = -s := by
  rw [← index_neg,H.index_injective.eq_iff]

theorem mem_index {x : T} : x ∈ Set.range (index (T:=T)) ↔ active x := by
  constructor
  · rintro ⟨r,rfl⟩
    exact H.index_active r
  · intro hx
    exact H.active_surj ⟨x,hx⟩

theorem index_list [DecidableEq T] {ts : List T} (ht : ∀ t, t ∈ ts) {x : T} :
    x ∈ (activeList ts).map index ↔ active x := by
  rw [List.mem_map,← H.mem_index]
  simp only [activeList_covers ht,true_and,Set.mem_range]

end Window
end BinarySecant
