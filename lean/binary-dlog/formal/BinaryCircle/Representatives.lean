import BinaryCircle.NuFinite
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Two representatives for the determinant classes

A list of all rational points of the twist suffices to find both
representatives. The proof uses the unique nonzero point killed by two
on an ordinary binary model.
-/

namespace BinaryCircle.Representatives

variable {T : Type*} [AddCommGroup T]

def twice (T : Type*) [AddCommGroup T] : T →+ T where
  toFun x := 2 • x
  map_zero' := by simp
  map_add' := fun x y => nsmul_add x y 2

def Thin (T : Type*) [AddCommGroup T] : Prop :=
  ∀ z w : T, z ≠ 0 → w ≠ 0 → 2 • z = 0 → 2 • w = 0 → z = w

abbrev Classes (T : Type*) [AddCommGroup T] := T ⧸ (twice T).range

def cls (z : T) : Classes T := QuotientAddGroup.mk z

theorem cls_eq (c b : T) : cls c = cls b ↔ ∃ t : T, c + 2 • t = b := by
  rw [eq_comm, cls, cls, QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · rintro ⟨t, ht⟩
    change 2 • t = b-c at ht
    exact ⟨t, by rw [ht, add_sub_cancel]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, (add_sub_cancel_left c (2 • t)).symm⟩

theorem classes_card [Finite T] : Nat.card (Classes T) = Nat.card (twice T).ker := by
  have h := (twice T).ker.card_mul_index
  rw [AddSubgroup.index_ker, Nat.mul_comm] at h
  have h' := (twice T).range.card_mul_index
  rw [AddSubgroup.index_eq_card] at h'
  exact Nat.mul_left_cancel Nat.card_pos (h'.trans h.symm)

theorem kernel_le_two (ht : Thin T) : Nat.card (twice T).ker ≤ 2 := by
  classical
  let f := fun z : (twice T).ker => decide ((z:T) = 0)
  have hi : Function.Injective f := by
    intro z w he
    have he' : (z:T) = 0 ↔ (w:T) = 0 := by simpa [f] using he
    apply Subtype.ext
    by_cases hz : (z:T) = 0
    · rw [hz, he'.mp hz]
    exact ht z w hz (mt he'.mpr hz) (AddMonoidHom.mem_ker.mp z.property)
      (AddMonoidHom.mem_ker.mp w.property)
  simpa only [Nat.card_eq_fintype_card (α:=Bool), Fintype.card_bool] using
    Nat.card_le_card_of_injective f hi

theorem classes_eq_two [Finite T] (ht : Thin T) (hn : ∃ z : T, z ≠ 0 ∧ 2 • z = 0) :
    Nat.card (Classes T) = 2 := by
  rw [classes_card]
  obtain ⟨z, hz, he⟩ := hn
  let t : (twice T).ker := ⟨z, AddMonoidHom.mem_ker.mpr he⟩
  have ht' : t ≠ 0 := fun h => hz (congrArg Subtype.val h)
  let f := fun b : Bool => if b then t else 0
  have hi : Function.Injective f := by
    intro b c h
    cases b <;> cases c <;> simp [f, ht', Ne.symm ht'] at h ⊢
  apply Nat.le_antisymm (kernel_le_two ht)
  simpa only [Nat.card_eq_fintype_card (α:=Bool), Fintype.card_bool] using
    Nat.card_le_card_of_injective f hi

private theorem eq_of_nonzero [Finite T] (ht : Thin T) {x y : Classes T}
    (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  classical
  let : Fintype (Classes T) := Fintype.ofFinite _
  by_contra hxy
  have h := Finset.card_le_univ ({0,x,y} : Finset (Classes T))
  rw [Finset.card_insert_of_notMem (by simp [Ne.symm hx, Ne.symm hy]),
    Finset.card_pair hxy, ← Nat.card_eq_fintype_card, classes_card] at h
  exact (by omega : ¬ (2+1:ℕ) ≤ 2) (h.trans (kernel_le_two ht))

variable [DecidableEq T]

/-- Test whether the zero class can be reached by a double shift. -/
def principal (xs : List T) (c : T) : Bool := xs.any fun t => decide (c + 2 • t = 0)

/-- Choose zero and the first element outside 2T. -/
def choose (xs : List T) (j : Bool) : T :=
  if j then (xs.find? fun c => !principal xs c).getD 0 else 0

theorem principal_iff {xs : List T} (cover : ∀ z, z ∈ xs) (c : T) :
    principal xs c = true ↔ cls c = 0 := by
  change _ ↔ cls c = cls 0
  rw [principal, List.any_eq_true, cls_eq]
  simp only [cover, true_and, decide_eq_true_eq]

theorem covers [Finite T] (ht : Thin T) {xs : List T} (cover : ∀ z, z ∈ xs) :
    ∀ c : T, ∃ j : Bool, ∃ t : T, c + 2 • t = choose xs j := by
  intro c
  by_cases hc : cls c = 0
  · exact ⟨false, (cls_eq c 0).mp hc⟩
  have hn : (!principal xs c) = true := by
    have hh := Bool.eq_false_iff.mpr (mt (principal_iff cover c).mp hc)
    simp [hh]
  cases he : xs.find? fun z => !principal xs z with
  | none => exact (List.find?_eq_none.mp he c (cover c) hn).elim
  | some b =>
    have hb : cls b ≠ 0 := by
      have hh := List.find?_some he
      intro heq
      simp [(principal_iff cover b).mpr heq] at hh
    refine ⟨true, ?_⟩
    simpa only [choose, if_true, he, Option.getD_some] using
      (cls_eq c b).mp (eq_of_nonzero ht hc hb)

/-- The two representatives have distinct classes when the group has a
nonzero point of order two. This also certifies uniqueness of the class
index, even if the input list repeats points. -/
theorem bijective [Finite T] (ht : Thin T) (hn : ∃ z : T, z ≠ 0 ∧ 2 • z = 0)
    {xs : List T} (cover : ∀ z, z ∈ xs) :
    Function.Bijective (fun j => cls (choose xs j)) := by
  classical
  let : Fintype (Classes T) := Fintype.ofFinite _
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_bool, ← Nat.card_eq_fintype_card, classes_eq_two ht hn]⟩
  intro x
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨j, hj⟩ := covers ht cover c
  exact ⟨j, ((cls_eq c _).mpr hj).symm⟩

section Model

open BinaryHecke.Model WeierstrassCurve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [DecidableEq K] [CharP K 2]
    {A C : k}

omit [DecidableEq T] in
/-- Inversion fixes precisely the affine points with coordinate x=0. -/
theorem thin_of_embedding (f : T →+ Point K A C) (hf : Function.Injective f) : Thin T := by
  have fixed (z : T) (hz : 2 • z = 0) : -z = z := by
    rw [two_nsmul, add_eq_zero_iff_eq_neg] at hz
    exact hz.symm
  have hx (z : T) (hz : 2 • z = 0) : x (f z) = 0 := by
    have h := y_neg (f z)
    rw [← map_neg, fixed z hz] at h
    exact add_eq_left.mp h.symm
  intro z w hz hw h₂ h₂'
  have hn (z : T) (h : z ≠ 0) : f z ≠ 0 := (map_ne_zero_iff _ hf).mpr h
  rcases pair (f z) (f w) (hn z hz) (hn w hw) ((hx z h₂).trans (hx w h₂').symm) with h|h
  · exact hf h
  · rw [← map_neg, fixed w h₂'] at h
    exact hf h

variable [Fintype k] [DecidableEq k] [CharP k 2]

omit [DecidableEq k] [CharP k 2] in
theorem model_thin (A C : k) : Thin (Nu.T (π K A C)) :=
  thin_of_embedding (Nu.T (π K A C)).subtype Subtype.val_injective

omit [CharP K 2] in
theorem model_two (A : k) (hc : C ≠ 0) :
    ∃ z : Nu.T (π K A C), z ≠ 0 ∧ 2 • z = 0 := by
  obtain ⟨P, hP, hx, _⟩ := realize (A:=A) (K:=k) hc 0 C (by
    simp [BinaryHecke.Kloosterman.eqn])
  have hself : -P = P := by
    have hy : y (-P) = y P := by rw [y_neg, hx, add_zero]
    cases P with
    | zero => rfl
    | some u v h =>
      rw [Affine.Point.neg_some, Affine.Point.some.injEq]
      exact ⟨rfl, hy⟩
  let f := includePoint K A C
  have hneg : -(f P) = f P := by rw [← map_neg, hself]
  have hf : f P ∈ Nu.T (π K A C) :=
    (Nu.mem_T _ _).mpr ((include_fixed P).trans hneg.symm)
  refine ⟨⟨f P, hf⟩, ?_, ?_⟩
  · intro h
    have he : f P = 0 := congrArg Subtype.val h
    exact hP (include_injective (he.trans (map_zero f).symm))
  · rw [two_nsmul, add_eq_zero_iff_eq_neg]
    exact Subtype.ext hneg.symm

theorem model_classes (A : k) (hc : C ≠ 0) :
    Nat.card (Classes (Nu.T (π K A C))) = 2 := by
  let : Finite (Nu.T (π K A C)) := Nu.finite_T A C
  exact classes_eq_two (model_thin A C) (model_two A hc)

omit [CharP k 2] [DecidableEq k] in
theorem model_covers {xs : List (Nu.T (π K A C))} (cover : ∀ z, z ∈ xs) :
    ∀ c : Nu.T (π K A C), ∃ j : Bool, ∃ t : Nu.T (π K A C), c + 2 • t = choose xs j := by
  let : Finite (Nu.T (π K A C)) := Nu.finite_T A C
  exact covers (model_thin A C) cover

theorem model_bijective (hc : C ≠ 0) {xs : List (Nu.T (π K A C))}
    (cover : ∀ z, z ∈ xs) : Function.Bijective (fun j => cls (choose xs j)) := by
  let : Finite (Nu.T (π K A C)) := Nu.finite_T A C
  exact bijective (model_thin A C) (model_two A hc) cover

end Model
end BinaryCircle.Representatives
