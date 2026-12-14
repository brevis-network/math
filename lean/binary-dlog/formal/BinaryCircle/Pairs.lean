import BinaryCircle.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Sum
import Mathlib.Data.List.Dedup
import Mathlib.GroupTheory.Index

/-!
# Enumerating rational effective divisors of degree two

An unordered pair is rational when the involution fixes it as a pair.
For a prescribed sum, enumerate a rational first point or a first point
in the trace fiber. Each unordered pair occurs exactly twice. A double
point occurs once in each part of this enumeration.
-/

namespace BinaryCircle.Geometry

open Finset Sum

variable {T Γ : Type*} [AddCommGroup T] [AddCommGroup Γ] (g : Geometry T Γ)
  {q : ℕ} {t : T} {x y : Γ}

/-- Forget the choice of ordering while retaining both copies of a double point. -/
def unordered {α : Type*} (p : α × α) : Sym2 α := s(p.1,p.2)

/-- An input tag records which of the two lists supplies the first point. -/
def ordered (t : T) (i : T ⊕ Γ) : Γ × Γ :=
  let z := Sum.elim g.ι id i
  (z, g.ι t - z)

private theorem key_iff (hs : x + y = g.ι t) (z : Γ) :
    s(z,g.ι t-z) = s(x,y) ↔ z = x ∨ z = y := by
  rw [Sym2.eq_iff]
  constructor
  · exact fun h => h.imp And.left And.left
  · rintro (rfl|rfl)
    · exact .inl ⟨rfl, by rw [← hs,add_sub_cancel_left]⟩
    · exact .inr ⟨rfl, by rw [← hs,add_sub_cancel_right]⟩

private theorem tr_iff (hs : x + y = g.ι t) : g.tr x = t ↔ g.σ x = y := by
  rw [← g.inj.eq_iff,g.tr_spec,← hs,add_right_inj]

private theorem fixed_image (a : T) : g.σ (g.ι a) = g.ι a :=
  (g.fixed _).mpr ⟨a,rfl⟩

private def validTag (t : T) : T ⊕ Γ → Prop :=
  Sum.elim (fun _ => True) (fun z => g.tr z = t)

private theorem tag_spec {p : Sym2 Γ} :
    (∃ i, g.validTag t i ∧ (unordered ∘ g.ordered t) i = p) ↔
      p.add = g.ι t ∧ p.map g.σ = p := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    cases a with
    | inl u =>
      change s(g.ι u,g.ι t-g.ι u).add = _ ∧ Sym2.map _ s(g.ι u,g.ι t-g.ι u) = _
      rw [Sym2.add_mk,add_sub_cancel,Sym2.map_mk,map_sub,g.fixed_image,g.fixed_image]
      exact ⟨rfl,rfl⟩
    | inr z =>
      change g.tr z = t at ha
      have he : g.ι t - z = g.σ z := by rw [← ha,g.tr_spec,add_sub_cancel_left]
      change s(z,g.ι t-z).add = _ ∧ Sym2.map _ s(z,g.ι t-z) = s(z,g.ι t-z)
      rw [Sym2.add_mk,add_sub_cancel,Sym2.map_mk,he,g.invol z]
      exact ⟨rfl,Sym2.eq_swap⟩
  · induction p using Sym2.inductionOn with
    | _ x y =>
      rw [Sym2.add_mk,Sym2.map_mk,Sym2.eq_iff]
      rintro ⟨hs,hσ|hσ⟩
      · obtain ⟨a,ha⟩ := (g.fixed x).mp hσ.1
        exact ⟨inl a,trivial,(g.key_iff hs _).mpr (.inl ha)⟩
      · have htr := (g.tr_iff hs).mpr hσ.1
        exact ⟨inr x,htr,(g.key_iff hs _).mpr (.inl rfl)⟩

section Count

variable [Fintype T] [Fintype Γ] [DecidableEq T] [DecidableEq Γ]

/-- All rational first points, followed by the trace fiber. -/
def tags (t : T) : Finset (T ⊕ Γ) :=
  univ.disjSum (univ.filter fun z => g.tr z = t)

/-- The effective rational degree-two divisors of point sum `ι t`. -/
def pairs (t : T) : Finset (Sym2 Γ) :=
  (g.tags t).image (unordered ∘ g.ordered t)

theorem mem_pairs {p : Sym2 Γ} :
    p ∈ g.pairs t ↔ p.add = g.ι t ∧ p.map g.σ = p := by
  rw [pairs,mem_image,← g.tag_spec]
  apply exists_congr
  rintro (a|z) <;> simp [tags,validTag]

private theorem fiber_inl (hs : x + y = g.ι t) (a : T) :
    inl a ∈ (g.tags t).filter (fun i => (unordered ∘ g.ordered t) i = s(x,y)) ↔
      g.ι a = x ∨ g.ι a = y := by
  simp only [mem_filter,tags,inl_mem_disjSum,mem_univ,true_and]
  exact g.key_iff hs _

private theorem fiber_inr (hs : x + y = g.ι t) (z : Γ) :
    inr z ∈ (g.tags t).filter (fun i => (unordered ∘ g.ordered t) i = s(x,y)) ↔
      (z = x ∧ g.σ x = y) ∨ (z = y ∧ g.σ y = x) := by
  have hs' : y + x = g.ι t := (add_comm _ _).trans hs
  simp only [mem_filter,tags,inr_mem_disjSum,mem_univ,true_and]
  change g.tr z = t ∧ s(z,g.ι t-z) = s(x,y) ↔ _
  rw [g.key_iff hs]
  constructor
  · rintro ⟨ht,rfl|rfl⟩
    · exact .inl ⟨rfl,(g.tr_iff hs).mp ht⟩
    · exact .inr ⟨rfl,(g.tr_iff hs').mp ht⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact ⟨(g.tr_iff hs).mpr h,.inl rfl⟩
    · exact ⟨(g.tr_iff hs').mpr h,.inr rfl⟩

/-- Each divisor has two tags. This includes the diagonal, independently
of the size of the rational two-torsion subgroup. -/
theorem pair_fiber_card {p : Sym2 Γ} (hp : p ∈ g.pairs t) :
    ((g.tags t).filter fun i => (unordered ∘ g.ordered t) i = p).card = 2 := by
  induction p using Sym2.inductionOn with
  | _ x y =>
    rw [g.mem_pairs,Sym2.add_mk,Sym2.map_mk,Sym2.eq_iff] at hp
    obtain ⟨hs,hσ⟩ := hp
    apply card_eq_two.mpr
    by_cases hxy : x = y
    · subst y
      have hx := hσ.elim And.left And.left
      obtain ⟨a,rfl⟩ := (g.fixed _).mp hx
      refine ⟨inl a,inr (g.ι a),by simp,?_⟩
      ext (z|z)
      · rw [g.fiber_inl hs]
        simp [g.inj.eq_iff]
      · rw [g.fiber_inr hs]
        simp [hx]
    rcases hσ with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · obtain ⟨a,rfl⟩ := (g.fixed _).mp hx
      obtain ⟨b,rfl⟩ := (g.fixed _).mp hy
      have hab : a ≠ b := fun h => hxy (congrArg g.ι h)
      refine ⟨inl a,inl b,by simp [hab],?_⟩
      ext (z|z)
      · rw [g.fiber_inl hs]
        simp [g.inj.eq_iff]
      · rw [g.fiber_inr hs]
        simp [hx,hy,hxy,Ne.symm hxy]
    · have hnx (a : T) : g.ι a ≠ x :=
        fun ha => hxy (((g.fixed x).mpr ⟨a,ha⟩).symm.trans hx)
      have hny (a : T) : g.ι a ≠ y :=
        fun ha => hxy (hy.symm.trans ((g.fixed y).mpr ⟨a,ha⟩))
      refine ⟨inr x,inr y,by simp [hxy],?_⟩
      ext (z|z)
      · rw [g.fiber_inl hs]
        simp [hnx,hny]
      · rw [g.fiber_inr hs]
        simp [hx,hy]

omit [DecidableEq Γ] in
theorem tags_card (hsurj : Function.Surjective g.tr) (t : T) :
    (g.tags t).card = Nat.card T + Nat.card g.tr.ker := by
  rw [tags,card_disjSum,card_univ,AddMonoidHom.card_fiber_eq_of_mem_range g.tr
    (hsurj t) (hsurj 0),← Fintype.card_subtype (fun z => g.tr z = 0),
    ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  rfl

theorem pairs_card (hsurj : Function.Surjective g.tr)
    (hsize : Nat.card T + Nat.card g.tr.ker = 2*q+2) (t : T) :
    (g.pairs t).card = q+1 := by
  have hc : (g.tags t).card = (g.pairs t).card * 2 := by
    rw [card_eq_sum_card_image (unordered ∘ g.ordered t)]
    calc
      _ = ∑ _p ∈ g.pairs t, 2 := sum_congr rfl (fun _ hp => g.pair_fiber_card hp)
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [g.tags_card hsurj,hsize] at hc
  omega

end Count

section Enumeration

variable [DecidableEq T] [DecidableEq Γ] (xs : List T) (ys : List Γ)

/-- The two input lists may be given in any order, even with repetitions. -/
def tagList (t : T) : List (T ⊕ Γ) :=
  xs.map inl ++ (ys.filter fun z => decide (g.tr z = t)).map inr

/-- Retain the first orientation of each unordered divisor in input order.
The two reversals make the right-to-left filter keep first occurrences. -/
def pairList (t : T) : List (Γ × Γ) :=
  (((g.tagList xs ys t).map (g.ordered t)).reverse.pwFilter
    (fun a b => unordered a ≠ unordered b)).reverse

theorem pairList_order (t : T) :
    (g.pairList xs ys t).map unordered =
      ((g.tagList xs ys t).map (unordered ∘ g.ordered t)).reverse.dedup.reverse := by
  rw [pairList,List.map_reverse,← List.pwFilter_map (R := (· ≠ ·)) (@unordered Γ),
    List.map_reverse,List.map_map]
  rfl

theorem pairList_nodup (t : T) : ((g.pairList xs ys t).map unordered).Nodup := by
  rw [g.pairList_order,List.nodup_reverse]
  exact List.nodup_dedup _

private theorem pairList_mem {p : Sym2 Γ} :
    p ∈ (g.pairList xs ys t).map unordered ↔
      ∃ i ∈ g.tagList xs ys t, (unordered ∘ g.ordered t) i = p := by
  rw [g.pairList_order,List.mem_reverse,List.mem_dedup,List.mem_reverse,List.mem_map]

theorem pairList_sound {p : Sym2 Γ} (h : p ∈ (g.pairList xs ys t).map unordered) :
    p.add = g.ι t ∧ p.map g.σ = p := by
  obtain ⟨i,hi,he⟩ := (g.pairList_mem xs ys).mp h
  refine g.tag_spec.mp ⟨i,?_,he⟩
  cases i with
  | inl _ => trivial
  | inr z =>
    simp [tagList] at hi
    exact hi.2

theorem pairList_spec (hx : ∀ a, a ∈ xs) (hy : ∀ z, z ∈ ys) {p : Sym2 Γ} :
    p ∈ (g.pairList xs ys t).map unordered ↔ p.add = g.ι t ∧ p.map g.σ = p := by
  rw [g.pairList_mem,← g.tag_spec]
  apply exists_congr
  rintro (a|z) <;> simp [tagList,validTag,hx,hy]

theorem pairList_length
    (hx : ∀ a, a ∈ xs) (hy : ∀ z, z ∈ ys) (hsurj : Function.Surjective g.tr)
    (hsize : Nat.card T + Nat.card g.tr.ker = 2*q+2) (t : T) :
    (g.pairList xs ys t).length = q+1 := by
  let _ := Fintype.ofList xs hx
  let _ := Fintype.ofList ys hy
  have he : ((g.pairList xs ys t).map unordered).toFinset = g.pairs t := by
    ext p
    rw [List.mem_toFinset,g.pairList_spec xs ys hx hy,g.mem_pairs]
  have h := List.toFinset_card_of_nodup (g.pairList_nodup xs ys t)
  rw [he,g.pairs_card hsurj hsize,List.length_map] at h
  exact h.symm

variable (len : ∀ t, (g.pairList xs ys t).length = q+1)

/-- Index the ordered representatives by the common index type of the matrix. -/
def pair (t : T) (i : Fin (q+1)) : Γ × Γ :=
  (g.pairList xs ys t).get (Fin.cast (len t).symm i)

private theorem pair_spec (t : T) (i : Fin (q+1)) :
    (unordered (g.pair xs ys len t i)).add = g.ι t ∧
    (unordered (g.pair xs ys len t i)).map g.σ = unordered (g.pair xs ys len t i) :=
  g.pairList_sound xs ys (List.mem_map_of_mem (List.get_mem _ _))

theorem pair_sum (t : T) (i : Fin (q+1)) :
    (g.pair xs ys len t i).1 + (g.pair xs ys len t i).2 = g.ι t :=
  (g.pair_spec xs ys len t i).1

theorem pair_fixed (t : T) (i : Fin (q+1)) :
    (unordered (g.pair xs ys len t i)).map g.σ = unordered (g.pair xs ys len t i) :=
  (g.pair_spec xs ys len t i).2

theorem pair_cases (t : T) (i : Fin (q+1)) :
    let p := g.pair xs ys len t i
    (g.σ p.1 = p.1 ∧ g.σ p.2 = p.2) ∨ (g.σ p.1 = p.2 ∧ g.σ p.2 = p.1) :=
  Sym2.eq_iff.mp (g.pair_fixed xs ys len t i)

theorem pair_injective (t : T) :
    Function.Injective (unordered ∘ g.pair xs ys len t) := by
  intro i j he
  let hlen : ((g.pairList xs ys t).map unordered).length = q+1 :=
    by rw [List.length_map,len]
  apply Fin.cast_injective hlen.symm
  apply (g.pairList_nodup xs ys t).get_inj_iff.mp
  rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_map,List.getElem_map]
  exact he

theorem pair_complete (hx : ∀ a, a ∈ xs) (hy : ∀ z, z ∈ ys)
    {p : Sym2 Γ} (hs : p.add = g.ι t) (hσ : p.map g.σ = p) :
    ∃ i, unordered (g.pair xs ys len t i) = p := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((g.pairList_spec xs ys hx hy).mpr ⟨hs,hσ⟩)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
  refine ⟨Fin.cast (len t) i,?_⟩
  rw [pair,Fin.cast_cast,Fin.cast_refl,id_eq]

/-- Each rational divisor, including the diagonal, has a unique index
when the orientation of its two points is ignored. -/
theorem pair_cover (hx : ∀ a, a ∈ xs) (hy : ∀ z, z ∈ ys)
    (hs : x+y = g.ι t)
    (hσ : (g.σ x = x ∧ g.σ y = y) ∨ (g.σ x = y ∧ g.σ y = x)) :
    ∃! i, g.pair xs ys len t i = (x,y) ∨ g.pair xs ys len t i = (y,x) := by
  have hr : s(x,y).map g.σ = s(x,y) := Sym2.eq_iff.mpr hσ
  obtain ⟨i,hi⟩ := g.pair_complete xs ys len hx hy (p := s(x,y)) hs hr
  have he (j) : unordered (g.pair xs ys len t j) = s(x,y) ↔
      g.pair xs ys len t j = (x,y) ∨ g.pair xs ys len t j = (y,x) :=
    Sym2.mk_eq_mk_iff (p := g.pair xs ys len t j) (q := (x,y))
  exact ⟨i,(he i).mp hi,fun j hj => g.pair_injective xs ys len t (((he j).mpr hj).trans hi.symm)⟩

end Enumeration

end BinaryCircle.Geometry
