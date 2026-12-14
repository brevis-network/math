import BinaryCircle.NuBasic

/-!
# The sum of rational and anti-rational point counts

A rational horizontal coordinate, including the point at infinity,
contributes two points to the disjoint union of the two groups. A
point equal to its own negative contributes once in each group.
-/

namespace BinaryCircle.Nu

open BinaryHecke BinaryHecke.Model

section Pairs
variable {E I : Type*} [AddCommGroup E] (π : E →+ E)

private def drop : G π ⊕ T π → E := Sum.elim Subtype.val Subtype.val

private def over (P : E) (Z : G π ⊕ T π) : Prop := drop π Z=P ∨ drop π Z= -P

private theorem two (P : E) (hp : π P=P ∨ π P= -P) :
    ∃ V W : G π ⊕ T π, V ≠ W ∧ ∀ Z, over π P Z ↔ Z=V ∨ Z=W := by
  by_cases hg : π P=P
  · by_cases ht : π P= -P
    · have he : -P=P := ht.symm.trans hg
      refine ⟨.inl ⟨P,(mem_G π _).mpr hg⟩,.inr ⟨P,(mem_T π _).mpr ht⟩,by simp,?_⟩
      intro Z
      cases Z <;> simp [over,drop,he,Subtype.ext_iff]
    · have hn : P ≠ -P := fun h => ht (hg.trans h)
      refine ⟨.inl ⟨P,(mem_G π _).mpr hg⟩,.inl ⟨-P,(mem_G π _).mpr (by rw [map_neg,hg])⟩,
        by simpa [Subtype.ext_iff] using hn,?_⟩
      rintro (Z|Z)
      · simp [over,drop,Subtype.ext_iff]
      · have hz := anti π Z
        have h₁ : Z.val ≠ P := by intro h; rw [h] at hz; exact ht hz
        have h₂ : Z.val ≠ -P := by
          intro h
          rw [h,map_neg,neg_inj] at hz
          exact ht hz
        simp [over,drop,h₁,h₂]
  · have ht := hp.resolve_left hg
    have hn : P ≠ -P := fun h => hg (ht.trans h.symm)
    refine ⟨.inr ⟨P,(mem_T π _).mpr ht⟩,.inr ⟨-P,(mem_T π _).mpr (by rw [map_neg,ht])⟩,
      by simpa [Subtype.ext_iff] using hn,?_⟩
    rintro (Z|Z)
    · have hz := rat π Z
      have h₁ : Z.val ≠ P := by intro h; rw [h] at hz; exact hg hz
      have h₂ : Z.val ≠ -P := by
        intro h
        rw [h,map_neg,neg_inj] at hz
        exact hg hz
      simp [over,drop,h₁,h₂]
    · simp [over,drop,Subtype.ext_iff]

private theorem count (P : I → E)
    (hp : ∀ i, π (P i)=P i ∨ π (P i)= -P i)
    (hsep : ∀ i j, P i=P j ∨ P i= -P j → i=j)
    (hcov : ∀ Z : G π ⊕ T π, ∃ i, over π (P i) Z) :
    Nat.card (G π ⊕ T π) = Nat.card I*2 := by
  choose V W hw hset using fun i => two π (P i) (hp i)
  let f (z : I × Bool) : G π ⊕ T π := if z.2 then V z.1 else W z.1
  have hf (z : I × Bool) : over π (P z.1) (f z) := by
    rw [hset]
    unfold f
    split <;> simp
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨i,b⟩ ⟨j,c⟩ he
      have hi := hf (i,b)
      have hj := hf (j,c)
      rw [he] at hi
      have hij : i=j := by
        apply hsep
        simp only [over] at hi hj
        grind
      subst j
      cases b <;> cases c <;> simp [f,hw i,Ne.symm (hw i)] at he ⊢
    · intro Z
      obtain ⟨i,hi⟩ := hcov Z
      rcases (hset i Z).mp hi with hi|hi
      · exact ⟨(i,true),hi.symm⟩
      · exact ⟨(i,false),hi.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hb),Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool)]
  simp

end Pairs

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Fintype k] [DecidableEq K]
  [CharP k 2] [IsAlgClosed K] {A C : k}

theorem point_count (A : k) (hc : C ≠ 0) :
    Nat.card (T (π K A C)) + Nat.card (tr (π K A C)).ker = 2 * Fintype.card k + 2 := by
  have hl (t : k) : ∃ U : Point K A C, U ≠ 0 ∧ x U=algebraMap k K t := by
    obtain ⟨w,hw⟩ := Model.ordinate (algebraMap k K A) (algebraMap k K C) (algebraMap k K t)
    obtain ⟨U,hu,hx,_⟩ := Model.realize (A:=A) hc _ w hw
    exact ⟨U,hu,hx⟩
  choose U hu hx using hl
  let P : Option k → Point K A C := fun i => i.elim 0 U
  let p := π K A C
  have hp (i : Option k) : p (P i)=P i ∨ p (P i)= -P i := by
    cases i with
    | none => exact Or.inl (map_zero _)
    | some t =>
      have hinj : Function.Injective p :=
        WeierstrassCurve.Affine.Point.map_injective (W' := curve A C)
          (FiniteField.frobeniusAlgHom k K)
      exact Model.pair (p (U t)) _ (fun he => hu t (hinj (he.trans (map_zero _).symm))) (hu t)
        (by rw [show p=π K A C from rfl,x_frob,hx,← map_pow,FiniteField.pow_card]; exact (hx t).symm)
  have hsep (i j : Option k) (h : P i=P j ∨ P i= -P j) : i=j := by
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some t => simp [P,Ne.symm (hu t),hu t] at h
    | some t =>
      cases j with
      | none => simp [P,hu t] at h
      | some u =>
        have he : x (U t)=x (U u) := h.elim (congrArg x) (fun hh => (congrArg x hh).trans (x_neg _))
        rw [hx,hx] at he
        exact congrArg some ((algebraMap k K).injective he)
  have hcov (Z : G p ⊕ T p) : ∃ i, over p (P i) Z := by
    let Y := drop p Z
    by_cases hy : Y=0
    · exact ⟨none,Or.inl hy⟩
    have hf : (x Y)^Fintype.card k=x Y := by
      rw [← x_frob]
      change x (p Y) = x Y
      rcases Z with V|V
      · exact congrArg x (rat p V)
      · exact (congrArg x (anti p V)).trans (x_neg _)
    obtain ⟨t,ht⟩ := Kloosterman.preimage (algebraMap k K) rfl hf
    exact ⟨some t,Model.pair Y _ hy (hu t) (ht.symm.trans (hx t).symm)⟩
  have h := count p P hp hsep hcov
  have hpos : 0 < Nat.card (G p ⊕ T p) := by
    rw [h,Nat.card_eq_fintype_card (α:=Option k),Fintype.card_option]; omega
  have : Finite (G p ⊕ T p) := (Nat.card_pos_iff.mp hpos).2
  have : Finite (G p) := Finite.of_injective (Sum.inl : G p → G p ⊕ T p) Sum.inl_injective
  have : Finite (T p) := Finite.of_injective (Sum.inr : T p → G p ⊕ T p) Sum.inr_injective
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α:=Option k),Fintype.card_option] at h
  rw [ker_card,add_comm,h]
  omega

end BinaryCircle.Nu
