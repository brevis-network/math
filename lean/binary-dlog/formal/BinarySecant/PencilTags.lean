import BinarySecant.Pencil

/-!
# Coverage of the pencil by the two sets of labels

A rational degree-two divisor with no double point either has two
rational labels or two conjugate ones. Translation gives a permutation
of its finite row index set.
-/

namespace BinarySecant.Pencil

open BinaryCircle

variable {T Γ X J R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  {D : Data T Γ X J R} (P : Pencil D)

theorem index_cases (i : J) : (∃ t, P.v t = i) ∨ (∃ t, P.k t = i) := by
  rcases P.types (D.b true) i with h|h
  · obtain ⟨t,ht⟩ := (D.fixed _).mp h.1
    exact Or.inl ⟨t,(P.v_mem _ _).mpr (Or.inl ht)⟩
  · have hx : D.tr (D.pair (D.b true) i).1 = D.b true := by
      apply D.inj
      rw [D.tr_spec,h.1,P.sum]
    exact Or.inr ⟨⟨_,hx⟩,(P.k_mem _ _).mpr (Or.inl rfl)⟩

theorem separate (t : T) (z : Trace D) : P.v t ≠ P.k z := by
  intro he
  have hm := (P.v_mem t _).mp he
  have hz : D.tr (D.ι t) = D.b true := by
    rcases P.k_pair z with h|h <;> rw [h] at hm
    · rcases hm with h'|h' <;> rw [h']
      · exact z.property
      · exact (tr_conj D _).trans z.property
    · rcases hm with h'|h' <;> rw [h']
      · exact (tr_conj D _).trans z.property
      · exact z.property
  exact P.odd t ((tr_base D t).symm.trans hz)

theorem τ_injective (r : T) : Function.Injective (P.τ r) := by
  intro i j he
  have hm (x : Γ) (hx : x = (D.pair (D.b true) i).1 ∨ x = (D.pair (D.b true) i).2) :
      x = (D.pair (D.b true) j).1 ∨ x = (D.pair (D.b true) j).2 := by
    apply (P.translated_mem r j _).mpr
    rw [← he]
    exact (P.translated_mem r i _).mp hx
  rcases P.index_cases i with ⟨t,h⟩|⟨t,h⟩
  · exact h.symm.trans ((P.v_mem _ _).mpr (hm _ ((P.v_mem _ _).mp h)))
  · exact h.symm.trans ((P.k_mem _ _).mpr (hm _ ((P.k_mem _ _).mp h)))

theorem τ_bijective [Finite J] (r : T) : Function.Bijective (P.τ r) :=
  ⟨P.τ_injective r,Finite.surjective_of_injective (P.τ_injective r)⟩

end BinarySecant.Pencil
