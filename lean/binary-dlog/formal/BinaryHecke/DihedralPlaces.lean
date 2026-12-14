import BinaryHecke.DihedralFibre

/-!
# The deck element at a place of arbitrary degree

A geometric Frobenius value is determined by its translation of one
chosen lift and the parity of the place degree. The translation at even
degree is independent of the choice of lift. At odd degree the sign
switch forces the trace to vanish, regardless of the translation.
-/

namespace BinaryHecke.Dihedral

open DihedralGroup LangGeometry

variable {q N : ℕ} [NeZero N]
  {E E' F : Type*} [AddCommGroup E] [AddCommGroup E'] [Field F]
  (D : Elliptic.Data q N E F)

theorem twist_label (Z : E) (i : ZMod N) :
    twist D.π (label D Z i) = label D (twist D.π Z) (-i) := by
  rw [label_neg, label, twist, twist, map_add, map_nsmul, D.fixed, neg_add, sub_eq_add_neg]

theorem even_label (Z : E) (i : ZMod N) (b : ℕ) :
    (twist D.π)^[2*b] (label D Z i) = label D ((twist D.π)^[2*b] Z) i := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, twist_label, twist_label, neg_neg, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem odd_label (Z : E) (i : ZMod N) (b : ℕ) :
    (twist D.π)^[2*b+1] (label D Z i) = label D ((twist D.π)^[2*b+1] Z) (-i) := by
  rw [Function.iterate_succ_apply', even_label, twist_label, Function.iterate_succ_apply']

variable {D} {Z : E} {b j : ℕ}

/-- Every point fixed by the b-th Frobenius on the quotient has a
well-defined translation index between zero and N−1 for each lift. -/
theorem shift_exists (U : Elliptic.Quotient D E')
    (hv : (twist U.π')^[b] (U.φ Z) = U.φ Z) :
    ∃ j : Fin N, (twist D.π)^[b] Z - Z = j.val • D.Q := by
  have hc : Function.Semiconj U.φ (twist D.π) (twist U.π') := by
    intro X
    rw [twist, twist, map_neg, U.comm]
  have hk : U.φ ((twist D.π)^[b] Z - Z) = 0 := by
    rw [map_sub,hc.iterate_right b Z,hv,sub_self]
  obtain ⟨i,hi⟩ := (U.kernel _).mp hk
  refine ⟨⟨i % N, Nat.mod_lt _ (NeZero.pos N)⟩, hi.trans ?_⟩
  apply nsmul_eq_nsmul_iff_modEq.mpr
  rw [D.order]
  exact (Nat.mod_mod _ _).symm

theorem shift_unique (U : Elliptic.Quotient D E')
    (hv : (twist U.π')^[b] (U.φ Z) = U.φ Z) :
    ∃! j : Fin N, (twist D.π)^[b] Z - Z = j.val • D.Q := by
  obtain ⟨i,hi⟩ := shift_exists U hv
  refine ⟨i,hi,fun j hj => ?_⟩
  have hm := nsmul_eq_nsmul_iff_modEq.mp (hj.symm.trans hi)
  rw [D.order] at hm
  exact Fin.ext (hm.eq_of_lt_of_lt j.isLt i.isLt)

theorem even_shift_independent (D : Elliptic.Data q N E F) (Z : E)
    (i : ZMod N) (m : ℕ) :
    (twist D.π)^[2*m] (label D Z i) - label D Z i = (twist D.π)^[2*m] Z - Z := by
  rw [even_label, label, label, add_sub_add_right_eq_sub]

variable {G : Type*} [Group G] {τ : G →* Equiv.Perm (ZMod N)} {g : G} (H : Cycle τ)

theorem Cycle.even_of_shift (hf : FrobeniusAt D τ g Z b)
    (ht : (twist D.π)^[b] Z - Z = j • D.Q) (hb : b % 2 = 0) :
    H.deck g = r (j : ZMod N) := by
  obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero hb
  apply H.deck_eq
  intro i
  apply label_injective D Z
  rw [hf, even_label, act, label_shift, sub_eq_iff_eq_add'.mp ht, label, label, add_right_comm]

theorem Cycle.odd_of_shift (hf : FrobeniusAt D τ g Z b)
    (ht : (twist D.π)^[b] Z - Z = j • D.Q) (hb : b % 2 ≠ 0) :
    H.deck g = sr (-(j : ZMod N)) := by
  obtain ⟨m,rfl⟩ : ∃ m, b = 2*m+1 := ⟨b/2, by omega⟩
  apply H.deck_eq
  intro i
  apply label_injective D Z
  rw [hf, odd_label, act, neg_add, neg_neg, label_shift, sub_eq_iff_eq_add'.mp ht,
    label, label, add_right_comm]

/-- The sign ambiguity at even degree permits either Frobenius convention
for reading the unnormalized spherical eigenvalue. -/
theorem Cycle.shape (hf : FrobeniusAt D τ g Z b)
    (ht : (twist D.π)^[b] Z - Z = j • D.Q) :
    if b % 2 = 0 then H.deck g = r (j : ZMod N) ∨ H.deck g = r (-(j : ZMod N))
    else ∃ z, H.deck g = sr z := by
  split
  · exact Or.inl (H.even_of_shift hf ht ‹_›)
  · exact ⟨_, H.odd_of_shift hf ht ‹_›⟩

theorem Cycle.place (U : Elliptic.Quotient D E') (hf : FrobeniusAt D τ g Z b)
    (hv : (twist U.π')^[b] (U.φ Z) = U.φ Z) :
    ∃ j : Fin N, (twist D.π)^[b] Z - Z = j.val • D.Q ∧
      if b % 2 = 0 then H.deck g = r (j.val : ZMod N) ∨
        H.deck g = r (-(j.val : ZMod N))
      else ∃ z, H.deck g = sr z := by
  obtain ⟨j,hj⟩ := shift_exists U hv
  exact ⟨j,hj,H.shape hf hj⟩

end BinaryHecke.Dihedral
