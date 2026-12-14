import BinaryCM

open BinaryHecke

/-- The exact ordinary normal form in the handwritten statement, with
the point count and generator order recorded separately. -/
theorem critic_ordinary_cyclic {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    [CharP k 2] {m : ℕ} (hm : Nat.card k < m)
    (ht : Odd ((Nat.card k:ℤ) + 1 - (m:ℤ)))
    (hl : ((Nat.card k:ℤ) + 1 - (m:ℤ))^2 < (Nat.card k:ℤ)) :
    ∃ A C : k, C ≠ 0 ∧ (Model.curve A C).IsElliptic ∧
      Nat.card (Model.Point k A C) = m ∧
      ∃ P : Model.Point k A C, addOrderOf P = m := by
  obtain ⟨W,hW,hcard,P,hP⟩ := BinaryCM.point_at_above hm ht hl
  have he : 2 ∣ Nat.card W.toAffine.Point := by
    obtain ⟨e, _, hq⟩ := FiniteField.card k 2
    have hc : Nat.card k = 2 ^ (e:ℕ) := Nat.card_eq_fintype_card.trans hq
    have heven : 2 ∣ Nat.card k := hc ▸ dvd_pow_self (2:ℕ) e.pos.ne'
    obtain ⟨t, ht⟩ := ht
    omega
  obtain ⟨A,C,hC,hc,hord⟩ := BinaryHermite.Curve.ordinary_point W he P hP
  exact ⟨A,C,hC,Model.elliptic A hC,(Model.card A hC).trans (hc.trans hcard),hord⟩

#print axioms critic_ordinary_cyclic
