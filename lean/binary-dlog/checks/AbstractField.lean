import Coverage

/-!
# Interpreting one machine over all abstract binary fields

A field gets one power basis and one coordinate map before the base and
target are chosen. The clock starts with the three coefficient words on
the tape. This gives no cost bound for converting an external presentation.
-/

namespace PublicAudit
open BinaryDLP Turing Polynomial
universe u

/-- The actual order and the two possible reports, expressed in the given field. -/
def FieldAnswer {K : Type u} [Field K] (g h : K) (out : Word) : Prop :=
  let e := orderOf g
  0 < e ∧ g^e = 1 ∧
    ((∃ j < e, g^j = h ∧ (∀ l : ℕ, g^l = h → j ≤ l) ∧ out = report (some (e,some j))) ∨
     ((¬∃ j : ℕ, g^j = h) ∧ h^e ≠ 1 ∧ out = report (some (e,none))))

private theorem FieldAnswer.unique {K : Type u} [Field K] {g h : K} {x y : Word}
    (hx : FieldAnswer g h x) (hy : FieldAnswer g h y) : x = y := by
  rcases hx.2.2 with ⟨i,_,hi,hmi,rfl⟩ | ⟨hn,_,rfl⟩ <;>
    rcases hy.2.2 with ⟨j,_,hj,hmj,rfl⟩ | ⟨hm,_,rfl⟩
  · rw [Nat.le_antisymm (hmi j hj) (hmj i hi)]
  · exact (hm ⟨i,hi⟩).elim
  · exact (hn ⟨j,hj⟩).elim
  · rfl

/-- Transport the quotient interpretation along the same isomorphism for both elements. -/
theorem fieldAnswer {K : Type u} [Field K] {n : ℕ} {c x y out : Word} {g h : K}
    (E : K ≃+* AdjoinRoot (poly c)) (hv : Valid n c x y)
    (hx : AdjoinRoot.mk (poly c) (poly x) = E g) (hy : AdjoinRoot.mk (poly c) (poly y) = E h)
    (hc : Correct (c ++ x ++ y) out) : FieldAnswer g h out := by
  have ho : orderOf (E g) = orderOf g := orderOf_injective E.toMonoidHom E.injective g
  simpa only [FieldAnswer,hx,hy,ho,ne_eq,← map_pow E,map_eq_one_iff E E.injective,
    E.injective.eq_iff,report,answerTail,List.append_assoc] using
    answerMeaning (hc.2 n c x y hv rfl)

/-- All elements share the same degree-n modulus and fixed-width coordinate map. -/
theorem coordinates (K : Type u) [Field K] [Fintype K] [CharP K 2]
    {n : ℕ} (hK : Fintype.card K = 2^n) :
    ∃ (c : Word) (E : K ≃+* AdjoinRoot (poly c)) (enc : K → Word),
      ∀ g h : K, g ≠ 0 → h ≠ 0 → Valid n c (enc g) (enc h) ∧
        AdjoinRoot.mk (poly c) (poly (enc g)) = E g ∧
        AdjoinRoot.mk (poly c) (poly (enc h)) = E h := by
  let _ := ZMod.algebra K 2
  let B := Field.powerBasisOfFiniteOfSeparable (ZMod 2) K
  let f := minpoly (ZMod 2) B.gen
  have hm : f.Monic := minpoly.monic B.isIntegral_gen
  have hi : Irreducible f := minpoly.irreducible B.isIntegral_gen
  have hd : f.natDegree = n := B.natDegree_minpoly.trans (B.finrank.symm.trans
    (Nat.pow_right_injective (a:=2) (by decide) ((FiniteField.pow_finrank_eq_card 2 K).trans hK)))
  have hn : 0 < n := by
    have h : 1 < 2^n := hK ▸ Fintype.one_lt_card
    exact Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  refine ⟨digits (n+1) f,?_⟩
  unfold Valid
  rw [polyDigits (hd.trans_lt (Nat.lt_succ_self n))]
  have hr : aeval (AdjoinRoot.root f) f = 0 := by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  let E := (AdjoinRoot.equiv' f B hr (minpoly.aeval _ _)).symm.toRingEquiv
  let enc := fun x : K => digits n (AdjoinRoot.modByMonicHom hm (E x))
  have read (x : K) : AdjoinRoot.mk f (poly (enc x)) = E x := by
    obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective (E x)
    unfold enc
    rw [← hp,AdjoinRoot.modByMonicHom_mk,
      polyDigits ((natDegree_modByMonic_lt p hm hi.ne_one).trans_eq hd)]
    exact AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub p f)
  have bit (x : K) (hx : x ≠ 0) : true ∈ enc x := by
    apply polyNe.mp
    intro hz
    exact hx ((map_eq_zero_iff E E.injective).mp (by rw [← read x,hz,map_zero]))
  exact ⟨E,enc,fun g h hg hh =>
    ⟨⟨hn,List.length_ofFn,hm,hd,hi,List.length_ofFn,bit g hg,List.length_ofFn,bit h hh⟩,
      read g,read h⟩⟩

/-- One table and exponent work for every field, degree and pair of nonzero elements. -/
def AbstractPolynomialTime : Prop :=
  ∃ (a s k : ℕ) (M : TM0.Machine (Fin (a+3)) (Fin (s+1))),
    ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2] (n : ℕ), Fintype.card K = 2^n →
    ∃ (c : Word) (E : K ≃+* AdjoinRoot (poly c)) (enc : K → Word),
    ∀ g h : K, g ≠ 0 → h ≠ 0 →
      let w := c ++ enc g ++ enc h
      Valid n c (enc g) (enc h) ∧
      AdjoinRoot.mk (poly c) (poly (enc g)) = E g ∧
      AdjoinRoot.mk (poly c) (poly (enc h)) = E h ∧
      (∀ out, Correct w out ↔ FieldAnswer g h out) ∧
      ∃ j ≤ (3*n+3)^k, ∃ (q : Fin (s+1)) (out : Word),
        (advance (TM0.step M))^[j] (some ⟨0,tape w⟩) = some ⟨q,tape out⟩ ∧
        TM0.step M ⟨q,tape out⟩ = none ∧ Correct w out ∧ FieldAnswer g h out

theorem abstractField (pt : PolynomialTime) : AbstractPolynomialTime.{u} := by
  obtain ⟨a,s,k,M,run⟩ := pt
  refine ⟨a,s,k,M,?_⟩
  intro K _ _ _ n hK
  obtain ⟨c,E,enc,rep⟩ := coordinates K hK
  refine ⟨c,E,enc,fun g h hg hh => ?_⟩
  obtain ⟨hv,hx,hy⟩ := rep g h hg hh
  obtain ⟨j,hj,q,out,hs,ht,hc⟩ := run (c ++ enc g ++ enc h)
  rw [lengthOfValid hv] at hj
  have ha := fieldAnswer E hv hx hy hc
  refine ⟨hv,hx,hy,fun z => ⟨fieldAnswer E hv hx hy,fun hz => ?_⟩,j,hj,q,out,hs,ht,hc,ha⟩
  exact (ha.unique hz) ▸ hc

#print axioms coordinates
#print axioms fieldAnswer
#print axioms abstractField

end PublicAudit
