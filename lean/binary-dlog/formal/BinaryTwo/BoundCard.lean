import BinaryTwo.Divide

/-!
# The multiplicity lemma forces enough sample points

A small sample would allow two nonzero polynomials of the allowed
degrees vanishing at every test. On the unshifted side one may insert
a root of multiplicity exactly 4d+5, violating the residue bound.
Consequently the cardinality needed for the two-polynomial recovery
follows from the same multiplicity lemma.
-/

namespace BinaryTwo.Divide.Bound

open Polynomial Finset

variable {K : Type*} [Field K] {d s : ℕ} {Ω : Finset K}

private theorem product_degree (Z : Finset K) (f : K → K) :
    (∏ z ∈ Z, (X - C (f z))).natDegree ≤ Z.card := by
  apply (natDegree_prod_le _ _).trans
  simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, le_refl]

/-- The construction works at any prescribed nonzero point, including
a point outside the sample. -/
theorem erase_card [DecidableEq K] (hb : Bound d s Ω) (sz : BinaryTwo.Size d s)
    (ξ : K) (hξ : ξ ≠ 0) : 2*d*s < (Ω.erase ξ).card + (4*d+5) := by
  by_contra! hsmall
  let W := ∏ z ∈ Ω, (X - C (z^s))
  let P := ∏ z ∈ Ω.erase ξ, (X - C z)
  let G := (X - C ξ)^(4*d+5) * P
  have hw : W ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have hp : P ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have hg : G ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero ξ)) hp
  have hdw : W.natDegree ≤ 2*d*s := by
    apply (product_degree Ω (fun z => z^s)).trans
    by_cases hx : ξ ∈ Ω
    · rw [card_erase_of_mem hx] at hsmall
      omega
    · rw [erase_eq_of_notMem hx] at hsmall
      omega
  have hdg : G.natDegree ≤ 2*d*s := by
    have hh : P.natDegree ≤ (Ω.erase ξ).card := product_degree (Ω.erase ξ) id
    apply natDegree_mul_le.trans
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    omega
  have he (z : K) (hz : z ∈ Ω) : W.eval (z^s) = G.eval z := by
    have hwz : W.eval (z^s) = 0 := dvd_iff_isRoot.mp
      (dvd_prod_of_mem (fun a => X - C (a^s)) hz)
    unfold G
    rw [hwz, eval_mul]
    by_cases h : z = ξ
    · subst z
      simp
    · have hpz : P.eval z = 0 :=
        dvd_iff_isRoot.mp (dvd_prod_of_mem (fun a => X - C a) (mem_erase.mpr ⟨h, hz⟩))
      rw [hpz, mul_zero]
  have hnot : ¬ P.IsRoot ξ := by
    change P.eval ξ ≠ 0
    unfold P
    rw [eval_prod]
    refine prod_ne_zero_iff.mpr (fun z hz => ?_)
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (mem_erase.mp hz).1.symm
  have hres := (hb W G hw hg hdw hdg he).2 ξ hξ
  have hlt : 4*d+5 < s := by have := sz.hd; have := sz.hs; omega
  unfold G at hres hg
  rw [rootMultiplicity_mul hg, rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hnot,
    add_zero, Nat.mod_eq_of_lt hlt] at hres
  omega

/-- A cardinality estimate independent of the curve point count. -/
theorem card_plus (hb : Bound d s Ω) (sz : BinaryTwo.Size d s) :
    2*d*s < Ω.card + (4*d+5) := by
  classical
  exact (hb.erase_card sz 1 one_ne_zero).trans_le (Nat.add_le_add_right card_erase_le _)

/-- The sample is large enough to exclude a zero right polynomial in
any normalized feasible pair. -/
theorem card (hb : Bound d s Ω) (sz : BinaryTwo.Size d s) : d*s < Ω.card := by
  have hsize := hb.card_plus sz
  have h1 : 4*d+5 ≤ s := by have := sz.hd; have := sz.hs; omega
  have h2 : s ≤ d*s := Nat.le_mul_of_pos_left _ (by have := sz.hd; omega)
  rw [Nat.mul_assoc] at hsize
  omega

end BinaryTwo.Divide.Bound
