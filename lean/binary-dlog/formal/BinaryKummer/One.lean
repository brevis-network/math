import BinaryKummer.Counts
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Ratio one in the circle count

This module computes the count for a pair of equal ratios in characteristic
two, including coincident input pairs and one-coordinate coincidences.
The final comparison uses translation in the Artin-Schreier equation.
-/

namespace BinaryKummer.One

open Finset

variable {F : Type*} [Field F] [CharP F 2]

section Algebra

variable {x y x' y' : F} {t s : Fˣ}

private theorem add_ne {a b : F} (h : a ≠ b) : a+b ≠ 0 :=
  fun hz => h (CharTwo.add_eq_zero.mp hz)

private theorem jac_eq :
    jac t x y = jac t x' y' ↔ (t : F)^2 * (x+x') = y+y' := by
  have h : jac t x y + jac t x' y' = 0 ↔
      (jac t x y + jac t x' y') * (t:F) = 0 := by simp [t.ne_zero]
  rw [← CharTwo.add_eq_zero, h, ← CharTwo.add_eq_zero (a := (t:F)^2 * (x+x'))]
  simp only [jac, add_mul, div_mul_cancel₀ _ t.ne_zero]
  ring_nf

private theorem jac_mul (he : (t:F)^2 * (x+x') = y+y') :
    jac t x y * ((t:F) * (x+x')) = delta x y x' y' := by
  rw [← mul_assoc, jac, add_mul, div_mul_cancel₀ _ t.ne_zero]
  calc
    _ = x * ((t:F)^2 * (x+x')) + y * (x+x') := by ring
    _ = delta x y x' y' := by
      rw [he, delta]
      calc
        _ = x * y' + x' * y + (x*y + x*y) := by ring
        _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

private theorem tau_equation :
    tau (s : F) = x ↔ (s : F)^2 + (s:F)*x = 1 := by
  rw [tau, ← mul_right_inj' s.ne_zero, mul_add, mul_inv_cancel₀ s.ne_zero, ← sq]
  rw [← CharTwo.add_eq_zero, ← CharTwo.add_eq_zero (b := (1:F))]
  ring_nf

private theorem tau_zero :
    tau (s:F) = 0 ↔ s = 1 := by
  rw [tau_equation, mul_zero, add_zero]
  constructor
  · intro h
    apply Units.ext
    apply CharTwo.sq_injective
    simpa using h
  · intro h
    simp [h]

private theorem tau_scale {a : F} (ha : a ≠ 0) :
    tau (s:F) = a ↔ ((s:F)/a)^2 + (s:F)/a = 1/a^2 := by
  rw [tau_equation]
  conv_rhs => rw [← mul_left_inj' (pow_ne_zero 2 ha : a^2 ≠ 0)]
  rw [add_mul (a := ((s:F)/a)^2),
    div_pow, div_mul_cancel₀ _ (pow_ne_zero _ ha), div_mul_cancel₀ _ (pow_ne_zero _ ha)]
  rw [pow_two a, ← mul_assoc ((s:F)/a), div_mul_cancel₀ _ ha]

private theorem diag_equation :
    tau ((s * t : Fˣ):F) = jac t x y ↔ (t:F)^2 * ((s:F)+x) = y+(s:F)⁻¹ := by
  rw [← CharTwo.add_eq_zero, ← CharTwo.add_eq_zero (a := (t:F)^2 * ((s:F)+x))]
  have h : (t:F) * (tau (↑(s*t):F) + jac t x y) =
      (t:F)^2 * ((s:F)+x) + (y+(s:F)⁻¹) := by
    rw [tau, jac, Units.val_mul, mul_add, mul_add, mul_add, mul_div_cancel₀ _ t.ne_zero,
      mul_inv_rev, ← mul_assoc (t:F) (t:F)⁻¹, mul_inv_cancel₀ t.ne_zero]
    ring
  rw [← h]
  simp [t.ne_zero]

end Algebra

variable [Fintype F]

private theorem root_unit {z : F} (hz : z ≠ 0) : ∃ t : Fˣ, (t:F)^2 = z := by
  obtain ⟨u,hu⟩ := (Finite.injective_iff_surjective.mp CharTwo.sq_injective) z
  have hu0 : u ≠ 0 := by
    intro h
    exact hz (by simpa [h] using hu.symm)
  exact ⟨Units.mk0 u hu0, hu⟩

variable [DecidableEq F]

/-- Translation of the unknown preserves the size of the Artin-Schreier fibre. -/
theorem artin_shift {x y w : F} (h : x+y = w^2+w) : artin x = artin y := by
  have shift {c d : F} (he : c+d = w^2+w) (z : F) (hz : z^2+z = c) :
      (z+w)^2 + (z+w) = d := by
    rw [add_sq, CharTwo.two_eq_zero (R := F), zero_mul, zero_mul, add_zero]
    calc
      _ = z^2+z + (w^2+w) := by ring
      _ = d := by rw [hz, ← he, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have sym : y+x = w^2+w := by rwa [add_comm]
  unfold artin
  apply card_nbij' (· + w) (· + w)
  · exact fun z hz => mem_filter.mpr ⟨mem_univ _, shift h z (mem_filter.mp hz).2⟩
  · exact fun z hz => mem_filter.mpr ⟨mem_univ _, shift sym z (mem_filter.mp hz).2⟩
  · exact fun z _ => by simp [add_assoc, CharTwo.add_self_eq_zero]
  · exact fun z _ => by simp [add_assoc, CharTwo.add_self_eq_zero]

theorem artin_zero : artin (0 : F) = 2 := by
  have he : univ.filter (fun w : F => w^2+w = 0) = {0,1} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [show z^2+z = z * (z+1) by ring, mul_eq_zero, CharTwo.add_eq_zero]
  simp [artin, he]

private theorem tau_count {a : F} (ha : a ≠ 0) :
    (univ.filter (fun s : Fˣ => tau (s:F) = a)).card = artin (1/a^2) := by
  unfold artin
  apply card_nbij (fun s : Fˣ => (s:F)/a)
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _, (tau_scale ha).mp (mem_filter.mp hs).2⟩
  · intro s _ t _ h
    exact Units.ext ((div_left_inj' ha).mp h)
  · intro b hb
    have hb' := (mem_filter.mp hb).2
    have hb0 : b ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 2 ≠ 0), zero_add] at hb'
      exact (div_ne_zero one_ne_zero (pow_ne_zero _ ha)) hb'.symm
    let s := Units.mk0 (b*a) (mul_ne_zero hb0 ha)
    have hval : (s:F)/a = b := mul_div_cancel_right₀ b ha
    refine ⟨s, mem_filter.mpr ⟨mem_univ _, (tau_scale ha).mpr ?_⟩, hval⟩
    rwa [hval]

private theorem tau_count_zero :
    (univ.filter (fun s : Fˣ => tau (s:F) = 0)).card = 1 := by
  have he : univ.filter (fun s : Fˣ => tau (s:F) = 0) = {1} := by
    ext z
    simp [tau_zero]
  rw [he, card_singleton]

private theorem common_t {x y x' y' : F} (hx : x ≠ x') {t : Fˣ}
    (ht : (t:F)^2 * (x+x') = y+y') :
    countN 1 x y x' y' = (univ.filter (fun s : Fˣ => tau (s:F) = jac t x y)).card := by
  have uniq (st : Fˣ × Fˣ) (hs : solves 1 x y x' y' st) : st.2 = t := by
    have h := hs.1.symm.trans (show tau (st.1:F) = jac st.2 x' y' by simpa using hs.2)
    exact Units.ext (CharTwo.sq_injective (mul_right_cancel₀ (add_ne hx)
      ((jac_eq.mp h).trans ht.symm)))
  unfold countN
  apply card_nbij' Prod.fst (fun s => (s,t))
  · intro st hst
    have hs := (mem_filter.mp hst).2
    exact mem_filter.mpr ⟨mem_univ _, (uniq st hs) ▸ hs.1⟩
  · intro s hs
    have h := (mem_filter.mp hs).2
    refine mem_filter.mpr ⟨mem_univ _, h, ?_⟩
    simpa using h.trans (jac_eq.mpr ht)
  · intro st hs
    exact Prod.ext rfl (uniq st (mem_filter.mp hs).2).symm
  · intro s _
    rfl

private theorem count_ne {x y x' y' : F} (hx : x ≠ x') (hy : y ≠ y') :
    countN 1 x y x' y' =
      if delta x y x' y' = 0 then 1
      else artin ((weight x y x' y' + delta x y x' y') / delta x y x' y' ^ 2) := by
  obtain ⟨t,ht⟩ := root_unit (div_ne_zero (add_ne hy) (add_ne hx))
  have he : (t:F)^2 * (x+x') = y+y' := (eq_div_iff (add_ne hx)).mp ht
  have hmul := jac_mul he
  have hne := mul_ne_zero t.ne_zero (add_ne hx)
  rw [common_t hx he]
  split
  next h =>
    have hj : jac t x y = 0 := (mul_eq_zero.mp (hmul.trans h)).resolve_right hne
    rw [hj, tau_count_zero]
  next h =>
    have hj : jac t x y ≠ 0 := left_ne_zero_of_mul (hmul ▸ h : jac t x y * ((t:F)*(x+x')) ≠ 0)
    have hw : weight x y x' y' + delta x y x' y' = ((t:F)*(x+x'))^2 := by
      rw [mul_pow, pow_two (x+x'), ← mul_assoc, he, weight, delta]
      ring
    rw [tau_count hj, hw, ← hmul, mul_pow (jac t x y)]
    congr 1
    rw [div_eq_div_iff (pow_ne_zero 2 hj)
      (mul_ne_zero (pow_ne_zero 2 hj) (pow_ne_zero 2 hne))]
    ring

private theorem count_diag {x y : F} (hxy : x*y ≠ 1) :
    countN 1 x y x y =
      (univ.filter (fun w : Fˣ => (w:F) ≠ x ∧ (w:F)⁻¹ ≠ y)).card := by
  have rule {s t : Fˣ} :
      solves 1 x y x y (s,t) ↔ (t:F)^2 * (((s/t : Fˣ):F)+x) = y+((s/t : Fˣ):F)⁻¹ := by
    rw [← diag_equation]
    simp [solves]
  have permitted (s t : Fˣ) (hs : solves 1 x y x y (s,t)) :
      ((s/t:Fˣ):F) ≠ x ∧ ((s/t:Fˣ):F)⁻¹ ≠ y := by
    have hh := rule.mp hs
    let w := s/t
    have hzero : (w:F) = x ↔ (w:F)⁻¹ = y := by
      rw [← CharTwo.add_eq_zero (a := (w:F)), ← CharTwo.add_eq_zero (a := (w:F)⁻¹)]
      rw [add_comm (w:F)⁻¹]
      dsimp [w]
      rw [← hh, mul_eq_zero]
      simp [t.ne_zero]
    have h : (w:F) ≠ x := by
      intro hx
      exact hxy (by rw [← hx, ← hzero.mp hx, mul_inv_cancel₀ w.ne_zero])
    exact ⟨h,h ∘ hzero.mpr⟩
  unfold countN
  apply card_nbij (fun st : Fˣ × Fˣ => st.1 / st.2)
  · rintro ⟨s,t⟩ hs
    exact mem_filter.mpr ⟨mem_univ _, permitted s t (mem_filter.mp hs).2⟩
  · rintro ⟨s,t⟩ hst ⟨s',t'⟩ hst' he
    have hs : solves 1 x y x y (s,t) := (mem_filter.mp hst).2
    have hh := rule.mp hs
    have hh' := rule.mp (mem_filter.mp hst').2
    change s/t = s'/t' at he
    rw [← he] at hh'
    have ht : t = t' := Units.ext (CharTwo.sq_injective
      (mul_right_cancel₀ (add_ne (permitted s t hs).1) (hh.trans hh'.symm)))
    subst t'
    exact Prod.ext ((div_left_inj).mp he) rfl
  · intro w hw
    obtain ⟨hx,hy⟩ := (mem_filter.mp hw).2
    have hden := add_ne hx
    have hnum := add_ne (Ne.symm hy)
    obtain ⟨t,ht⟩ := root_unit (div_ne_zero hnum hden)
    refine ⟨(w*t,t), mem_filter.mpr ⟨mem_univ _, rule.mpr ?_⟩, mul_div_cancel_right w t⟩
    rw [mul_div_cancel_right]
    exact (eq_div_iff hden).mp ht

omit [CharP F 2] in
private theorem count_value (x : F) :
    (univ.filter (fun w : Fˣ => (w:F) = x)).card = if x=0 then 0 else 1 := by
  by_cases hx : x = 0
  · subst x
    simp
  · have he : univ.filter (fun w : Fˣ => (w:F) = x) = {Units.mk0 x hx} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => Units.ext h, fun h => h.symm ▸ rfl⟩
    rw [he, card_singleton, if_neg hx]

private theorem count_diag_total {x y : F} (hxy : x*y ≠ 1) :
    countN 1 x y x y + countB 1 x y x y + countE x y x y = 1 + Fintype.card F := by
  have hs :
      (univ.filter (fun w : Fˣ => (w:F) ≠ x ∧ (w:F)⁻¹ ≠ y)).card +
      (univ.filter (fun w : Fˣ => (w:F) = x)).card +
      (univ.filter (fun w : Fˣ => (w:F) = y⁻¹)).card = Fintype.card Fˣ := by
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
        ← show ∑ _w : Fˣ, (1 : ℕ) = Fintype.card Fˣ by simp]
    apply sum_congr rfl
    intro w _
    have hdis (h : (w:F) = x) (h' : (w:F) = y⁻¹) : False := by
      have hy : (w:F)⁻¹ = y := inv_eq_iff_eq_inv.mpr h'
      exact hxy (by rw [← h, ← hy, mul_inv_cancel₀ w.ne_zero])
    by_cases h : (w:F) = x
    · have hn : (w:F) ≠ y⁻¹ := hdis h
      simp only [h, ne_eq, not_true_eq_false, false_and, if_false, if_true, zero_add,
        show x ≠ y⁻¹ from h ▸ hn, add_zero]
    · simp only [ne_eq, inv_eq_iff_eq_inv, h, not_false_eq_true, true_and, if_false, add_zero]
      by_cases hy : (w:F) = y⁻¹ <;> simp [hy]
  rw [count_value, count_value, Fintype.card_units, ← count_diag hxy] at hs
  simp only [inv_eq_zero] at hs
  have hp : 0 < Fintype.card F := Fintype.card_pos
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [hx, hy, countB, edge, countE] at hs ⊢ <;> omega

private theorem count_mixed {x y x' y' : F} (h : x = x' ↔ y ≠ y') :
    countN 1 x y x' y' = 0 := by
  unfold countN
  rw [card_eq_zero, filter_eq_empty_iff]
  intro st _ hs
  have hj := hs.1.symm.trans (show tau (st.1:F) = jac st.2 x' y' by simpa using hs.2)
  have he := jac_eq.mp hj
  have ht : x = x' ↔ y = y' := by
    rw [← CharTwo.add_eq_zero, ← CharTwo.add_eq_zero (a:=y), ← he, mul_eq_zero]
    simp [st.2.ne_zero]
  by_cases hx : x = x'
  · exact h.mp hx (ht.mp hx)
  · exact hx (h.mpr (mt ht.mpr hx))

/-- The correction for ratio one. The Artin-Schreier count is used
only off the zero determinant locus. -/
theorem count_one {x y x' y' : F} (hxy : x*y ≠ 1) :
    countN 1 x y x' y' + countB 1 x y x' y' + countE x y x' y' =
      (if delta x y x' y' = 0 then 1
       else artin ((weight x y x' y' + delta x y x' y') / delta x y x' y' ^ 2))
      + Fintype.card F * diag x y x' y' := by
  by_cases hx : x = x' <;> by_cases hy : y = y'
  · subst x'
    subst y'
    simpa [delta, CharTwo.add_self_eq_zero, diag] using count_diag_total hxy
  · subst x'
    rw [count_mixed (by simp [hy])]
    have hd : delta x y x y' = x*(y+y') := by unfold delta; ring
    have hw : weight x y x y' = x*(y+y') := by unfold weight; ring
    have he : ¬(y=0 ∧ y'=0) := fun he => hy (he.1.trans he.2.symm)
    by_cases h : x = 0
    · simp [h, diag, countB, edge, countE, hy, Ne.symm hy, he, delta]
    · have hne := mul_ne_zero h (add_ne hy)
      simp [hd, hw, hne, h, hy, Ne.symm hy, he, diag, countB, edge, countE,
        CharTwo.add_self_eq_zero, artin_zero]
  · subst y'
    rw [count_mixed (by simp [hx])]
    have hd : delta x y x' y = y*(x+x') := by unfold delta; ring
    have hw : weight x y x' y = y*(x+x') := by unfold weight; ring
    have he : ¬(x=0 ∧ x'=0) := fun he => hx (he.1.trans he.2.symm)
    by_cases h : y = 0
    · simp [h, diag, countB, edge, countE, hx, Ne.symm hx, he, delta]
    · have hne := mul_ne_zero h (add_ne hx)
      simp [hd, hw, hne, h, hx, Ne.symm hx, he, diag, countB, edge, countE,
        CharTwo.add_self_eq_zero, artin_zero]
  · have he : ¬(x=0 ∧ x'=0) := fun he => hx (he.1.trans he.2.symm)
    have he' : ¬(y=0 ∧ y'=0) := fun he => hy (he.1.trans he.2.symm)
    simp [count_ne hx hy, diag, countB, edge, countE, hx, hy, Ne.symm hx, Ne.symm hy, he, he']

/-- The corrected count is invariant if the determinant is fixed
and the weight difference is an Artin-Schreier translate, with no
condition needed when the determinant vanishes. -/
theorem invariant {x y x' y' a b a' b' : F}
    (hxy : x*y ≠ 1) (hab : a*b ≠ 1)
    (hΔ : delta x y x' y' = delta a b a' b')
    (has : delta x y x' y' = 0 ∨ ∃ w,
      (weight x y x' y' + weight a b a' b') / (delta x y x' y')^2 = w^2+w) :
    countN 1 x y x' y' + countB 1 x y x' y' + countE x y x' y' +
      Fintype.card F * diag a b a' b' =
    countN 1 a b a' b' + countB 1 a b a' b' + countE a b a' b' +
      Fintype.card F * diag x y x' y' := by
  rw [count_one hxy, count_one hab, ← hΔ, add_right_comm _ (Fintype.card F * diag x y x' y')]
  rcases has with hd | ⟨w,hw⟩
  · simp [hd]
  · have he : artin ((weight x y x' y' + delta x y x' y')/(delta x y x' y')^2) =
        artin ((weight a b a' b' + delta x y x' y')/(delta x y x' y')^2) := by
      apply artin_shift (w := w)
      rw [← add_div, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero, hw]
    rw [he]

end BinaryKummer.One
