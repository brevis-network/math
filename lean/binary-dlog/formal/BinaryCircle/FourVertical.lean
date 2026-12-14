import BinaryCircle.FourFinite

/-!
# Vertical pairs and sections through the origin

A sum of two opposite pairs is cut out by a product of vertical lines.
If one pair is supported at the origin its factor is the constant one.
For a single occurrence of the origin, the remaining three points are
cut out by one secant or tangent.
-/

namespace BinaryCircle.Plane.Quartic

open BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A C : k}
  [DecidableEq K] [CharP K 2]

private theorem at_neg {T P : Point K A C} (h : T = P) (g : T = -P) : x T = 0 := by
  rw [x_eq_zero_iff,two_nsmul,add_eq_zero_iff_eq_neg]
  exact g.trans (congrArg Neg.neg h.symm)

private theorem double_vertical (P Q : Point K A C) (hp : P ≠ 0) (hq : Q ≠ 0) :
    Has (four P (-P) Q (-Q)) := by
  refine ⟨⟨1,0,x P+x Q,x P*x Q⟩,Or.inl one_ne_zero,?_⟩
  intro T n hn
  obtain ⟨hm,hbound⟩ := occurrence hn
  have hp' := neg_ne_zero.mpr hp
  have hq' := neg_ne_zero.mpr hq
  have hT : T ≠ 0 := by grind
  have hP : T = P → T = -P → x T = 0 := at_neg
  have hQ : T = Q → T = -Q → x T = 0 := at_neg
  have hv := x_neg P
  have hw := x_neg Q
  simp only [four, Multiset.count_cons, Multiset.count_singleton] at hn
  interval_cases n
  · rw [hit₀ _ hT]
    grind
  · rw [hit₁ _ hT]
    grind
  · rw [hit₂ _ hT]
    grind
  · rw [hit₃ _ hT]
    grind

private theorem single_vertical (P : Point K A C) (hp : P ≠ 0) :
    Has (four P (-P) 0 0) := by
  refine ⟨⟨0,0,1,x P⟩,Or.inr (Or.inr (Or.inl one_ne_zero)),?_⟩
  intro T n hn
  have hp' := neg_ne_zero.mpr hp
  by_cases hT : T=0
  · subst T
    have hle : n ≤ 1 := by
      simp only [four, Multiset.count_cons, Multiset.count_singleton] at hn
      grind
    interval_cases n <;> simp [hit,show (0 : Point K A C) = .zero from rfl,quartic]
  simp only [four, Multiset.count_cons, Multiset.count_singleton, if_neg hT] at hn
  have hle : n ≤ 1 := by grind
  have hP : T = P → T = -P → x T = 0 := at_neg
  have hv := x_neg P
  interval_cases n
  · rw [hit₀ _ hT]
    grind
  · rw [hit₁ _ hT]
    grind

omit [CharP K 2] in
private theorem constant : Has (four (0 : Point K A C) 0 0 0) := by
  refine ⟨⟨0,0,0,1⟩,Or.inr (Or.inr (Or.inr one_ne_zero)),?_⟩
  intro T n hn
  obtain ⟨hm,hbound⟩ := occurrence hn
  have he : T=0 := by grind
  subst T
  interval_cases n <;> simp [hit,show (0 : Point K A C) = .zero from rfl,quartic]

theorem vertical (P Q : Point K A C) : Has (four P (-P) Q (-Q)) := by
  by_cases hp : P=0
  · rw [hp,neg_zero]
    by_cases hq : Q=0
    · rw [hq,neg_zero]
      exact constant
    rw [four_eq,add_comm,← four_eq]
    exact single_vertical Q hq
  by_cases hq : Q=0
  · rw [hq,neg_zero]
    exact single_vertical P hp
  exact double_vertical P Q hp hq

theorem origin (P Q R : Point K A C) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hr : R ≠ 0) (hs : P+Q+R=0) : Has (four P Q R 0) := by
  have hsum := add_eq_zero_iff_eq_neg.mp hs
  have hpq : P + Q ≠ 0 := hsum.symm ▸ neg_ne_zero.mpr hr
  obtain ⟨m,b,hm,hb,hP,hQ,hR⟩ := chord P Q hp hq hpq
  rw [hsum,x_neg] at hm hb
  rw [hsum,x_neg,y_neg,CharTwo.add_cancel_right] at hR
  refine ⟨⟨0,1,m,b⟩,Or.inr (Or.inl one_ne_zero),?_⟩
  intro T n hn
  by_cases ht : T=0
  · subst T
    have hn' : n = 0 := by
      simp only [four, Multiset.count_cons, Multiset.count_singleton] at hn
      grind
    rw [hn']
    simp [hit,show (0 : Point K A C) = .zero from rfl,quartic]
  obtain ⟨hv,_⟩ := occurrence hn
  have hy : y T = m*x T+b := by grind
  obtain ⟨h₁,h₂,hbound⟩ := repeats_three x P Q R 0 T ht
  rw [← hb] at h₁
  rw [hm] at h₂
  have hle : n ≤ 2 := by omega
  interval_cases n
  · rw [hit₀ _ ht]
    grind
  · rw [hit₁ _ ht]
    have hx := h₁ hn
    grind
  · rw [hit₂ _ ht]
    have hx := h₁ (by omega)
    have hxx := h₂ hn
    grind

end BinaryCircle.Plane.Quartic
