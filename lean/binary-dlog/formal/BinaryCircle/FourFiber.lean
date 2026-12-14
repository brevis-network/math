import BinaryCircle.FourNormJets

/-!
# Counting the two sheets of the abscissa map

For a nonvertical section only one sheet over each abscissa can occur.
For a vertical section the two points, if distinct, contribute at most two
orders each. A ramification point is counted once with its local order.
-/

namespace BinaryCircle.Plane.Quartic

open BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A C : k}
  [DecidableEq K]

private theorem pair_count {G : Type*} [DecidableEq G] (E : Multiset G) (P Q : G)
    (h : ∀ T ∈ E, P=T ∨ Q=T) : E.card ≤ E.count P + E.count Q := by
  let F := E.filter (fun T => ¬P=T)
  have hc : F.count Q = F.card := by
    apply Multiset.count_eq_card.mpr
    intro T ht
    obtain ⟨hT,hne⟩ := Multiset.mem_filter.mp ht
    exact (h T hT).resolve_left hne
  have hle : F.count Q ≤ E.count Q := Multiset.count_le_of_le _ (Multiset.filter_le _ _)
  calc
    _ = (E.filter (P = ·)).card + F.card := by
      rw [← Multiset.card_add,Multiset.filter_add_not]
    _ ≤ _ := by rw [← Multiset.count_eq_card_filter_eq,← hc]; omega

omit [DecidableEq K] in
private theorem vertical_large (B : Raw K) (hc : algebraMap k K C ≠ 0) (ht : B.t = 0)
    {P : Point K A C} (hp : P ≠ 0)
    (h₁ : hit B (quartic P 1) = 0) (h₂ : hit B (quartic P 2) = 0) : B.u = 0 := by
  rw [hit₁ _ hp,ht,zero_mul,zero_add] at h₁
  rcases mul_eq_zero.mp h₁ with he | hx
  · exact he
  rw [hit₂ _ hp] at h₂
  simpa [ht,hx,y_nonzero hc hp hx] using h₂

omit [DecidableEq K] in
private theorem unramified (B : Raw K) (hB : B.Nonzero) (ht : B.t = 0)
    {P : Point K A C} (hp : P ≠ 0) (hx : x P ≠ 0) {m : ℕ}
    (hv : ∀ j, j < m → hit B (quartic P j) = 0) :
    m ≤ 2 ∧ (B.u ≠ 0 → m ≤ 1) := by
  have hu : 1 < m → B.u = 0 := by
    intro h
    have hh := hv 1 h
    rw [hit₁ _ hp,ht,zero_mul,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_right hx
  refine ⟨?_,fun h => le_of_not_gt (fun h' => h (hu h'))⟩
  by_contra! hm
  have hu' := hu (by omega)
  have h₂ := hv 2 hm
  rw [hit₂ _ hp] at h₂
  have he : B.e = 0 := by simpa [ht,hu',hx] using h₂
  have h₀ := hv 0 (by omega)
  rw [hit₀ _ hp] at h₀
  have hf : B.f = 0 := by simpa [he,ht,hu'] using h₀
  simp [Raw.Nonzero,he,ht,hu',hf] at hB

variable [CharP K 2]

theorem fiber_bound (B : Raw K) (hc : algebraMap k K C ≠ 0) (hB : B.Nonzero)
    (E : Multiset (Point K A C)) {P : Point K A C} (hP : P ∈ E)
    (hE : ∀ T ∈ E, T ≠ 0 ∧ x P = x T)
    (hmax : ∀ T, E.count T ≤ 4)
    (hv : ∀ T j, j < E.count T → hit B (quartic T j) = 0) :
    E.card ≤ (norm (algebraMap k K A) (algebraMap k K C) B).rootMultiplicity (x P) := by
  have hp := (hE P hP).1
  have h₀ := hv P 0 (Multiset.count_pos.mpr hP)
  by_cases he : ∀ T ∈ E, P = T
  · rw [← Multiset.count_eq_card.mpr he]
    by_cases ht : B.t = 0
    · apply vertical_order B hB ht hp (hmax P) h₀
      intro h
      exact vertical_large B hc ht hp (hv P 1 (by omega)) (hv P 2 h)
    exact nonvertical_order B hc ht hp (hmax P) (hv P)
  have pair : ∀ T ∈ E, P=T ∨ -P=T := by
    intro T ht
    have ht' := hE T ht
    exact (BinaryHecke.Model.pair P T hp ht'.1 ht'.2).imp_right (fun h => neg_eq_iff_eq_neg.mpr h)
  have hm : -P ∈ E ∧ P ≠ -P := by
    push Not at he
    obtain ⟨T,hT,hne⟩ := he
    rw [(pair T hT).resolve_left hne]
    exact ⟨hT,hne⟩
  have hx : x P ≠ 0 := by
    rw [ne_eq,x_eq_zero_iff,two_nsmul,add_eq_zero_iff_eq_neg]
    exact hm.2
  have ht : B.t = 0 := by
    have h₀' := hv (-P) 0 (Multiset.count_pos.mpr hm.1)
    rw [hit₀ _ hp] at h₀
    rw [hit₀ _ (neg_ne_zero.mpr hp),x_neg,y_neg] at h₀'
    apply mul_right_cancel₀ hx
    grind
  have hm₁ := unramified B hB ht hp hx (hv P)
  have hm₂ := unramified B hB ht (neg_ne_zero.mpr hp) (by rw [x_neg]; exact hx) (hv (-P))
  have hle := pair_count E P (-P) pair
  refine vertical_order B hB ht hp (by omega) h₀ ?_
  intro hcard
  by_contra hu
  have := hm₁.2 hu
  have := hm₂.2 hu
  omega

end BinaryCircle.Plane.Quartic
