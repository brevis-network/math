import BinarySecant.MatchGraph

/-!
# Three common values force proportionality

The proof includes infinity and does not require a finite field.
-/
namespace BinarySecant.Match

open BinaryCircle.Plane

variable {K : Type*} [Field K] [CharP K 2]

private theorem slope {a b c x y : K} (hne : x ≠ y)
    (hx : quad a b c (some x) = 0) (hy : quad a b c (some y) = 0) :
    b = a*(x+y) := by
  have h : (x+y)*(b + a*(x+y)) = quad a b c (some x) + quad a b c (some y) := by
    simp only [quad]
    grind
  rw [hx,hy,add_zero,mul_eq_zero,or_iff_right (mt CharTwo.add_eq_zero.mp hne)] at h
  exact CharTwo.add_eq_zero.mp h

private theorem infinity_two {a b c x y : K} (hne : x ≠ y)
    (hn : quad a b c none = 0)
    (hx : quad a b c (some x) = 0) (hy : quad a b c (some y) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  change a = 0 at hn
  have hb := slope hne hx hy
  rw [hn,zero_mul] at hb
  exact ⟨hn,hb,by simpa [quad,hn,hb] using hx⟩

/-- Three distinct projective roots force all three coefficients to vanish. -/
theorem quad_three {a b c : K} {i j k : Option K}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : quad a b c i = 0) (hj : quad a b c j = 0) (hk : quad a b c k = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  cases i <;> cases j <;> cases k <;> simp only [ne_eq,Option.some.injEq] at hij hik hjk
  all_goals try contradiction
  · exact infinity_two hjk hi hj hk
  · exact infinity_two hik hj hi hk
  · exact infinity_two hij hk hi hj
  · have h₁ := slope hij hi hj
    have h₂ := slope hik hi hk
    have ha : a = 0 := by
      by_contra hne
      exact hjk (add_left_cancel (mul_left_cancel₀ hne (h₁.symm.trans h₂)))
    rw [ha,zero_mul] at h₁
    exact ⟨ha,h₁,by simpa [quad,ha,h₁] using hi⟩

/-- Two projectivities agreeing at three different inputs are the same. -/
theorem three_similar {F G : Raw K} (hF : singular F ≠ 0) (hG : singular G ≠ 0)
    {i j k : Option K} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ∃ l, F.eval i l = 0 ∧ G.eval i l = 0)
    (hj : ∃ l, F.eval j l = 0 ∧ G.eval j l = 0)
    (hk : ∃ l, F.eval k l = 0 ∧ G.eval k l = 0) : similar F G := by
  obtain ⟨_,hi,hi'⟩ := hi
  obtain ⟨_,hj,hj'⟩ := hj
  obtain ⟨_,hk,hk'⟩ := hk
  obtain ⟨ha,hb,hc⟩ := quad_three hij hik hjk (common hi hi') (common hj hj') (common hk hk')
  exact similar_of_singular hF hG ha hb hc

end BinarySecant.Match

