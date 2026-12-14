import BlackDefs

/-!
# A counting lower bound for binary decision trees

A state has used `m` multiplications and has `t` queries available.
At a test one of the branches can cover at most `2^m` alternatives.
-/

namespace BlackDLP

/-- Abstract feasibility for a family of `c` distinguishable targets. -/
inductive Can : ℕ → ℕ → ℕ → Prop
  | one {m t c} (h : c ≤ 1) : Can m t c
  | mul {m t c} (h : Can (m+1) t c) : Can m (t+1) c
  | test {m t a b} (ha : Can m t a) (hb : Can m t b) (hs : a ≤ 2^m) :
      Can m (t+1) (a+b)

namespace Can

private theorem pow_mono {i j : ℕ} (h : i ≤ j) : 2^i ≤ (2:ℕ)^j :=
  Nat.pow_le_pow_right (by decide) h

/-- The first bound counts binary leaves. For positive total budget
`m+t`, the second bound is `3 * 2^(k-1)` at `2*k` and `2^(k+1)` at
`2*k+1`. The first bound also handles the zero budget exactly. -/
theorem bounds {m t c : ℕ} (h : Can m t c) :
    c ≤ 2^t ∧ c ≤ 2^((m+t)/2) + 2^((m+t-1)/2) := by
  induction h with
  | @one m t c hc =>
    have hu (n : ℕ) : c ≤ 2^n := hc.trans (pow_mono (Nat.zero_le n))
    exact ⟨hu t, (hu _).trans (Nat.le_add_right _ _)⟩
  | @mul m t c _ ih =>
    rw [show m+(t+1) = m+1+t by omega]
    exact ⟨ih.1.trans (pow_mono (Nat.le_succ t)), ih.2⟩
  | @test m t a b _ _ hs ia ib =>
    constructor
    · rw [pow_succ]
      omega
    · by_cases ht : t ≤ m
      · exact Nat.add_le_add (ia.1.trans (pow_mono (by omega)))
          (ib.1.trans (pow_mono (by omega)))
      · have hsmall := hs.trans (pow_mono (show m ≤ (m+t-1)/2 by omega))
        rw [show (m+(t+1))/2 = (m+t-1)/2+1 by omega, pow_succ,
          show (m+(t+1)-1)/2 = (m+t)/2 by omega]
        omega

/-- Fewer than `2*d-1` queries leave capacity for at most three
quarters of the `2^d` alternatives, strictly below `2^d-1` for `d ≥ 3`. -/
theorem lower {d t : ℕ} (hd : 3 ≤ d) (h : Can 0 t (2^d-1)) : 2*d-1 ≤ t := by
  by_contra ht
  have hc := h.bounds.2
  rw [Nat.zero_add] at hc
  have h₁ := pow_mono (show t/2 ≤ d-1 by omega)
  have h₂ := pow_mono (show (t-1)/2 ≤ d-2 by omega)
  have h₃ := pow_mono (show 1 ≤ d-2 by omega)
  have h₄ : (2:ℕ)^(d-1) = 2^(d-2)*2 := by
    rw [← pow_succ, show d-2+1 = d-1 by omega]
  have h₅ : (2:ℕ)^d = 2^(d-1)*2 := by
    rw [← pow_succ, show d-1+1 = d by omega]
  omega

end Can
end BlackDLP
