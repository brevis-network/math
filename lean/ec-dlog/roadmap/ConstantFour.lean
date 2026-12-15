import ECIdentity.Rate

/-!
# Threshold four for the two-term time estimate in Appendix F

The two savings are measured in the exponent of Y and the coefficient
of d log₂ n, respectively. The fixed arithmetic term is Y^12.
The results concern this cost function only. They give no algorithm
achieving either saving.
-/

namespace ECIdentity.Roadmap

open Rate

noncomputable section

def cost (δ ε c : ℝ) := profile (6 - δ) (3 / 4 - ε) 12 c

theorem balance (δ ε c : ℝ) :
    c^2 * (3 / 4 - (δ + 9*ε)) =
      9 * ((6-δ) + (3/4-ε)*c^2 - 4*c) - 6*(c-3)^2 - δ*(c^2-9) := by ring

theorem at_most_four {δ ε : ℝ} (hδ : 0 ≤ δ) :
    (∃ c : ℝ, 0 < c ∧ cost δ ε c ≤ 4) ↔ 3 / 4 ≤ δ + 9 * ε := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨ha, hb⟩ := max_le_iff.mp h
    have h3 : 3 ≤ c := by linarith [(div_le_iff₀ hc).mp hb]
    have h1 := mul_le_mul_of_nonneg_right ha hc.le
    rw [add_mul, div_mul_cancel₀ _ hc.ne'] at h1
    have h2 : c^2 * (3 / 4 - (δ + 9*ε)) ≤ 0 := by
      rw [balance]
      have hs : 0 ≤ c^2 - 9 := by nlinarith
      linarith only [h1, sq_nonneg (c-3), mul_nonneg hδ hs]
    by_contra! bad
    exact (mul_pos (sq_pos_of_pos hc) (sub_pos.mpr bad)).not_ge h2
  · intro h
    refine ⟨3, by norm_num, max_le ?_ ?_⟩
    · linarith
    · norm_num

theorem below_four {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    (∃ c : ℝ, 0 < c ∧ cost δ ε c < 4) ↔ 3 / 4 < δ + 9 * ε := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨ha, hb⟩ := max_lt_iff.mp h
    have h3 : 3 < c := by linarith [(div_lt_iff₀ hc).mp hb]
    have h1 := mul_lt_mul_of_pos_right ha hc
    rw [add_mul, div_mul_cancel₀ _ hc.ne'] at h1
    have h2 : c^2 * (3 / 4 - (δ + 9*ε)) < 0 := by
      rw [balance]
      have hs : 0 ≤ c^2 - 9 := by nlinarith
      linarith only [h1, sq_nonneg (c-3), mul_nonneg hδ hs]
    by_contra! bad
    exact h2.not_ge (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr bad))
  · intro h
    let r := min (1 : ℝ) ((δ + 9*ε - 3 / 4) / 2)
    have hr : 0 < r := lt_min (by norm_num) (by linarith)
    have h1 : r ≤ 1 := min_le_left _ _
    have h2 : r ≤ (δ + 9*ε - 3 / 4) / 2 := min_le_right _ _
    have hc : 0 < 3 + r := by linarith
    refine ⟨3+r, hc, max_lt ?_ ((div_lt_iff₀ hc).mpr (by linarith))⟩
    apply (mul_lt_mul_iff_left₀ hc).mp
    rw [add_mul, div_mul_cancel₀ _ hc.ne']
    linarith only [hr,h2,mul_nonneg hr.le (sub_nonneg.mpr h1),
      mul_nonneg hε (sq_nonneg r), mul_nonneg hε hr.le]

theorem quadrature_target : cost 0 (1 / 12) 3 = 4 := by
  norm_num [cost, profile]

theorem frequency_target : cost (3 / 4) 0 3 = 4 := by
  norm_num [cost, profile]

theorem shared_target : cost (3 / 8) (1 / 24) 3 = 4 := by
  norm_num [cost, profile]

end

#print axioms balance
#print axioms at_most_four
#print axioms below_four
#print axioms quadrature_target
#print axioms frequency_target
#print axioms shared_target

end ECIdentity.Roadmap

