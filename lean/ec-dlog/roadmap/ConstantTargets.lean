import ECIdentity.Rate

/-!
# Thresholds for the leading constant in the two-cost estimate

The exponents of the two costs are treated as parameters.
These are conditional optimization statements. Each algorithm must
supply its own worst-case bit-time and storage estimates.
-/

namespace ECIdentity.ConstantTargets

open Real ECIdentity.Rate

noncomputable section

theorem first_branch {A v R : ℝ} (hA : 0 < A) (hv : 0 < v) (hR : R ≤ 2*A) :
    Optimal (profile A v R) (√(A/v)) (2 * √(A*v)) := by
  apply profile_optimal (by positivity) hv.le _ hR (by positivity)
  · rw [mul_pow, sq_sqrt (by positivity)]
    ring
  · rw [sq_sqrt (by positivity)]
    field_simp

theorem at_crossing {A v R t : ℝ} (hA : 0 < A) (hv : 0 < v)
    (hR : 2*A ≤ R) (ht : 0 < t) (he : v*t^2 = R-A) :
    Optimal (profile A v R) t (R/t) := by
  have hRpos : 0 < R := by linarith
  have hval : A/t+v*t = R/t := by
    field_simp
    linarith
  refine ⟨ht, by rw [profile, hval, max_self], ?_⟩
  intro s hs
  by_cases h : s ≤ t
  · exact (div_le_div_of_nonneg_left hRpos.le hs h).trans (le_max_right _ _)
  · have hu : 0 ≤ s-t := by linarith
    have hb : 0 ≤ v*s*t-A := by
      have h' : 0 ≤ v*t*(s-t) := mul_nonneg (by positivity) hu
      nlinarith
    refine le_trans ?_ (le_max_left _ _)
    rw [← hval]
    field_simp
    linarith [mul_nonneg hu hb]

theorem second_branch {A v R : ℝ} (hA : 0 < A) (hv : 0 < v) (hR : 2*A ≤ R) :
    Optimal (profile A v R) (√((R-A)/v)) (R*√(v/(R-A))) := by
  have hd : 0 < R-A := by linarith
  rw [show v/(R-A) = ((R-A)/v)⁻¹ by rw [inv_div], sqrt_inv, ← div_eq_mul_inv]
  apply at_crossing hA hv hR (by positivity)
  rw [sq_sqrt (by positivity)]
  field_simp

theorem saving_identity (δ ε t : ℝ) :
    t^2*(2-δ-16*ε) =
    16*((6-δ)+(1/2-ε)*t^2-3*t)-6*(t-4)^2-δ*(t^2-16) := by ring

theorem target_three {δ ε : ℝ} (hδ : 0 ≤ δ) :
    (∃ t : ℝ, 0 < t ∧ profile (6-δ) (1/2-ε) 12 t ≤ 3) ↔ 2 ≤ δ+16*ε := by
  constructor
  · rintro ⟨t, ht, hp⟩
    obtain ⟨h1,h2⟩ := max_le_iff.mp hp
    have h4 : 4 ≤ t := by linarith [(div_le_iff₀ ht).mp h2]
    have h3 := mul_le_mul_of_nonneg_right h1 ht.le
    rw [add_mul, div_mul_cancel₀ _ ht.ne'] at h3
    have h5 : 0 ≤ t^2-16 := by nlinarith
    have hh : t^2*(2-δ-16*ε) ≤ 0 := by
      rw [saving_identity]
      linarith only [h3, sq_nonneg (t-4), mul_nonneg hδ h5]
    by_contra! h
    exact (mul_pos (sq_pos_of_pos ht) (show 0 < 2-δ-16*ε by linarith)).not_ge hh
  · intro h
    refine ⟨4, by norm_num, max_le ?_ (by norm_num)⟩
    linarith

theorem initial_step {R : ℝ} (hr : R ≤ 10) :
    Optimal (profile 5 (1/2) R) (√10) (√10) := by
  apply profile_optimal (by positivity) (by norm_num) _ (by linarith) (by positivity)
  all_goals rw [sq_sqrt (by norm_num)]; norm_num

theorem expensive_recomputation :
    Optimal (profile 5 (1/2) 12) (√14) (12/√14) := by
  apply at_crossing (by norm_num) (by norm_num) (by norm_num) (by positivity)
  rw [sq_sqrt (by norm_num)]
  norm_num

theorem frequency_target : Optimal (profile 4 (1/2) 12) 4 3 := by
  rw [show (3 : ℝ) = 12/4 by norm_num]
  apply at_crossing <;> norm_num

theorem window_target : Optimal (profile 6 (3/8) 12) 4 3 := by
  apply profile_optimal <;> norm_num

theorem combined_target : Optimal (profile 5 (7/16) 12) 4 3 := by
  rw [show (3 : ℝ) = 12/4 by norm_num]
  apply at_crossing <;> norm_num

theorem advance {R : ℝ} (hr : R ≤ 8) :
    Optimal (profile 4 (1/2) R) (√8) (2 * √2) := by
  apply profile_optimal (by positivity) (by norm_num) _ (by linarith) (by positivity)
  · rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
  · rw [sq_sqrt (by norm_num)]; norm_num

theorem stretch {R : ℝ} (hr : R ≤ 6) :
    Optimal (profile 3 (1/2) R) (√6) (√6) := by
  apply profile_optimal (by positivity) (by norm_num) _ (by linarith) (by positivity)
  all_goals rw [sq_sqrt (by norm_num)]; norm_num

end

#print axioms first_branch
#print axioms at_crossing
#print axioms second_branch
#print axioms saving_identity
#print axioms target_three
#print axioms initial_step
#print axioms expensive_recomputation
#print axioms frequency_target
#print axioms window_target
#print axioms combined_target
#print axioms advance
#print axioms stretch

end ECIdentity.ConstantTargets
