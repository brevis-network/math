import PauliBasic

/-!
# Cyclic amplification

A step doubles the size bound on every label except the chosen one,
which is fixed. Induction on the set of labels already chosen gives
one full rotation. Iterating whole rotations sums all error terms.
-/

namespace Pauli

open Finset

variable {ι A : Type} {D : A → ℝ} {f : (ι → A) → ℝ} {C : ℝ}

/-- A local doubling argument with one fixed component. -/
def StepRule (D : A → ℝ) (f : (ι → A) → ℝ) (C : ℝ) : Prop :=
  ∀ (U : ι → A) (R : ℝ), (∀ t, D (U t) ≤ R) → ∀ j : ι,
    ∃ V : ι → A, V j = U j ∧ (∀ t, D (V t) ≤ 2 * D (U t)) ∧
      f U ≤ f V / 2 + C * R^2

/-- Perform one step for each label in `S`. Every label in that
set enjoys the factor of two improvement, regardless of the order. -/
theorem StepRule.partial_cycle (step : StepRule D f C) (U : ι → A) (R : ℝ)
    (hU : ∀ t, D (U t) ≤ R) (S : Finset ι) :
    ∃ V : ι → A, (∀ t, D (V t) ≤ R * 2^S.card) ∧
      (∀ t ∈ S, 2 * D (V t) ≤ R * 2^S.card) ∧
      f U ≤ f V / 2^S.card + C * R^2 * (2^S.card - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨U, by simpa, by simp, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨V, hV, hs, hcost⟩ := ih
    obtain ⟨W, hfix, hW, hnext⟩ := step V _ hV j
    rw [card_insert_of_notMem hj]
    refine ⟨W, ?_, ?_, ?_⟩
    · intro t
      rw [pow_succ]
      linarith only [hW t, hV t]
    · intro t ht
      rw [pow_succ]
      rcases mem_insert.mp ht with rfl | ht
      · rw [hfix]
        linarith only [hV t]
      · linarith only [hW t, hs t ht]
    · calc
        _ ≤ f V / 2^S.card + C * R^2 * (2^S.card - 1) := hcost
        _ ≤ (f W / 2 + C * (R * 2^S.card)^2) / 2^S.card +
            C * R^2 * (2^S.card - 1) := by gcongr
        _ = _ := by rw [pow_succ]; field_simp; ring

variable [Fintype ι]

theorem StepRule.cycle (step : StepRule D f C) (ha : 1 ≤ Fintype.card ι)
    (U : ι → A) (R : ℝ) (hU : ∀ t, D (U t) ≤ R) :
    ∃ V : ι → A, (∀ t, D (V t) ≤ R * 2^(Fintype.card ι - 1)) ∧
      f U ≤ f V / 2^Fintype.card ι + C * R^2 * (2^Fintype.card ι - 1) := by
  obtain ⟨V, _, hs, hcost⟩ := step.partial_cycle U R hU univ
  rw [card_univ] at hs hcost
  refine ⟨V, ?_, hcost⟩
  intro t
  have h := hs t (mem_univ _)
  have he : (2:ℝ)^Fintype.card ι = 2^(Fintype.card ι - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel ha]
  rw [he] at h
  linarith only [h]

/-- Exact accumulated bound for any number of rotations, including zero. -/
theorem StepRule.iterate (step : StepRule D f C) (ha : 2 ≤ Fintype.card ι)
    (hmax : ∀ (U : ι → A) (R : ℝ), (∀ t, D (U t) ≤ R) → f U ≤ Fintype.card ι * R)
    (U : ι → A) (R : ℝ) (hU : ∀ t, D (U t) ≤ R) (m : ℕ) :
    f U ≤ (Fintype.card ι:ℝ) * R / 2^m + C * R^2 * ((2:ℝ)^Fintype.card ι - 1) *
      (∑ i ∈ range m, ((2:ℝ)^(Fintype.card ι - 2))^i) := by
  induction m generalizing U R with
  | zero => simpa using hmax U R hU
  | succ m ih =>
    obtain ⟨V, hV, hcost⟩ := step.cycle (by omega) U R hU
    have hb := ih V _ hV
    have h₁ : (2:ℝ)^(Fintype.card ι - 1) = 2^(Fintype.card ι - 2) * 2 := by
      rw [← pow_succ, show Fintype.card ι - 2 + 1 = Fintype.card ι - 1 by omega]
    have h₂ : (2:ℝ)^Fintype.card ι = 2^(Fintype.card ι - 2) * 4 := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add, Nat.sub_add_cancel ha]
    refine hcost.trans ((add_le_add
      (div_le_div_of_nonneg_right hb (by positivity)) le_rfl).trans_eq ?_)
    rw [sum_range_succ', pow_succ (2:ℝ) m]
    simp only [pow_succ' ((2:ℝ)^(Fintype.card ι - 2)), ← Finset.mul_sum, pow_zero, h₁, h₂]
    field_simp
    ring

end Pauli
