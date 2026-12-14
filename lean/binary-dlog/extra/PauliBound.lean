import PauliDefect
import PauliIntersection
import PauliCycle
import PauliNumeric

/-!
# Loss bound for an irreducible projective action

All estimates through `defect_bound` are unconditional averages on
the full direction space. Only the last argument restricts the sample.
-/

namespace Pauli

open scoped BigOperators
open Finset

variable {K H F E : Type} [Field F] [AddCommGroup E] [Module F E]
  [FiniteDimensional F E] [Nontrivial E] [Field K] [Fintype K]
  [AddCommGroup H] [Fintype H] [Module K H]
  (g : H → E ≃ₗ[F] E) (hp : ProjectiveLaw g) (hi : NoInvariant g)

include hp hi in
/-- A joint shear gives one step of the rotation argument. -/
theorem defect_step :
    StepRule rdim (defect (K := K) g)
      (((Fintype.card K : ℝ) - 1) / (2 * (Module.finrank F E : ℝ))) := by
  classical
  intro U R hU j
  obtain ⟨y, hy⟩ := common_shift g U (fun A => intersection_bound g hp hi A A) j
  let W := shear g U j y
  refine ⟨U ⊔ W, ?_, ?_, ?_⟩
  · simp [W, shear_fixed g U hp]
  · intro t
    apply (rdim_sup_le (U t) (W t)).trans
    simp only [W, shear, rdim_act, two_mul, le_refl]
  · have hsup := defect_supermodular g U W
    rw [show defect g W = defect g U from defect_shear g U hp j y] at hsup
    have hsum : defect g (U ⊓ W) ≤ ((Fintype.card K : ℝ) - 1) *
        (R ^ 2 / (Module.finrank F E : ℝ)) := by
      refine hy.trans ?_
      have hcount : ((univ.erase j).card : ℝ) = (Fintype.card K : ℝ) - 1 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos,
          Nat.cast_one]
      rw [← hcount, ← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro t _
      rw [← sq]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (rdim_nonneg _) (hU t) 2) (Nat.cast_nonneg _)
    calc
      _ ≤ defect g (U ⊔ W) / 2 + ((Fintype.card K : ℝ) - 1) *
          (R ^ 2 / (Module.finrank F E : ℝ)) / 2 := by linarith only [hsup, hsum]
      _ = _ := by ring

include hp hi in
/-- Unconditional loss for any family bounded by the same rank.
The label field can have any cardinality at least four. -/
theorem defect_bound (ha : 4 ≤ Fintype.card K) (U : K → Submodule F E) (R : ℝ)
    (hU : ∀ t, rdim (U t) ≤ R) (hR : R ≤ (Module.finrank F E : ℝ)) :
    defect g U ≤ 5 * (Fintype.card K : ℝ) * R *
      (R / (Module.finrank F E : ℝ)) ^ (1 / ((Fintype.card K : ℝ) - 1)) := by
  have hr := (rdim_nonneg _).trans (hU 0)
  have hN : 0 < (Module.finrank F E : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨m, hm⟩ := numeric_bound ha hr hN hR
  exact ((defect_step (K := K) g hp hi).iterate (by omega) (fun U => defect_le g U)
    U R hU m).trans hm

/-- If an event has mass at least `1/(2b)`, then the conditional
average of a nonnegative function divided by `b` is at most twice
its unconditional average. -/
theorem restrict_mean {ι : Type} [Fintype ι] [Nonempty ι]
    (S : Finset ι) (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) (b : ℝ) (hb : 0 < b)
    (hcard : (Fintype.card ι : ℝ) ≤ 2 * b * (S.card : ℝ)) :
    (𝔼 x ∈ S, f x / b) ≤ 2 * (𝔼 x, f x) := by
  have hu : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs : 0 < (S.card : ℝ) := pos_of_mul_pos_right (hu.trans_le hcard) (by positivity)
  rw [← expect_div, expect_eq_sum_div_card, div_le_iff₀ hb, div_le_iff₀ hs]
  calc
    _ ≤ ∑ x, f x := sum_le_univ_sum_of_nonneg hf
    _ = (Fintype.card ι : ℝ) * (𝔼 x, f x) := (Fintype.card_mul_expect f).symm
    _ ≤ (2 * b * (S.card : ℝ)) * (𝔼 x, f x) :=
      mul_le_mul_of_nonneg_right hcard (expect_nonneg fun x _ => hf x)
    _ = _ := by ring

include hp hi in
/-- The form used for a signed projection or a restriction of it.
The equality of losses is needed only on the conditioning event. -/
theorem conditioned_bound (ha : 4 ≤ Fintype.card K) (V : Submodule F E)
    (S : Finset H) (hS : (Fintype.card H : ℝ) ≤ 2 * (Fintype.card K : ℝ) * S.card)
    (loss : H → ℝ)
    (he : ∀ x ∈ S, loss x = gap g (fun _ : K => V) x / (Fintype.card K : ℝ)) :
    (𝔼 x ∈ S, loss x) ≤ 10 * (Fintype.card K : ℝ) * rdim V *
      (rdim V / (Module.finrank F E : ℝ)) ^ (1 / ((Fintype.card K : ℝ) - 1)) := by
  have h := defect_bound g hp hi ha (fun _ => V) _ (fun _ => le_rfl) (rdim_le V)
  rw [expect_congr rfl he]
  refine (restrict_mean S _ (gap_nonneg g (fun _ : K => V))
    _ (Nat.cast_pos.mpr Fintype.card_pos) hS).trans ?_
  unfold defect at h
  linarith only [h]

end Pauli
