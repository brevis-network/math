import PauliBound
import PauliSampling
import PauliTwo

/-!
# Signed line sums over a shared direction

The coefficient field has characteristic different from two. Directions
and character labels are indexed by the finite binary field. Both the
normalized projector and the sum on a chosen complement satisfy the same
mean rank loss bound. The displayed expectations specify all three draws.
-/

namespace Pauli

open scoped BigOperators
open Classical

variable {K F J : Type} [Field K] [Fintype K] [CharP K 2] [Fintype J]
    [Field F] [NeZero (2 : F)]

local notation "X" => (J → K)
local notation "a" => (Fintype.card K : ℝ)
local notation "N" => ((Fintype.card K : ℝ) ^ Fintype.card J)

/-- The unconditional intersection estimate for translation and modulation. -/
theorem walsh_intersection (A B : Submodule F (X → F)) :
    (𝔼 y, rdim (A ⊓ act (walsh F) y B)) ≤ rdim A * rdim B / N := by
  simpa only [Module.finrank_pi, Fintype.card_fun, Nat.cast_pow] using
    intersection_bound (walsh F) (walsh_projective K F J) (walsh_noInvariant K F J) A B

/-- The unconditional direct-sum deficit for a single shared direction. -/
theorem walsh_defect (ha : 4 ≤ Fintype.card K) (V : Submodule F (X → F)) :
    defect (walsh F) (fun _ : K => V) ≤ 5 * a * rdim V * (rdim V / N) ^ (1 / (a - 1)) := by
  simpa only [Module.finrank_pi, Fintype.card_fun, Nat.cast_pow] using
    defect_bound (walsh F) (walsh_projective K F J) (walsh_noInvariant K F J)
      ha (fun _ => V) _ (fun _ => le_rfl) (rdim_le V)

variable [Nonempty J]

/-- Inequality (1) for the normalized projectors. The two outer averages
are uniform on nonzero translations and then on orthogonal phases. -/
theorem expected_loss (ha : 4 ≤ Fintype.card K) (V : Submodule F (X → F)) :
    (𝔼 v ∈ directions K J, 𝔼 u ∈ phases v, 𝔼 l : K,
      (rdim V - rdim (V.map (project F (v,u) l)))) ≤
      10 * a * rdim V * (rdim V / N) ^ (1 / (a - 1)) := by
  let L : X × X → ℝ := fun x => 𝔼 l : K, (rdim V - rdim (V.map (project F x l)))
  refine (sample_eq_good L).trans_le ?_
  simpa only [Module.finrank_pi, Fintype.card_fun, Nat.cast_pow] using
    conditioned_bound (walsh F) (walsh_projective K F J) (walsh_noInvariant K F J)
      ha V (good K J) (card_bound K J) L (loss_eq V)

/-- A sharper estimate for the two labels zero and one. -/
theorem expected_loss_two (ha : Fintype.card K = 2) (V : Submodule F (X → F)) :
    (𝔼 v ∈ directions K J, 𝔼 u ∈ phases v, 𝔼 l : K,
      (rdim V - rdim (V.map (project F (v,u) l)))) ≤
      2 * (rdim V * rdim V / N) := by
  let L : X × X → ℝ := fun x => 𝔼 l : K, (rdim V - rdim (V.map (project F x l)))
  refine (sample_eq_good L).trans_le ?_
  have h := defect_two (walsh F) (walsh_projective K F J) (walsh_noInvariant K F J) ha V
  rw [Finset.expect_congr rfl (show ∀ x ∈ good K J,
    L x = gap (walsh F) (fun _ : K => V) x / a from loss_eq V)]
  refine (restrict_mean (good K J) _ (gap_nonneg (walsh F) (fun _ : K => V))
    a (Nat.cast_pos.mpr Fintype.card_pos) (card_bound K J)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [defect, Module.finrank_pi, Fintype.card_fun, Nat.cast_pow] using h

/-- Inequality (1) on every finite label field of characteristic two. -/
theorem expected_loss_all (V : Submodule F (X → F)) :
    (𝔼 v ∈ directions K J, 𝔼 u ∈ phases v, 𝔼 l : K,
      (rdim V - rdim (V.map (project F (v,u) l)))) ≤
      10 * a * rdim V * (rdim V / N) ^ (1 / (a - 1)) := by
  rcases binary_card K with ha | ha
  · refine (expected_loss_two ha V).trans ?_
    rw [show (1:ℝ) / (a - 1) = 1 by norm_num [ha], Real.rpow_one, mul_div_assoc, ← mul_assoc]
    have hr := rdim_nonneg V
    gcongr
    norm_num [ha]
  · exact expected_loss ha V

omit [Nonempty J] in
theorem fold_loss_equal (V : Submodule F (X → F))
    (W : X → Submodule K X) (hW : ∀ v, v ≠ 0 → IsCompl (W v) (K ∙ v)) :
    (𝔼 v ∈ directions K J, 𝔼 u ∈ phases v, 𝔼 l : K,
      (rdim V - rdim (V.map (foldMap F (W v) (v,u) l)))) =
    (𝔼 v ∈ directions K J, 𝔼 u ∈ phases v, 𝔼 l : K,
      (rdim V - rdim (V.map (project F (v,u) l)))) := by
  refine Finset.expect_congr rfl fun v hv => Finset.expect_congr rfl fun u hu => ?_
  have h := (mem_directions _).mp hv
  have hg : (v,u) ∈ good K J := (mem_good _).mpr ⟨h, (mem_phases _ _).mp hu⟩
  rw [fold_loss_eq V (v,u) hg (W v) (hW v h), loss_eq V (v,u) hg]

/-- The actual unnormalized signed line sum, with one output coordinate
per affine line, satisfies the same estimate for every choice of complements. -/
theorem expected_fold_loss (ha : 4 ≤ Fintype.card K) (V : Submodule F (X → F))
    (W : X → Submodule K X) (hW : ∀ v, v ≠ 0 → IsCompl (W v) (K ∙ v)) :
    (𝔼 v ∈ directions K J, 𝔼 u ∈ phases v, 𝔼 l : K,
      (rdim V - rdim (V.map (foldMap F (W v) (v,u) l)))) ≤
      10 * a * rdim V * (rdim V / N) ^ (1 / (a - 1)) :=
  (fold_loss_equal V W hW).trans_le (expected_loss ha V)

/-- The same signed-line estimate including the two-label case. -/
theorem expected_fold_loss_all (V : Submodule F (X → F))
    (W : X → Submodule K X) (hW : ∀ v, v ≠ 0 → IsCompl (W v) (K ∙ v)) :
    (𝔼 v ∈ directions K J, 𝔼 u ∈ phases v, 𝔼 l : K,
      (rdim V - rdim (V.map (foldMap F (W v) (v,u) l)))) ≤
      10 * a * rdim V * (rdim V / N) ^ (1 / (a - 1)) :=
  (fold_loss_equal V W hW).trans_le (expected_loss_all V)

end Pauli
