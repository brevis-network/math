import PauliProjection

/-!
# Conditional sampling of an orthogonal phase

The nonzero translation is uniform and the phase is then uniform in
its orthogonal hyperplane. Equal fibre cardinalities identify this
experiment with the uniform distribution on the admissible pairs.
-/

noncomputable section

namespace Pauli

open scoped BigOperators
open Classical Finset

variable {K J : Type} [Field K] [Fintype K] [Fintype J]

local notation "X" => (J → K)

def directions (K J : Type) [Field K] [Fintype K] [Fintype J] : Finset (J → K) :=
  univ.filter (· ≠ 0)

def phases (v : X) : Finset X := univ.filter (fun u => u ⬝ᵥ v = 0)

@[simp] theorem mem_directions (v : X) : v ∈ directions K J ↔ v ≠ 0 := by
  simp [directions]

@[simp] theorem mem_phases (v u : X) : u ∈ phases v ↔ u ⬝ᵥ v = 0 := by
  simp [phases]

theorem sum_good (f : X × X → ℝ) :
    ∑ x ∈ good K J, f x = ∑ v ∈ directions K J, ∑ u ∈ phases v, f (v,u) := by
  rw [good, sum_filter, Fintype.sum_prod_type, directions, sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases hv : v = 0
  · simp [hv]
  · simp only [hv, ne_eq, not_false_eq_true, true_and, if_true, phases, sum_filter]

private theorem card_phases (v : X) (hv : v ∈ directions K J) :
    ((phases v).card : ℝ) * (Fintype.card K : ℝ) = (Fintype.card X : ℝ) := by
  unfold phases
  rw [← Fintype.card_subtype]
  exact_mod_cast card_perp v ((mem_directions _).mp hv)

private theorem card_directions :
    ((good K J).card : ℝ) * (Fintype.card K : ℝ) =
      ((directions K J).card : ℝ) * (Fintype.card X : ℝ) := by
  rw [directions, filter_ne', card_erase_of_mem (mem_univ _), card_univ]
  exact_mod_cast card_good K J

/-- Rewriting from the exact conditional law to the uniform-event law. -/
theorem sample_eq_good [Nonempty J] (f : X × X → ℝ) :
    (𝔼 v ∈ directions K J, 𝔼 u ∈ phases v, f (v,u)) = (𝔼 x ∈ good K J, f x) := by
  have hK : 0 < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hX : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hG : 0 < ((good K J).card : ℝ) :=
    pos_of_mul_pos_right ((Nat.cast_pos.mpr Fintype.card_pos).trans_le (card_bound K J))
      (by positivity)
  have hD : 0 < ((directions K J).card : ℝ) :=
    pos_of_mul_pos_left ((mul_pos hG hK).trans_eq card_directions) hX.le
  calc
    _ = 𝔼 v ∈ directions K J, (∑ u ∈ phases v, f (v,u)) * (Fintype.card K : ℝ) /
          (Fintype.card X : ℝ) := by
      refine expect_congr rfl fun v hv => ?_
      have hcard := card_phases v hv
      have hP : 0 < ((phases v).card : ℝ) :=
        pos_of_mul_pos_left (hX.trans_eq hcard.symm) hK.le
      rw [expect_eq_sum_div_card, ← hcard]
      field_simp
    _ = _ := by
      rw [← expect_div, ← expect_mul, expect_eq_sum_div_card, ← sum_good,
        expect_eq_sum_div_card]
      field_simp
      rw [mul_assoc, mul_assoc, mul_comm (Fintype.card K : ℝ), card_directions]

end Pauli
