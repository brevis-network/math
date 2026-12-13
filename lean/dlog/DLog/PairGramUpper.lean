import DLog.PairGramBounds

/-!
# Upper bounds for the paired Gaussian parameters

At the old center the two possible values of each affine argument are
zero and minus one. This controls the new minimum and the distance between
the two centers. Coercivity also gives an upper bound for the dual energy.
-/

namespace DLog.PairGram

open Finset Matrix Real
open DLog.AnalyticSums (Pairs)
open DLog.PairCombine (DampingIndex PhaseIndex dampingPoint phasePoint)

variable {d m L C : ℕ} (P : Pairs d m) {T : Fin d → ℝ} {ε τ : ℝ}

theorem pair_upper (τ : ℝ) (j : Fin m) (x y : ℝ) :
    Data.pair ((parameters P).a j) ((parameters P).coupling τ j) x y ≤
      (1 + |τ| / 2) * (x ^ 2 + y ^ 2) := by
  let A := Plackett.A (P.node j)
  let B := Plackett.B (P.node j)
  have ha : A ^ 2 ≤ 1 := by
    exact (le_add_of_nonneg_right (sq_nonneg B)).trans_eq (AnalyticSums.AB_sq (P.node j))
  have hc : -(2 * (τ * P.sign j * A * B) * x * y) ≤ |τ| * ((x ^ 2 + y ^ 2) / 2) := by
    calc
      _ = -(τ * (2 * P.sign j * A * B * x * y)) := by ring
      _ ≤ |τ * (2 * P.sign j * A * B * x * y)| := neg_le_abs _
      _ ≤ _ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (AnalyticSums.cross_term _ _ _ (P.sign_le j)) (abs_nonneg _)
  change A ^ 2 * (x ^ 2 + y ^ 2) - 2 * (τ * P.sign j * A * B) * x * y ≤ _
  linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ x ^ 2 + y ^ 2 by positivity)]

theorem energy_upper (T : Fin d → ℝ) (ε τ : ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ gram P T ε τ *ᵥ x ≤
      (ε + (1 + |τ| / 2)) * ∑ i, (x i / T i) ^ 2 := by
  rw [gram, Data.dot_gram, add_mul]
  refine add_le_add_right ?_ _
  have hu := sum_le_sum (s := univ) fun j _ =>
    pair_upper P τ j (homogeneous P T x ((parameters P).left j))
      (homogeneous P T x ((parameters P).right j))
  rw [← mul_sum] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (homogeneous_sum P T x) (by positivity))

theorem constant_eq (T : Fin d → ℝ) (ε τ : ℝ) : form P T ε τ 0 = constant P τ := by
  rw [form_eq]
  simp

theorem constant_upper (τ : ℝ) : constant P τ ≤ (1 + |τ| / 2) * (d : ℝ) := by
  have hs : (∑ j, (P.left 0 j ^ 2 + P.right 0 j ^ 2)) ≤ (d : ℝ) := by
    rw [P.sum_pair_sq]
    have h (i : Fin d) : P.argument 0 i ^ 2 ≤ 1 := by
      cases h₁ : P.upper i <;> cases h₂ : P.fine i <;>
        simp [Pairs.argument, AnalyticSums.lowerArgument, h₁, h₂]
    simpa using sum_le_sum (s := univ) fun i _ => h i
  rw [← constant_eq P 1 0, form_pairs]
  have hz : scaled (1 : Fin d → ℝ) 0 = 0 := by funext i; simp [scaled]
  rw [zero_mul, zero_add, hz]
  refine le_trans (sum_le_sum fun j _ => pair_upper P τ j _ _) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem center_identity (e : Fin d → ℝ)
    (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) :
    (e - center P T e ε τ) ⬝ᵥ gram P T ε τ *ᵥ (e - center P T e ε τ) +
      offset P T e ε τ = constant P τ := by
  rw [← completed_real P e hT hε hτ, sub_self, constant_eq]

theorem offset_upper_scaled (e : Fin d → ℝ)
    (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) :
    offset P T e ε τ ≤ (1 + |τ| / 2) * (d : ℝ) := by
  apply le_trans _ (constant_upper P τ)
  rw [← center_identity P e hT hε hτ]
  exact le_add_of_nonneg_left
    ((sum_nonneg fun _ _ => sq_nonneg _).trans (energy_le P T hε hτ _))

theorem offset_upper (e : Fin d → ℝ)
    (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) :
    offset P T e ε τ ≤ 2 * (d : ℝ) :=
  (offset_upper_scaled P e hT hε hτ).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

theorem offset_lower_scaled (e : Fin d → ℝ)
    (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) :
    -(3 / 2 * |τ| * (d : ℝ)) ≤ offset P T e ε τ := by
  rw [← at_center P e hT hε hτ]
  let z := scaled T (center P T e ε τ - e)
  have hc := (le_abs_self (τ * P.crossForm z)).trans
    ((abs_mul τ _).le.trans
      (mul_le_mul_of_nonneg_left (P.crossForm_bound z) (abs_nonneg _)))
  have hs : 0 ≤ ∑ i, z i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have he := mul_le_mul_of_nonneg_right hτ hs
  change _ ≤ P.diagonalForm ε z - τ * P.crossForm z
  linarith [P.diagonalForm_lower hε z]

theorem offset_node_bounds (e : Fin d → ℝ) (hT : ∀ i, 0 < T i)
    (j : DampingIndex L) (k : PhaseIndex C) :
    let δ := offset P T e (dampingPoint j) (phasePoint k)
    (-(3 / 8 * (d : ℝ))) ≤ δ ∧ δ ≤ 9 / 8 * (d : ℝ) := by
  have he : 2 ≤ dampingPoint j := AnalyticSums.damping_node_ge _ j
  have ht : |phasePoint k| ≤ 1 / 4 := by
    rw [abs_of_nonneg (phasePoint_mem k).1]
    exact (phasePoint_mem k).2
  have hm := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) d)
  exact ⟨le_trans (by linarith) (offset_lower_scaled P e hT he (phasePoint_abs k)),
    (offset_upper_scaled P e hT he (phasePoint_abs k)).trans (by linarith)⟩

/-- Squared displacement in the original window coordinates. -/
theorem center_distance (e : Fin d → ℝ)
    (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) :
    (∑ i, ((e i - center P T e ε τ i) / T i) ^ 2) ≤ 5 * (d : ℝ) := by
  refine (energy_le P T hε hτ (e - center P T e ε τ)).trans ?_
  have h := (constant_upper P τ).trans
    (mul_le_mul_of_nonneg_right (show 1 + |τ| / 2 ≤ 2 by linarith) (Nat.cast_nonneg _))
  linarith [center_identity P e hT hε hτ, offset_lower P e hT hε hτ]

/-- The inverse matrix has dual energy bounded by the original widths. -/
theorem inverse_energy_le (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2)
    (x : Fin d → ℝ) :
    x ⬝ᵥ (gram P T ε τ)⁻¹ *ᵥ x ≤ ∑ i, (T i * x i) ^ 2 := by
  let y := (gram P T ε τ)⁻¹ *ᵥ x
  have hy : gram P T ε τ *ᵥ y = x := by
    unfold y
    rw [mulVec_mulVec, mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (posDef P hT hε hτ).det_pos.ne'), one_mulVec]
  have hl := energy_le P T hε hτ y
  rw [hy, dotProduct_comm y x] at hl
  have hu : 2 * (x ⬝ᵥ y) ≤ ∑ i, (y i / T i) ^ 2 + ∑ i, (T i * x i) ^ 2 := by
    rw [dotProduct, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hi := (hT i).ne'
    have he : y i / T i * (T i * x i) = x i * y i := by field_simp
    nlinarith [sq_nonneg (y i / T i - T i * x i)]
  change x ⬝ᵥ y ≤ _
  linarith

end DLog.PairGram
