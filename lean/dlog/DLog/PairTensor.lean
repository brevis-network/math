import DLog.PairInterval

/-!
# Tensor error for the paired interval approximation

Replace the factors one by one, bounding every unchanged factor by twice
its interval length. This keeps the actual product of the side lengths in
the estimate and allows characters depending on the entire lattice point.
-/

noncomputable section

namespace DLog.PairTensor

open Finset DLog.Sparse DLog.Precision
open DLog.PairProducts (m)
open DLog.PairInterval (approx)
open DLog.Boundary (interval)

variable {d b : ℕ}

private abbrev Factors (d : ℕ) := Fin d → ℤ → ℂ

private def blend (F G : Factors d) (k : ℕ) (j : Fin d) : ℤ → ℂ :=
  if j.val < k then G j else F j

private def increment (F G : Factors d) (i j : Fin d) (x : ℤ) : ℂ :=
  if i = j then F j x - G j x else blend F G i.val j x

private theorem replace_one (F G : Factors d) (i : Fin d) (x : Fin d → ℤ) :
    tensor (X := fun _ => ℤ) (blend F G i.val) x -
      tensor (X := fun _ => ℤ) (blend F G (i.val + 1)) x =
    tensor (X := fun _ => ℤ) (increment F G i) x := by
  rw [sub_eq_iff_eq_add]
  symm
  apply prod_add_prod_eq (mem_univ i)
  · simp [increment, blend]
  · intro j _ hj
    simp only [increment, if_neg (Ne.symm hj)]
  · intro j _ hj
    simp only [blend, show j.val < i.val + 1 ↔ j.val < i.val by omega]

private theorem tensor_diff (F G : Factors d) (x : Fin d → ℤ) :
    tensor (X := fun _ => ℤ) F x - tensor (X := fun _ => ℤ) G x =
      ∑ i, tensor (X := fun _ => ℤ) (increment F G i) x := by
  let v := fun k => tensor (X := fun _ => ℤ) (blend F G k) x
  simp_rw [← replace_one]
  change _ = ∑ i : Fin d, (v i.val - v (i.val + 1))
  rw [Fin.sum_univ_eq_sum_range (fun k => v k - v (k + 1)), Finset.sum_range_sub']
  simp [v, tensor, blend]

/-- Tensor comparison for a coordinatewise relative error budget. -/
theorem tensor_l1 (F G : Factors d) (B : Fin d → ℝ) (e : ℝ)
    (hf : ∀ i, L1Bound (F i) (B i)) (hg : ∀ i, L1Bound (G i) (B i))
    (he : ∀ i, L1Bound (fun x => F i x - G i x) (e * B i)) :
    L1Bound (fun x => tensor (X := fun _ => ℤ) F x - tensor (X := fun _ => ℤ) G x)
      (d * (e * ∏ i, B i)) := by
  have hi (i : Fin d) :
      L1Bound (tensor (X := fun _ => ℤ) (increment F G i)) (e * ∏ j, B j) := by
    let U := fun j => (if i = j then e else 1) * B j
    have hv : ∏ j, U j = e * ∏ j, B j := by
      simp only [U, prod_mul_distrib]
      simp
    rw [← hv]
    refine l1Bound_tensor (X := fun _ => ℤ) _ _ fun j => ?_
    unfold increment
    by_cases hij : i = j
    · subst j
      simpa only [U, if_true] using he i
    · simp only [U, if_neg hij, one_mul]
      by_cases h : j.val < i.val
      · simpa only [blend, if_pos h] using hg j
      · simpa only [blend, if_neg h] using hf j
  simp only [tensor_diff]
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    l1Bound_sum univ (fun i => tensor (X := fun _ => ℤ) (increment F G i))
      (fun _ => e * ∏ j, B j) (fun i _ => hi i)

/-- Error before the outer summation over the ball. -/
def error (b : ℕ) (L : Fin d → ℕ) : ℝ :=
  d * (eps (m b) * ∏ i, (2 : ℝ) * L i)

/-- The full product of the finest intervals. -/
def weight (b : ℕ) (z : Fin d → ℤ) (L : Fin d → ℕ) (x : Fin d → ℤ) : ℂ :=
  ∏ i, approx b (z i) (L i) (x i)

/-- For each fixed point of the outer ball the character may be arbitrary
as long as its norm is at most one. -/
theorem phase_error (b : ℕ) (z : Fin d → ℤ) {L : Fin d → ℕ} (hl : ∀ i, 0 < L i)
    (χ : (Fin d → ℤ) → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1) :
    Summable (fun x => ‖χ x * weight b z L x‖) ∧
    ‖(∑ x ∈ Fintype.piFinset (fun i => interval (z i) (L i)), χ x) -
      ∑' x, χ x * weight b z L x‖ ≤ error b L := by
  let I := fun i => interval (z i) (L i)
  let F := fun i => indicator (I i)
  let G := fun i => approx b (z i) (L i)
  let B := fun i => 2 * (L i : ℝ)
  have hp (i) : 1 ≤ (L i : ℝ) := by exact_mod_cast hl i
  have hf (i) : L1Bound (F i) (L i) := by
    simpa only [I, Boundary.card_interval] using indicator_bound (I i)
  have he (i) : L1Bound (fun x => F i x - G i x) (eps (m b)) :=
    PairInterval.approx_l1 _ _ (hl i)
  have h₁ (i) : L1Bound (F i) (B i) := (hf i).mono (by unfold B; linarith [hp i])
  have h₂ (i) : L1Bound (G i) (B i) := by
    have h := (hf i).sub (he i)
    simp only [sub_sub_cancel] at h
    exact h.mono (by unfold B; linarith [hp i, eps_le_one (m b)])
  have h₃ (i) : L1Bound (fun x => F i x - G i x) (eps (m b) * B i) :=
    (he i).mono (le_mul_of_one_le_right (eps_pos _).le (by unfold B; linarith [hp i]))
  have hw := (l1Bound_tensor (X := fun _ => ℤ) F B h₁).phase_error
    (tensor_l1 F G B _ h₁ h₂ h₃) χ hχ
  rw [← box_sum_eq I χ]
  exact ⟨hw.2.1, hw.2.2⟩

/-- Multiplying by the number of ball points leaves the required precision.
Only the box volume is used, without a bound on the largest individual side. -/
theorem budget {N : ℕ} {L : Fin d → ℕ} (hN : N ≤ 2 ^ b) (hd : d ≤ b)
    (hvol : ∏ i, L i ≤ 2 ^ b) : (N : ℝ) * error b L ≤ eps (26 * b) := by
  have hN' : (N : ℝ) ≤ 2 ^ b := by exact_mod_cast hN
  have hd' : (d : ℝ) ≤ 2 ^ b := by exact_mod_cast hd.trans Nat.lt_two_pow_self.le
  have hv : (∏ i, (2 : ℝ) * L i) ≤ 2 ^ (2 * b) := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, two_mul, pow_add]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hd) (by exact_mod_cast hvol)
      (by positivity) (by positivity)
  have hp : eps (m b) ≤ eps (b + b + 2 * b + 26 * b) := by
    apply eps_anti
    unfold PairProducts.m
    omega
  calc
    _ = ((N : ℝ) * d * (∏ i, (2 : ℝ) * L i)) * eps (m b) := by unfold error; ring
    _ ≤ (2 ^ b * 2 ^ b * 2 ^ (2 * b)) * eps (b + b + 2 * b + 26 * b) := by
      have hnd := mul_le_mul hN' hd' (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul hnd hv (by positivity) (by positivity)) hp
        (eps_pos _).le (by positivity)
    _ = eps (26 * b) := by
      rw [← pow_add, ← pow_add, eps, eps, pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]
      norm_num

end DLog.PairTensor
