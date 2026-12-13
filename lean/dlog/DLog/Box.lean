import DLog.Finest
import DLog.Sparse
import DLog.Enumeration

/-!
# Joining the Gaussian construction to the infinite tensor estimate

The test phase can depend on the entire digit vector. The only hypothesis
on it is a pointwise bound by one. The precision ladder may be stopped at
any level whose individual cost exceeds the total budget.
-/

namespace DLog.Box

noncomputable section

variable {D b J : ℕ}

def basePrecision (b : ℕ) : ℕ := 64 * Nat.clog 2 (b + 1)

def approx (b : ℕ) (z : Fin D → ℤ) (L : Fin D → ℕ)
    (i : Fin D) (j : ℕ) (x : ℤ) : ℂ :=
  Boundary.expansion (2 ^ j * basePrecision b) (z i) (L i) x

def weight (b J : ℕ) (z : Fin D → ℤ) (L : Fin D → ℕ) : (Fin D → ℤ) → ℂ :=
  Sparse.grid (X := fun _ : Fin D => ℤ) (basePrecision b) J b (approx b z L)

theorem precision_pos (hb : 4 ≤ b) : 64 ≤ basePrecision b :=
  Boundary.precision_ge hb le_rfl

theorem exists_cutoff (hb : 4 ≤ b) :
    ∃ J ≤ Nat.clog 2 (b + 1), 0 < J ∧ 64 * b < 2 ^ J * basePrecision b := by
  refine ⟨Nat.clog 2 (b + 1), le_rfl, Nat.clog_pos (by decide) (by omega), ?_⟩
  have h := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) (b + 1)) (precision_pos hb)
  omega

theorem coordinate (hb : 4 ≤ b) (z : Fin D → ℤ) (L : Fin D → ℕ)
    (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ 2 ^ b) (i : Fin D) (j : ℕ) :
    let I := Boundary.interval (z i) (L i)
    Summable (fun x => ‖Sparse.indicator I x - approx b z L i j x‖) ∧
      (∑' x, ‖Sparse.indicator I x - approx b z L i j x‖) ≤
        I.card * (1 / 2 : ℝ) ^ (2 ^ (j + 1) * basePrecision b) := by
  let m := 2 ^ j * basePrecision b
  have hm : basePrecision b ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
  have h := Boundary.expansion_error hb hm (hL i) (hmax i) (z i)
  have e (x : ℤ) :
      ‖Sparse.indicator (Boundary.interval (z i) (L i)) x - approx b z L i j x‖ =
        |Boundary.expansion m (z i) (L i) x - Boundary.target (z i) (L i) x| := by
    have cast : Sparse.indicator (Boundary.interval (z i) (L i)) x =
        (Boundary.target (z i) (L i) x : ℂ) := by
      simp [Sparse.indicator, Boundary.target, apply_ite]
    rw [cast, norm_sub_rev]
    change ‖(Boundary.expansion m (z i) (L i) x : ℂ) - _‖ = _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have heq : 2 ^ (j + 1) * basePrecision b = 2 * m := by
    unfold m
    rw [pow_succ]
    ring
  dsimp only
  simp only [e, heq, Boundary.card_interval, one_div, inv_pow]
  exact h

theorem error_budget (hD : D ≤ 2 * b) (L : Fin D → ℕ)
    (hvol : ∏ i, L i ≤ 2 ^ (2 * b)) :
    (4 : ℝ) ^ D * (∏ i, (L i : ℝ)) * (1 / 2 : ℝ) ^ (32 * b) ≤
      (1 / 2 : ℝ) ^ (26 * b) := by
  have hl : (∏ i, (L i : ℝ)) ≤ (2 : ℝ) ^ (2 * b) := by exact_mod_cast hvol
  have hd : (4 : ℝ) ^ D ≤ (2 : ℝ) ^ (4 * b) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hd hl (by positivity) (by positivity))
    (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (32 * b))).trans ?_
  rw [← pow_add, show 32*b = (4*b+2*b) + 26*b by omega, pow_add (1 / 2 : ℝ), ← mul_assoc,
    ← mul_pow]
  norm_num

/-- All interval approximations in this theorem are the concrete finite
Gaussian expansions, including the parity-corrected dyadic mask. -/
theorem sum_error (hb : 4 ≤ b) (hD : D ≤ 2 * b) (hJ : 0 < J)
    (hcut : 64 * b < 2 ^ J * basePrecision b)
    (z : Fin D → ℤ) (L : Fin D → ℕ) (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ 2 ^ b)
    (hvol : ∏ i, L i ≤ 2 ^ (2 * b)) (phase : (Fin D → ℤ) → ℂ)
    (hp : ∀ x, ‖phase x‖ ≤ 1) :
    let I := fun i => Boundary.interval (z i) (L i)
    let G := weight b J z L
    Summable (fun x => ‖phase x * G x‖) ∧
      ‖(∑ x ∈ Fintype.piFinset I, phase x) - ∑' x, phase x * G x‖ ≤
        (1 / 2 : ℝ) ^ (26 * b) := by
  have hm : 2 ≤ basePrecision b := le_trans (by decide) (precision_pos hb)
  have h := Sparse.integer_box_bound hm hJ hcut (fun i => Boundary.interval (z i) (L i))
    (approx b z L) (fun i j _ => coordinate hb z L hL hmax i j) phase hp
  refine ⟨h.2.2.1, h.2.2.2.trans ?_⟩
  simp only [Boundary.card_interval]
  exact error_budget hD L hvol

/-- Supply the one-dimensional analytic bound used by the enumeration module. -/
theorem gaussianMass : Enumeration.GaussianMass := by
  intro w hw c
  exact ⟨Gaussian.G_summable hw c, Gaussian.G_mass hw c⟩

end
end DLog.Box
