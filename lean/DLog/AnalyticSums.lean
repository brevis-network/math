import DLog.CauchyInterpolation
import DLog.Plackett
import DLog.Poisson
import DLog.IntegerBall

/-!
# Holomorphic exponential sums for paired quadrature

A summable majorant on an open neighborhood establishes holomorphy.
A second, sharper majorant controls the norm on the interpolation disk.
For the lattice applications the mass bounds come from the shifted
one-dimensional Gaussian estimates and their tensor products.
-/

noncomputable section

namespace DLog.AnalyticSums

open Finset Metric Real CauchyInterpolation

variable {ι X : Type*} {d n b L B : ℕ}

/-! ## Uniform domination on a neighborhood -/

/-- An arbitrary indexed sum of affine exponentials in one complex parameter. -/
def affineSum (c α β : ι → ℂ) (z : ℂ) : ℂ :=
  ∑' i, c i * Complex.exp (α i + z * β i)

section Affine

variable {c α β : ι → ℂ} {U : Set ℂ} {u v : ι → ℝ} {a z : ℂ} {R : ℝ}

theorem affineSum_analytic (hU : IsOpen U) (hu : Summable u)
    (h : ∀ i, ∀ z ∈ U, ‖c i‖ * exp (α i + z * β i).re ≤ u i) :
    AnalyticOnNhd ℂ (affineSum c α β) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  apply Complex.differentiableOn_tsum_of_summable_norm
    (F := fun i z => c i * Complex.exp (α i + z * β i)) hu _ hU
  · simpa only [norm_mul, Complex.norm_exp] using h
  · intro i
    fun_prop

theorem affineSum_norm (hv : Summable v)
    (h : ∀ i, ‖c i‖ * exp (α i + z * β i).re ≤ v i) :
    Summable (fun i => ‖c i * Complex.exp (α i + z * β i)‖) ∧
      ‖affineSum c α β z‖ ≤ ∑' i, v i := by
  have h' : ∀ i, ‖c i * Complex.exp (α i + z * β i)‖ ≤ v i := by
    simpa only [norm_mul, Complex.norm_exp] using h
  have hs := hv.of_nonneg_of_le (fun _ => norm_nonneg _) h'
  exact ⟨hs, (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h' hv)⟩

/-- The two majorants may be different. The one on the larger set need
only be summable, with no quantitative bound on its sum. -/
theorem affineSum_disk (hU : IsOpen U) (hsub : closedBall a R ⊆ U)
    (hu : Summable u) (hwide : ∀ i, ∀ z ∈ U, ‖c i‖ * exp (α i + z * β i).re ≤ u i)
    (hv : Summable v)
    (hsmall : ∀ i, ∀ z ∈ closedBall a R, ‖c i‖ * exp (α i + z * β i).re ≤ v i) :
    AnalyticOnNhd ℂ (affineSum c α β) (closedBall a R) ∧
      ∀ z ∈ closedBall a R,
        Summable (fun i => ‖c i * Complex.exp (α i + z * β i)‖) ∧
        ‖affineSum c α β z‖ ≤ ∑' i, v i :=
  ⟨(affineSum_analytic hU hu hwide).mono hsub,
    fun z hz => affineSum_norm hv (fun i => hsmall i z hz)⟩

end Affine

/-! ## The damping parameter -/

/-- Common damping of a family with nonnegative energies. -/
def damped (c : ι → ℂ) (E : ι → ℝ) : ℂ → ℂ :=
  affineSum c 0 (fun i => ((-π * E i : ℝ) : ℂ))

theorem damped_eq (c : ι → ℂ) (E : ι → ℝ) (z : ℂ) :
    damped c E z = ∑' i, c i * Complex.exp (-(π : ℂ) * z * (E i : ℂ)) := by
  refine tsum_congr fun i => ?_
  simp only [Pi.zero_apply, zero_add, Complex.ofReal_mul, Complex.ofReal_neg]
  ring_nf

private theorem damped_envelope {E : ℝ} {c z : ℂ} {δ : ℝ} (hE : 0 ≤ E)
    (hc : ‖c‖ ≤ exp (π * d) * exp (-π * E / 8)) (hz : -δ ≤ z.re) :
    ‖c‖ * exp (0 + z * ((-π * E : ℝ) : ℂ)).re ≤
      exp (π * d) * exp (-π * E * (1 / 8 - δ)) := by
  simp only [zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hz (mul_nonneg pi_pos.le hE)]

/-- On the larger half-plane `Re z > -3/32` there is still Gaussian
decay of rate `π/32`. The closed disk of interest retains rate `π/16`. -/
theorem damped_disk {c : ι → ℂ} {E : ι → ℝ} (hE : ∀ i, 0 ≤ E i)
    (hc : ∀ i, ‖c i‖ ≤ exp (π * d) * exp (-π * E i / 8))
    (hw : Summable (fun i => exp (-π * E i / 32))) :
    AnalyticOnNhd ℂ (damped c E) (closedBall 2 (33 / 16)) ∧
      ∀ z ∈ closedBall (2 : ℂ) (33 / 16),
        ‖damped c E z‖ ≤ exp (π * d) * ∑' i, exp (-π * E i / 16) := by
  let U : Set ℂ := {z | -(3 / 32 : ℝ) < z.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hre (z : ℂ) (hz : z ∈ closedBall (2 : ℂ) (33 / 16)) : -(1 / 16 : ℝ) ≤ z.re := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans hz)).1
    rw [Complex.sub_re, Complex.re_ofNat] at hl
    linarith
  have hsub : closedBall (2 : ℂ) (33 / 16) ⊆ U := by
    intro z hz
    exact lt_of_lt_of_le (by norm_num : -(3 / 32 : ℝ) < -(1 / 16)) (hre z hz)
  have hs : Summable (fun i => exp (-π * E i / 16)) := by
    refine hw.of_nonneg_of_le (fun _ => (exp_pos _).le) fun i => ?_
    rw [exp_le_exp]
    linarith [mul_nonneg pi_pos.le (hE i)]
  have hwide (i : ι) (z : ℂ) (hz : z ∈ U) :
      ‖c i‖ * exp (0 + z * ((-π * E i : ℝ) : ℂ)).re ≤
        exp (π * d) * exp (-π * E i / 32) := by
    simpa only [show ∀ x : ℝ, x * (1 / 8 - 3 / 32) = x / 32 from fun x => by ring]
      using damped_envelope (δ := 3 / 32) (hE i) (hc i) (le_of_lt hz)
  have hsmall (i : ι) (z : ℂ) (hz : z ∈ closedBall (2 : ℂ) (33 / 16)) :
      ‖c i‖ * exp (0 + z * ((-π * E i : ℝ) : ℂ)).re ≤
        exp (π * d) * exp (-π * E i / 16) := by
    simpa only [show ∀ x : ℝ, x * (1 / 8 - 1 / 16) = x / 16 from fun x => by ring]
      using damped_envelope (δ := 1 / 16) (hE i) (hc i) (hre z hz)
  have h := affineSum_disk (c := c) (α := 0) (β := fun i => ((-π * E i : ℝ) : ℂ))
    hopen hsub (hw.mul_left (exp (π * d))) hwide (hs.mul_left (exp (π * d))) hsmall
  refine ⟨h.1, fun z hz => ?_⟩
  exact ((h.2 z hz).2).trans_eq tsum_mul_left

/-! ## A common complex parameter in the quadratic cross terms -/

/-- The real quantities `A i` and `V i` are the two parts of `Q_z = A - z V`. -/
def coupled (c : ι → ℂ) (A V : ι → ℝ) : ℂ → ℂ :=
  affineSum c (fun i => ((-π * A i : ℝ) : ℂ)) (fun i => ((π * V i : ℝ) : ℂ))

theorem coupled_eq (c : ι → ℂ) (A V : ι → ℝ) (z : ℂ) :
    coupled c A V z =
      ∑' i, c i * Complex.exp (-(π : ℂ) * ((A i : ℂ) - z * (V i : ℂ))) := by
  refine tsum_congr fun i => ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_neg]
  ring_nf

/-- A lower bound valid for all real parts in a symmetric interval. -/
theorem coupled_lower {A V E x ρ : ℝ} (hA : 2 * E ≤ A)
    (hV : |V| ≤ 3 / 4 * E + 3 / 2 * d) (hx : |x| ≤ ρ) :
    2 * E - ρ * (3 / 4 * E + 3 / 2 * d) ≤ A - x * V := by
  refine sub_le_sub hA ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul hx hV (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem coupled_envelope {A V E t r : ℝ} {c z : ℂ} (hc : ‖c‖ ≤ 1)
    (hl : E / r - t ≤ A - z.re * V) :
    ‖c‖ * exp (((-π * A : ℝ) : ℂ) + z * ((π * V : ℝ) : ℂ)).re ≤
      exp (π * t) * exp (-π * E / r) := by
  apply (mul_le_of_le_one_left (exp_pos _).le hc).trans
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, ← exp_add, exp_le_exp]
  have ht := mul_le_mul_of_nonneg_left hl pi_pos.le
  rw [mul_sub, ← mul_div_assoc] at ht
  rw [neg_mul π E, neg_div]
  linarith

/-- On the radius-`9/4` disk the lower bound is `5 E / 16 - 27 d / 8`.
On the radius-`2` disk it improves to `E / 2 - 3 d`. Both follow from
real inequalities on the two coefficients of the pencil. -/
theorem coupled_disk {c : ι → ℂ} {A V E : ι → ℝ}
    (hE : ∀ i, 0 ≤ E i) (hc : ∀ i, ‖c i‖ ≤ 1)
    (hA : ∀ i, 2 * E i ≤ A i) (hV : ∀ i, |V i| ≤ 3 / 4 * E i + 3 / 2 * d)
    (hw : Summable (fun i => exp (-π * E i / (16 / 5)))) :
    AnalyticOnNhd ℂ (coupled c A V) (closedBall 0 2) ∧
      ∀ z ∈ closedBall (0 : ℂ) 2,
        ‖coupled c A V z‖ ≤ exp (π * (3 * d)) * ∑' i, exp (-π * E i / 2) := by
  have hs : Summable (fun i => exp (-π * E i / 2)) := by
    refine hw.of_nonneg_of_le (fun _ => (exp_pos _).le) fun i => ?_
    rw [exp_le_exp]
    linarith [mul_nonneg pi_pos.le (hE i)]
  have hwide (i : ι) (z : ℂ) (hz : z ∈ ball (0 : ℂ) (9 / 4)) :
      ‖c i‖ * exp (((-π * A i : ℝ) : ℂ) + z * ((π * V i : ℝ) : ℂ)).re ≤
        exp (π * (27 * d / 8)) * exp (-π * E i / (16 / 5)) := by
    rw [mem_ball, dist_zero_right] at hz
    apply coupled_envelope (hc i)
    linarith [coupled_lower (hA i) (hV i) ((Complex.abs_re_le_norm z).trans hz.le)]
  have hsmall (i : ι) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 2) :
      ‖c i‖ * exp (((-π * A i : ℝ) : ℂ) + z * ((π * V i : ℝ) : ℂ)).re ≤
        exp (π * (3 * d)) * exp (-π * E i / 2) := by
    rw [mem_closedBall, dist_zero_right] at hz
    apply coupled_envelope (hc i)
    linarith [coupled_lower (hA i) (hV i) ((Complex.abs_re_le_norm z).trans hz)]
  have h := affineSum_disk (c := c) (α := fun i => ((-π * A i : ℝ) : ℂ))
    (β := fun i => ((π * V i : ℝ) : ℂ)) isOpen_ball
    (closedBall_subset_ball (by norm_num : (2 : ℝ) < 9 / 4))
    (hw.mul_left (exp (π * (27 * d / 8)))) hwide
    (hs.mul_left (exp (π * (3 * d)))) hsmall
  refine ⟨h.1, fun z hz => ?_⟩
  exact ((h.2 z hz).2).trans_eq tsum_mul_left

/-! ## Lattice energy, summability and mass -/

abbrev Lattice (d : ℕ) := Fin d → ℤ

/-- Centered, rescaled coordinates of the integer vector. -/
def coord (T e : Fin d → ℝ) (y : Lattice d) (i : Fin d) : ℝ :=
  (y i - e i) / T i

def energy (T e : Fin d → ℝ) (y : Lattice d) : ℝ :=
  ∑ i, coord T e y i ^ 2

theorem energy_nonneg (T e : Fin d → ℝ) (y : Lattice d) : 0 ≤ energy T e y :=
  sum_nonneg fun _ _ => sq_nonneg _

section Mass

variable {T : Fin d → ℝ} {r W : ℝ}

theorem gaussian_eq_sample (T e : Fin d → ℝ) (hr : 0 < r) :
    (fun y => exp (-π * energy T e y / r)) =
      Poisson.sample (fun i => √r * T i) e := by
  funext y
  unfold energy coord Poisson.sample Poisson.gauss
  rw [mul_div_assoc, sum_div]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hr.le, div_div, mul_comm (T i ^ 2)]

theorem gaussian_summable (hT : ∀ i, 0 < T i) (e : Fin d → ℝ) (hr : 0 < r) :
    Summable (fun y => exp (-π * energy T e y / r)) := by
  rw [gaussian_eq_sample T e hr]
  exact (Poisson.hasSum_sample (fun i => mul_pos (Real.sqrt_pos.mpr hr) (hT i)) e).summable

/-- The multidimensional estimate is the product of the shifted
one-dimensional bounds, uniformly in all centers. -/
theorem gaussian_mass (hT : ∀ i, 0 < T i) (hW : ∀ i, T i ≤ W)
    (e : Fin d → ℝ) (hr : 0 < r) :
    (∑' y, exp (-π * energy T e y / r)) ≤ (1 + √r * W) ^ d := by
  rw [gaussian_eq_sample T e hr]
  apply (Poisson.mass_sample (fun i => mul_pos (Real.sqrt_pos.mpr hr) (hT i)) e).trans
  calc
    _ ≤ ∏ _i : Fin d, (1 + √r * W) := by
      refine prod_le_prod (fun i _ => ?_) fun i _ => ?_
      · have := hT i
        positivity
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hW i) (sqrt_nonneg _))
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

end Mass

/-! ## Finite outer sums and the two disk bounds -/

/-- A finite outer index, for example the points of the integer ball.
The coefficients may contain both an arbitrary phase and signed windows. -/
def H (S : Finset X) (T e : Fin d → ℝ) (c : X → Lattice d → ℂ) (z : ℂ) : ℂ :=
  ∑ x ∈ S, damped (c x) (energy T e) z

/-- The sum with a common complex multiplier on all cross terms. -/
def Ψ (S : Finset X) (χ : X → Lattice d → ℂ) (A V : Lattice d → ℝ) (z : ℂ) : ℂ :=
  ∑ x ∈ S, coupled (χ x) A V z

private theorem finite_disk {S : Finset X} {a : ℂ} {R M : ℝ} {f : X → ℂ → ℂ}
    (h : ∀ x ∈ S, AnalyticOnNhd ℂ (f x) (closedBall a R) ∧
      ∀ z ∈ closedBall a R, ‖f x z‖ ≤ M) :
    AnalyticOnNhd ℂ (fun z => ∑ x ∈ S, f x z) (closedBall a R) ∧
    ∀ z ∈ closedBall a R, ‖∑ x ∈ S, f x z‖ ≤ S.card * M := by
  refine ⟨S.analyticOnNhd_fun_sum (fun x hx => (h x hx).1), fun z hz => ?_⟩
  simpa only [sum_const, nsmul_eq_mul] using
    norm_sum_le_of_le S (f := fun x => f x z) (n := fun _ => M)
      (fun x hx => (h x hx).2 z hz)

section Disk

variable {S : Finset X} {T : Fin d → ℝ} {W : ℝ}

theorem H_disk (e : Fin d → ℝ) {c : X → Lattice d → ℂ} (hT : ∀ i, 0 < T i)
    (hW : ∀ i, T i ≤ W) (hc : ∀ x ∈ S, ∀ y, ‖c x y‖ ≤ exp (π * d) *
      exp (-π * energy T e y / 8)) :
    AnalyticOnNhd ℂ (H S T e c) (closedBall 2 (33 / 16)) ∧
      ∀ z ∈ closedBall (2 : ℂ) (33 / 16),
        ‖H S T e c z‖ ≤ S.card * (exp π * (1 + 4 * W)) ^ d := by
  apply finite_disk (S := S) (f := fun x => damped (c x) (energy T e))
  intro x hx
  have h := damped_disk (energy_nonneg T e) (hc x hx)
    (gaussian_summable hT e (by norm_num : (0 : ℝ) < 32))
  refine ⟨h.1, fun z hz => (h.2 z hz).trans ?_⟩
  have hm := gaussian_mass hT hW e (by norm_num : (0 : ℝ) < 16)
  rw [show √(16 : ℝ) = 4 by norm_num] at hm
  rw [mul_pow, mul_comm π (d : ℝ), exp_nat_mul]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem Ψ_disk (e : Fin d → ℝ) {χ : X → Lattice d → ℂ} {A V : Lattice d → ℝ}
    (hT : ∀ i, 0 < T i) (hW : ∀ i, T i ≤ W)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1)
    (hA : ∀ y, 2 * energy T e y ≤ A y)
    (hV : ∀ y, |V y| ≤ 3 / 4 * energy T e y + 3 / 2 * d) :
    AnalyticOnNhd ℂ (Ψ S χ A V) (closedBall 0 2) ∧
      ∀ z ∈ closedBall (0 : ℂ) 2,
        ‖Ψ S χ A V z‖ ≤ S.card * (exp (3 * π) * (1 + √2 * W)) ^ d := by
  apply finite_disk (S := S) (f := fun x => coupled (χ x) A V)
  intro x hx
  have h := coupled_disk (energy_nonneg T e) (hχ x hx) hA hV
    (gaussian_summable hT e (by norm_num : (0 : ℝ) < 16 / 5))
  refine ⟨h.1, fun z hz => (h.2 z hz).trans ?_⟩
  rw [mul_pow, show π * (3 * d) = (d : ℝ) * (3 * π) by ring, exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (gaussian_mass hT hW e (by norm_num)) (by positivity)

end Disk

/-! ## Explicit binary bounds -/

/-- The maximum width on the inner side, with binary size `n` and `d` digits. -/
def side (n d : ℕ) : ℝ := 2 ^ (n ⌈/⌉ d)

theorem side_ge_one (n d : ℕ) : 1 ≤ side n d := one_le_pow₀ (by norm_num)

theorem side_pow_le (hd : d ≤ n) : side n d ^ d ≤ 2 ^ (2 * n) := by
  rw [side, ← pow_mul, Nat.ceilDiv_eq_add_pred_div]
  exact pow_le_pow_right₀ (by norm_num) ((Nat.div_mul_le_self _ _).trans (by omega))

private theorem exp_pi_le : exp π ≤ 25 := by
  apply le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) (by norm_num)
  rw [← exp_nat_mul]
  calc
    _ ≤ exp (((16 : ℕ) : ℝ) * 1) := exp_le_exp.mpr (by push_cast; linarith [pi_lt_d2])
    _ ≤ (68 / 25 : ℝ) ^ 16 := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
    _ ≤ _ := by norm_num

private theorem mass_binary {N k : ℕ} {m : ℝ} (hN : N ≤ 2 ^ n)
    (hd : d ≤ n) (hb : n ≤ b) (hm : 0 ≤ m) (hm' : m ≤ 2 ^ k * side n d) :
    N * m ^ d ≤ (2 : ℝ) ^ ((k + 3) * b) := by
  have hn : (N : ℝ) ≤ 2 ^ n := by exact_mod_cast hN
  calc
    _ ≤ (2 : ℝ) ^ n * (2 ^ k * side n d) ^ d :=
      mul_le_mul hn (pow_le_pow_left₀ hm hm' _) (by positivity) (by positivity)
    _ = 2 ^ n * (2 ^ (k * d) * side n d ^ d) := by rw [mul_pow, pow_mul]
    _ ≤ 2 ^ n * (2 ^ (k * d) * 2 ^ (2 * n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (side_pow_le hd)
        (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith [Nat.mul_le_mul_left k (hd.trans hb)]

theorem damping_mass_binary {N : ℕ} (hN : N ≤ 2 ^ n) (hd : d ≤ n) (hb : n ≤ b) :
    (N : ℝ) * (exp π * (1 + 4 * side n d)) ^ d ≤ 2 ^ (10 * b) := by
  have hs := side_ge_one n d
  have hs' : 0 ≤ side n d := by linarith
  apply mass_binary (k := 7) hN hd hb (by positivity)
  apply (mul_le_mul_of_nonneg_right exp_pi_le (by positivity : 0 ≤ 1 + 4 * side n d)).trans
  linarith

theorem phase_mass_binary {N : ℕ} (hN : N ≤ 2 ^ n) (hd : d ≤ n) (hb : n ≤ b) :
    (N : ℝ) * (exp (3 * π) * (1 + √2 * side n d)) ^ d ≤ 2 ^ (20 * b) := by
  have hs := side_ge_one n d
  have hs' : 0 ≤ side n d := by linarith
  apply mass_binary (k := 17) hN hd hb (by positivity)
  have he : exp (3 * π) ≤ 25 ^ 3 := by
    rw [← Nat.cast_ofNat (n := 3), exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_pi_le _
  have hw : √2 * side n d ≤ 2 * side n d :=
    mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr (by norm_num)) hs'
  apply (mul_le_mul he (add_le_add le_rfl hw) (by positivity) (by norm_num)).trans
  linarith

/-! ## The two kinds of window differences -/

private theorem phi_sub (z u : ℝ) :
    Plackett.Φ z - Plackett.Φ u = ∫ y in u..z, exp (-π * y ^ 2) := by
  have h := integrable_exp_neg_mul_sq pi_pos
  exact intervalIntegral.integral_Iic_sub_Iic h.integrableOn h.integrableOn

/-- On the coarse interval the distance from `z` is at most one. -/
theorem coarse_bound (z : ℝ) :
    |Plackett.Φ z - Plackett.Φ (z - 1)| ≤ exp π * exp (-π * z ^ 2 / 8) := by
  have h (y : ℝ) (hy : y ∈ Set.uIoc (z - 1) z) :
      ‖exp (-π * y ^ 2)‖ ≤ exp π * exp (-π * z ^ 2 / 8) := by
    rw [Set.uIoc_of_le (by linarith : z - 1 ≤ z), Set.mem_Ioc] at hy
    have h₁ : (z - y) ^ 2 ≤ 1 := by
      nlinarith [hy.1, hy.2]
    have h₂ : z ^ 2 / 8 - 1 ≤ y ^ 2 := by
      nlinarith [sq_nonneg (2 * y - z), sq_nonneg z]
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left h₂ pi_pos.le]
  rw [phi_sub, ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq
  rw [sub_sub_cancel, abs_one, mul_one]

/-- For a detail window we estimate the oriented interval integral by its
length times `exp (-π z² / 4)`, then absorb the length into the Gaussian. -/
theorem detail_bound (z : ℝ) :
    |Plackett.Φ z - Plackett.Φ (z / 2)| ≤ exp π * exp (-π * z ^ 2 / 8) := by
  have h (y : ℝ) (hy : y ∈ Set.uIoc (z / 2) z) :
      ‖exp (-π * y ^ 2)‖ ≤ exp (-π * z ^ 2 / 4) := by
    have h₂ : z ^ 2 / 4 ≤ y ^ 2 := by
      rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hy) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ z / 2) h₁ 2]
      · nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ -(z / 2)) (neg_le_neg h₂) 2]
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left h₂ pi_pos.le]
  have hlen : |z - z / 2| ≤ exp (π + π * z ^ 2 / 8) := by
    rw [show z - z / 2 = z / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg (|z| - 1), sq_abs z, pi_gt_three,
      mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg z)]
  rw [phi_sub, ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const h).trans
  apply (mul_le_mul_of_nonneg_left hlen (exp_pos _).le).trans_eq
  rw [← exp_add, ← exp_add]
  congr 1
  ring

/-- `fine = true` selects the difference between consecutive scales.
The other choice is the initial coarse interval. -/
def lowerArgument (fine : Bool) (z : ℝ) : ℝ := if fine then z / 2 else z - 1

def window (fine : Bool) (z : ℝ) : ℝ :=
  Plackett.Φ z - Plackett.Φ (lowerArgument fine z)

theorem window_bound (fine : Bool) (z : ℝ) :
    |window fine z| ≤ exp π * exp (-π * z ^ 2 / 8) := by
  cases fine
  · exact coarse_bound z
  · exact detail_bound z

/-- A window group, including its possibly coupled phase. -/
def windowCoeff (T e : Fin d → ℝ) (fine : Fin d → Bool)
    (χ : X → Lattice d → ℂ) (x : X) (y : Lattice d) : ℂ :=
  χ x y * ∏ i, (window (fine i) (coord T e y i) : ℂ)

theorem windowCoeff_bound (T e : Fin d → ℝ) (fine : Fin d → Bool)
    {χ : X → Lattice d → ℂ} {x : X} {y : Lattice d} (hχ : ‖χ x y‖ ≤ 1) :
    ‖windowCoeff T e fine χ x y‖ ≤ exp (π * d) * exp (-π * energy T e y / 8) := by
  rw [windowCoeff, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hχ).trans
  rw [norm_prod]
  calc
    _ ≤ ∏ i, exp π * exp (-π * coord T e y i ^ 2 / 8) := by
      refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact window_bound _ _
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        ← exp_nat_mul, mul_comm (d : ℝ) π, ← exp_sum, ← sum_div, ← mul_sum, energy]

theorem H_windows_eq (S : Finset X) (T e : Fin d → ℝ) (fine : Fin d → Bool)
    (χ : X → Lattice d → ℂ) (z : ℂ) :
    H S T e (windowCoeff T e fine χ) z =
      ∑ x ∈ S, ∑' y : Lattice d,
        χ x y * Complex.exp (-(π : ℂ) * z * (energy T e y : ℂ)) *
          ∏ i, (window (fine i) (coord T e y i) : ℂ) := by
  refine sum_congr rfl fun x _ => ?_
  rw [damped_eq]
  exact tsum_congr fun y => by rw [windowCoeff, mul_right_comm]

/-! ## The actual paired quadratic coefficients -/

theorem AB_sq (v : ℝ) : Plackett.A v ^ 2 + Plackett.B v ^ 2 = 1 := by
  have h : 0 < 1 + v ^ 2 := by positivity
  unfold Plackett.A Plackett.B
  field_simp
  ring

/-- The estimate is uniform in the quadrature node and in both sign choices. -/
theorem cross_term (v u w : ℝ) {σ : ℝ} (hs : |σ| ≤ 1) :
    |2 * σ * Plackett.A v * Plackett.B v * u * w| ≤ (u ^ 2 + w ^ 2) / 2 := by
  have hab : 2 * (|Plackett.A v| * |Plackett.B v|) ≤ 1 := by
    nlinarith [sq_nonneg (|Plackett.A v| - |Plackett.B v|), sq_abs (Plackett.A v),
      sq_abs (Plackett.B v), AB_sq v]
  have huw : |u| * |w| ≤ (u ^ 2 + w ^ 2) / 2 := by
    nlinarith [sq_nonneg (|u| - |w|), sq_abs u, sq_abs w]
  calc
    _ = |σ| * (2 * (|Plackett.A v| * |Plackett.B v|)) * (|u| * |w|) := by
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ 1 * 1 * ((u ^ 2 + w ^ 2) / 2) :=
      mul_le_mul (mul_le_mul hs hab (by positivity) zero_le_one) huw (by positivity)
        (by positivity)
    _ = _ := by ring

/-- The pairing equivalence ensures that every coordinate occurs exactly
once. The two Boolean vectors select the scale type and one of the two
arguments of its cumulative difference. -/
structure Pairs (d m : ℕ) where
  index : (Fin m ⊕ Fin m) ≃ Fin d
  fine : Fin d → Bool
  upper : Fin d → Bool
  node : Fin m → ℝ
  sign : Fin m → ℝ
  sign_le : ∀ j, |sign j| ≤ 1

namespace Pairs

variable {m : ℕ} (P : Pairs d m)

/-- The three possible arguments are `z`, `z - 1`, and `z / 2`. -/
def argument (Z : Fin d → ℝ) (i : Fin d) : ℝ :=
  if P.upper i then Z i else lowerArgument (P.fine i) (Z i)

theorem argument_sq (Z : Fin d → ℝ) (i : Fin d) :
    P.argument Z i ^ 2 ≤ 3 / 2 * Z i ^ 2 + 3 := by
  unfold argument lowerArgument
  split_ifs <;> nlinarith [sq_nonneg (Z i), sq_nonneg (Z i + 2)]

def left (Z : Fin d → ℝ) (j : Fin m) : ℝ := P.argument Z (P.index (.inl j))

def right (Z : Fin d → ℝ) (j : Fin m) : ℝ := P.argument Z (P.index (.inr j))

theorem sum_pair_sq (Z : Fin d → ℝ) :
    ∑ j, (P.left Z j ^ 2 + P.right Z j ^ 2) = ∑ i, P.argument Z i ^ 2 := by
  have h := Fintype.sum_equiv P.index (fun j => P.argument Z (P.index j) ^ 2)
    (fun i => P.argument Z i ^ 2) (fun _ => rfl)
  rw [Fintype.sum_sum_type] at h
  rw [sum_add_distrib]
  exact h

/-- Constant coefficient of the affine family of quadratic forms on
arbitrary real vectors, before restriction to the shifted lattice. -/
def diagonalForm (δ : ℝ) (Z : Fin d → ℝ) : ℝ :=
  δ * (∑ i, Z i ^ 2) + ∑ j, Plackett.A (P.node j) ^ 2 *
    (P.left Z j ^ 2 + P.right Z j ^ 2)

/-- Coefficient multiplied by the common complex parameter and subtracted. -/
def crossForm (Z : Fin d → ℝ) : ℝ :=
  ∑ j, 2 * P.sign j * Plackett.A (P.node j) * Plackett.B (P.node j) *
    P.left Z j * P.right Z j

theorem diagonalForm_lower {δ : ℝ} (hδ : 2 ≤ δ) (Z : Fin d → ℝ) :
    2 * (∑ i, Z i ^ 2) ≤ P.diagonalForm δ Z := by
  unfold diagonalForm
  exact (mul_le_mul_of_nonneg_right hδ (sum_nonneg fun _ _ => sq_nonneg _)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity))

theorem crossForm_bound (Z : Fin d → ℝ) :
    |P.crossForm Z| ≤ 3 / 4 * (∑ i, Z i ^ 2) + 3 / 2 * d := by
  calc
    _ ≤ ∑ j, (P.left Z j ^ 2 + P.right Z j ^ 2) / 2 := by
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun j _ => cross_term _ _ _ (P.sign_le j)
    _ = (∑ i, P.argument Z i ^ 2) / 2 := by rw [← sum_div, sum_pair_sq]
    _ ≤ (∑ i, (3 / 2 * Z i ^ 2 + 3)) / 2 :=
      div_le_div_of_nonneg_right (sum_le_sum fun i _ => P.argument_sq Z i) (by norm_num)
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Both real-part inequalities hold on the full real coordinate space. -/
theorem realPart_bounds {δ : ℝ} (hδ : 2 ≤ δ) (Z : Fin d → ℝ) (z : ℂ) :
    let E := ∑ i, Z i ^ 2
    let Q := (P.diagonalForm δ Z : ℂ) - z * (P.crossForm Z : ℂ)
    (‖z‖ ≤ 2 → E / 2 - 3 * d ≤ Q.re) ∧
    (‖z‖ ≤ 9 / 4 → 5 * E / 16 - 27 * d / 8 ≤ Q.re) := by
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  constructor <;> intro hz <;>
    linarith [coupled_lower (P.diagonalForm_lower hδ Z) (P.crossForm_bound Z)
      ((Complex.abs_re_le_norm z).trans hz)]

def diagonal (T e : Fin d → ℝ) (δ : ℝ) (y : Lattice d) : ℝ :=
  P.diagonalForm δ (coord T e y)

def cross (T e : Fin d → ℝ) (y : Lattice d) : ℝ :=
  P.crossForm (coord T e y)

theorem diagonal_lower (T e : Fin d → ℝ) {δ : ℝ} (hδ : 2 ≤ δ) (y : Lattice d) :
    2 * energy T e y ≤ P.diagonal T e δ y :=
  P.diagonalForm_lower hδ _

theorem cross_bound (T e : Fin d → ℝ) (y : Lattice d) :
    |P.cross T e y| ≤ 3 / 4 * energy T e y + 3 / 2 * d :=
  P.crossForm_bound _

/-- The same parameter multiplies every off-diagonal term. -/
theorem quadratic_eq (T e : Fin d → ℝ) (δ : ℝ) (y : Lattice d) (z : ℂ) :
    (P.diagonal T e δ y : ℂ) - z * (P.cross T e y : ℂ) =
      (δ : ℂ) * energy T e y + ∑ j,
        ((Plackett.A (P.node j) : ℂ) ^ 2 *
          ((P.left (coord T e y) j : ℂ) ^ 2 + (P.right (coord T e y) j : ℂ) ^ 2) -
          2 * z * P.sign j * Plackett.A (P.node j) * Plackett.B (P.node j) *
            P.left (coord T e y) j * P.right (coord T e y) j) := by
  rw [diagonal, cross, diagonalForm, crossForm, ← energy, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_sum, mul_sum, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  push_cast
  ring

end Pairs

theorem Ψ_eq (S : Finset X) (χ : X → Lattice d → ℂ) (A V : Lattice d → ℝ) (z : ℂ) :
    Ψ S χ A V z =
      ∑ x ∈ S, ∑' y, χ x y * Complex.exp (-(π : ℂ) * ((A y : ℂ) - z * (V y : ℂ))) :=
  sum_congr rfl fun x _ => coupled_eq (χ x) A V z

/-! ## Absolute uniform convergence before the finite outer sum -/

private theorem uniform_abs {U : Set ℂ} {u : ι → ℝ} {f : ι → ℂ → ℂ}
    (hu : Summable u) (hf : ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ u i) :
    SummableUniformlyOn (fun i z => ‖f i z‖) U := by
  refine (HasSumUniformlyOn.of_norm_le_summable
    (f := fun i z => ‖f i z‖) hu ?_).summableUniformlyOn
  simpa only [norm_norm] using hf

/-- Absolute uniform convergence extends to the whole larger half-plane. -/
theorem H_windows_uniform {T : Fin d → ℝ} (hT : ∀ i, 0 < T i)
    (e : Fin d → ℝ) (fine : Fin d → Bool) {χ : X → Lattice d → ℂ}
    {x : X} (hχ : ∀ y, ‖χ x y‖ ≤ 1) :
    SummableUniformlyOn (fun y (z : ℂ) =>
      ‖windowCoeff T e fine χ x y * Complex.exp (-(π : ℂ) * z * (energy T e y : ℂ))‖)
      {z | -(3 / 32 : ℝ) ≤ z.re} := by
  apply uniform_abs ((gaussian_summable hT e (by norm_num : (0 : ℝ) < 32)).mul_left
    (exp (π * d)))
  intro y z hz
  have he : -(π : ℂ) * z * (energy T e y : ℂ) =
      0 + z * ((-π * energy T e y : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, Complex.norm_exp, he]
  simpa only [show ∀ x : ℝ, x * (1 / 8 - 3 / 32) = x / 32 from fun x => by ring] using
    damped_envelope (δ := 3 / 32) (energy_nonneg T e y) (windowCoeff_bound T e fine (hχ y)) hz

/-- The absolute convergence bound also includes the boundary at `9/4`. -/
theorem Ψ_pairs_uniform {m : ℕ} {T : Fin d → ℝ} (hT : ∀ i, 0 < T i)
    (e : Fin d → ℝ) (P : Pairs d m) {χ : X → Lattice d → ℂ} {x : X}
    (hχ : ∀ y, ‖χ x y‖ ≤ 1) {δ : ℝ} (hδ : 2 ≤ δ) :
    SummableUniformlyOn (fun y (z : ℂ) => ‖χ x y * Complex.exp (-(π : ℂ) *
      ((P.diagonal T e δ y : ℂ) - z * (P.cross T e y : ℂ)))‖)
      (closedBall (0 : ℂ) (9 / 4)) := by
  apply uniform_abs ((gaussian_summable hT e (by norm_num : (0 : ℝ) < 16 / 5)).mul_left
    (exp (π * (27 * d / 8))))
  intro y z hz
  rw [mem_closedBall, dist_zero_right] at hz
  have he (a v : ℝ) : -(π : ℂ) * ((a : ℂ) - z * (v : ℂ)) =
      ((-π * a : ℝ) : ℂ) + z * ((π * v : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, Complex.norm_exp, he]
  apply coupled_envelope (hχ y)
  linarith [coupled_lower (P.diagonal_lower T e hδ y) (P.cross_bound T e y)
    ((Complex.abs_re_le_norm z).trans hz)]

/-! ## The actual interpolation targets -/

theorem H_zero (S : Finset X) (T e : Fin d → ℝ) (c : X → Lattice d → ℂ) :
    H S T e c 0 = ∑ x ∈ S, ∑' y, c x y := by
  simp only [H, damped_eq, mul_zero, zero_mul, Complex.exp_zero, mul_one]

theorem H_real (S : Finset X) (T e : Fin d → ℝ) (c : X → Lattice d → ℂ) (t : ℝ) :
    H S T e c (t : ℂ) =
      ∑ x ∈ S, ∑' y, c x y * (exp (-π * t * energy T e y) : ℂ) := by
  simp only [H, damped_eq, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]

theorem Ψ_real (S : Finset X) (χ : X → Lattice d → ℂ) (A V : Lattice d → ℝ) (t : ℝ) :
    Ψ S χ A V (t : ℂ) =
      ∑ x ∈ S, ∑' y, χ x y * (exp (-π * (A y - t * V y)) : ℂ) := by
  rw [Ψ_eq]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg]

theorem Ψ_I (S : Finset X) (χ : X → Lattice d → ℂ) (A V : Lattice d → ℝ) :
    Ψ S χ A V Complex.I =
      ∑ x ∈ S, ∑' y, χ x y * (exp (-π * A y) : ℂ) *
        Complex.exp ((π : ℂ) * Complex.I * (V y : ℂ)) := by
  unfold Ψ coupled affineSum
  refine sum_congr rfl fun x _ => tsum_congr fun y => ?_
  dsimp only
  rw [Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_mul π, mul_assoc,
    show Complex.I * ((π : ℂ) * (V y : ℂ)) = π * Complex.I * (V y : ℂ) by ring]

/-- The size conditions common to the two extrapolations. In particular
these do not bound a function or a series. -/
structure Sizes (S : Finset X) (T : Fin d → ℝ) (n b : ℕ) : Prop where
  count : S.card ≤ 2 ^ n
  dimension : d ≤ n
  bits : n ≤ b
  width_pos : ∀ i, 0 < T i
  width_le : ∀ i, T i ≤ side n d

/-- The actual integer ball and the widths obtained by dyadic refinement
satisfy the common size hypotheses. -/
theorem sizes_ball {k N a R : ℕ} (hR : 0 < R) (hk : k ≤ a) (hN : N ≤ a * R ^ 2)
    (hcap : (64 * R) ^ a ≤ 2 ^ n) (hd : d ≤ n) (hb : n ≤ b)
    {length : Fin d → ℝ} (hpos : ∀ i, 0 < length i) (hmax : ∀ i, length i ≤ side n d)
    (level : Fin d → ℕ) :
    Sizes (IntegerBall.ball k N) (fun i => length i / 2 ^ level i) n b where
  count := (IntegerBall.card_le hR hk hN).trans hcap
  dimension := hd
  bits := hb
  width_pos i := div_pos (hpos i) (by positivity)
  width_le i :=
    (div_le_self (hpos i).le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (hmax i)

section Application

variable {S : Finset X} {T : Fin d → ℝ} {χ : X → Lattice d → ℂ} {m : ℕ}

/-- For the two actual cumulative differences, both the analytic extension
and the disk bound are consequences of the size and phase conditions. -/
theorem H_windows_disk (hs : Sizes S T n b) (e : Fin d → ℝ) (fine : Fin d → Bool)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) :
    AnalyticOnNhd ℂ (H S T e (windowCoeff T e fine χ)) (closedBall 2 (33 / 16)) ∧
    ∀ z ∈ closedBall (2 : ℂ) (33 / 16),
      ‖H S T e (windowCoeff T e fine χ) z‖ ≤ 2 ^ (10 * b) := by
  have h := H_disk (S := S) e (c := windowCoeff T e fine χ) hs.width_pos hs.width_le
    (fun x hx y => windowCoeff_bound T e fine (hχ x hx y))
  exact ⟨h.1, fun z hz => (h.2 z hz).trans (damping_mass_binary hs.count hs.dimension hs.bits)⟩

/-- With arbitrary pairings, selected endpoints, and real quadrature nodes,
no lower bound on a complex quadratic form is needed as an input. -/
theorem Ψ_pairs_disk (hs : Sizes S T n b) (e : Fin d → ℝ) (P : Pairs d m)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) {δ : ℝ} (hδ : 2 ≤ δ) :
    AnalyticOnNhd ℂ (Ψ S χ (P.diagonal T e δ) (P.cross T e)) (closedBall 0 2) ∧
    ∀ z ∈ closedBall (0 : ℂ) 2,
      ‖Ψ S χ (P.diagonal T e δ) (P.cross T e) z‖ ≤ 2 ^ (20 * b) := by
  have h := Ψ_disk e hs.width_pos hs.width_le hχ
    (P.diagonal_lower T e hδ) (P.cross_bound T e)
  exact ⟨h.1, fun z hz => (h.2 z hz).trans (phase_mass_binary hs.count hs.dimension hs.bits)⟩

/-- Recover the undamped window sum from approximate samples of the
positively damped sums. -/
theorem H_error (hs : Sizes S T n b) (e : Fin d → ℝ) (fine : Fin d → Bool)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) (hL : 0 < L) (hb : b ≤ L)
    {samples : Fin (8192 * L + 1) → ℂ}
    (he : ∀ j, ‖H S T e (windowCoeff T e fine χ) (grid (8192 * L) 2 (1 / 64) j) -
      samples j‖ ≤ (1 / 2 : ℝ) ^ (2 ^ 20 * L / 8)) :
    ‖(∑ x ∈ S, ∑' y, windowCoeff T e fine χ x y) -
      interp (grid (8192 * L) 2 (1 / 64)) samples 0‖ < (1 / 2 : ℝ) ^ (109 * L) := by
  have h := H_windows_disk hs e fine hχ
  rw [← H_zero S T e]
  exact damping_error hL hb h.1 h.2 he

/-- Extrapolation of the paired sum to the imaginary unit. Analyticity and
both envelope estimates have been discharged for these concrete inputs. -/
theorem Ψ_error (hs : Sizes S T n b) (e : Fin d → ℝ) (P : Pairs d m)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) {δ : ℝ} (hδ : 2 ≤ δ) (hB : 20 * b + 1 ≤ B)
    {samples : Fin (64 * B + 1) → ℂ}
    (he : ∀ j, ‖Ψ S χ (P.diagonal T e δ) (P.cross T e) (grid (64 * B) 0 (1 / 4) j) -
      samples j‖ ≤ (1 / 2 : ℝ) ^ (384 * B)) :
    ‖Ψ S χ (P.diagonal T e δ) (P.cross T e) Complex.I -
      interp (grid (64 * B) 0 (1 / 4)) samples Complex.I‖ < (1 / 2 : ℝ) ^ (19 * B) := by
  have h := Ψ_pairs_disk hs e P hχ hδ
  exact imaginary_error hB h.1 h.2 he

/-- Real representation of the nodes of the interpolation grid. -/
def realGrid (ℓ : ℕ) (a r : ℝ) (j : Fin (ℓ + 1)) : ℝ :=
  a + r / ℓ * j.val

theorem grid_eq_realGrid (ℓ : ℕ) (a r : ℝ) (j : Fin (ℓ + 1)) :
    grid ℓ a r j = (realGrid ℓ a r j : ℂ) := rfl

theorem damping_node_ge (L : ℕ) (j : Fin (8192 * L + 1)) :
    2 ≤ realGrid (8192 * L) 2 (1 / 64) j := by
  unfold realGrid
  exact le_add_of_nonneg_right (by positivity)

/-- At each actual damping node take `B = 2^20 L`. Each required input
is the sum with a real quadratic exponent at a real grid point.
The resulting approximation is for the oscillatory sum at `I`. -/
theorem Ψ_real_samples_error (hs : Sizes S T n b) (e : Fin d → ℝ) (P : Pairs d m)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) (hL : 0 < L) (hb : b ≤ L)
    (j : Fin (8192 * L + 1)) (hB : B = 2 ^ 20 * L)
    {samples : Fin (64 * B + 1) → ℂ}
    (he : ∀ k, ‖(∑ x ∈ S, ∑' y, χ x y * (exp (-π *
      (P.diagonal T e (realGrid (8192 * L) 2 (1 / 64) j) y -
        realGrid (64 * B) 0 (1 / 4) k * P.cross T e y)) : ℂ)) -
      samples k‖ ≤ (1 / 2 : ℝ) ^ (384 * B)) :
    ‖Ψ S χ (P.diagonal T e (realGrid (8192 * L) 2 (1 / 64) j)) (P.cross T e) Complex.I -
      interp (grid (64 * B) 0 (1 / 4)) samples Complex.I‖ < (1 / 2 : ℝ) ^ (19 * B) := by
  have hsize : 20 * b + 1 ≤ B := by
    rw [hB]
    norm_num
    omega
  apply Ψ_error hs e P hχ (damping_node_ge L j) hsize
  intro k
  rw [grid_eq_realGrid, Ψ_real]
  exact he k

end Application

end DLog.AnalyticSums

end
