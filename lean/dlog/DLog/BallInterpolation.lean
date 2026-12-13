import Mathlib

/-!
# Recovering a truncated complex power series by interpolation at real nodes

The approximate nodes are used both to construct the Lagrange weights and
to reproduce the truncated polynomial exactly at one. This keeps the node
perturbation in the nodal residual. A separate final comparison allows for
an error made when replacing the original coefficients by a fixed window.
-/

namespace DLog.BallInterpolation

open Finset Polynomial Real

variable {N : ℕ}

abbrev Index (N : ℕ) := Fin (N + 1)

/-- The Lagrange weight at one, given by the same formula over ℚ and ℝ. -/
def weight {K : Type*} [Field K] (x : Index N → K) (j : Index N) : K :=
  ∏ l ∈ univ.erase j, (1 - x l) / (x j - x l)

/-- Exact rational evaluation, using a pair for the real and imaginary parts. -/
def rationalEstimate (x : Index N → ℚ) (v : Index N → ℚ × ℚ) : ℚ × ℚ :=
  (∑ j, (v j).1 * weight x j, ∑ j, (v j).2 * weight x j)

noncomputable section

def value (v : ℚ × ℚ) : ℂ := ⟨v.1, v.2⟩

def estimate (x : Index N → ℝ) (v : Index N → ℂ) : ℂ :=
  ∑ j, v j * ((weight x j : ℝ) : ℂ)

theorem cast_weight (x : Index N → ℚ) (j : Index N) :
    ((weight x j : ℚ) : ℝ) = weight (fun l => (x l : ℝ)) j := by
  simp only [weight, Rat.cast_prod, Rat.cast_div, Rat.cast_sub, Rat.cast_one]

theorem rationalEstimate_eq (x : Index N → ℚ) (v : Index N → ℚ × ℚ) :
    value (rationalEstimate x v) = estimate (fun j => (x j : ℝ)) (fun j => value (v j)) := by
  apply Complex.ext <;>
    simp [rationalEstimate, value, estimate, Complex.re_sum, Complex.im_sum, cast_weight]

variable {x z : Index N → ℝ} {ρ ε C τ : ℝ}

/-- The denominator scale `ρ` may be any positive lower bound on the
smallest true node for which the displayed separation has been verified. -/
structure Separated (x : Index N → ℝ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  mem : ∀ j, x j ∈ Set.Ioo 0 1
  gap : ∀ {i j}, i ≠ j → ρ / 4 ≤ |x i - x j|

def amplification (N : ℕ) (ρ : ℝ) : ℝ := ((N : ℝ) + 1) * (4 / ρ) ^ N

theorem Separated.injective (hx : Separated x ρ) : Function.Injective x := by
  intro i j he
  by_contra hne
  have h := hx.gap hne
  rw [he, sub_self, abs_zero] at h
  linarith [hx.pos]

/-- A local separation estimate suffices for a single weight. -/
theorem factor_le_of (hp : 0 < ρ) {u v : ℝ} (hv : v ∈ Set.Ioo 0 1)
    (hgap : ρ / 4 ≤ |u - v|) : |(1 - v) / (u - v)| ≤ 4 / ρ := by
  have hδ : 0 < ρ / 4 := by positivity
  rw [abs_div, abs_of_nonneg (sub_nonneg.mpr hv.2.le)]
  calc
    _ ≤ 1 / |u - v| := div_le_div_of_nonneg_right (sub_le_self _ hv.1.le) (abs_nonneg _)
    _ ≤ 1 / (ρ / 4) := one_div_le_one_div_of_le hδ hgap
    _ = _ := by ring

theorem weight_le_of (hp : 0 < ρ) (hm : ∀ i, x i ∈ Set.Ioo 0 1)
    (j : Index N) (hgap : ∀ l, j ≠ l → ρ / 4 ≤ |x j - x l|) :
    |weight x j| ≤ (4 / ρ) ^ N := by
  rw [weight, abs_prod]
  have hc : (univ.erase j).card = N := by
    rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, Nat.succ_sub_one]
  calc
    _ ≤ ∏ _l ∈ univ.erase j, (4 / ρ) := prod_le_prod (fun _ _ => abs_nonneg _)
      fun l hl => factor_le_of hp (hm l) (hgap l (mem_erase.mp hl).1.symm)
    _ = _ := by rw [prod_const, hc]

theorem Separated.weight_le (hx : Separated x ρ) (j : Index N) :
    |weight x j| ≤ (4 / ρ) ^ N :=
  weight_le_of hx.pos hx.mem j fun _ h => hx.gap h

theorem Separated.sum_weight_le (hx : Separated x ρ) :
    ∑ j, |weight x j| ≤ amplification N ρ := by
  refine (sum_le_card_nsmul _ _ _ fun j _ => hx.weight_le j).trans_eq ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, amplification]

section Reproduction

/-- Evaluation of Mathlib's Lagrange basis gives the stated product of real
quotients, embedded in the complex field. -/
theorem basis_at_one (x : Index N → ℝ) (j : Index N) :
    eval (1 : ℂ) (Lagrange.basis univ (fun i => (x i : ℂ)) j) = ((weight x j : ℝ) : ℂ) := by
  rw [Lagrange.basis, eval_prod, weight, Complex.ofReal_prod]
  refine prod_congr rfl fun l _ => ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one,
    div_eq_mul_inv, mul_comm]

theorem polynomial_exact (hx : Function.Injective x) {P : ℂ[X]} (hP : P.natDegree ≤ N) :
    estimate x (fun j => P.eval (x j : ℂ)) = P.eval 1 := by
  have hv : Function.Injective (fun i => (x i : ℂ)) := Complex.ofReal_injective.comp hx
  have hdeg : P.degree < (univ : Finset (Index N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP)
  have hi := congrArg (eval (1 : ℂ)) (Lagrange.eq_interpolate hv.injOn hdeg)
  simpa only [estimate, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
    basis_at_one] using hi.symm

/-- The degree-`N` truncation evaluated directly at a real argument. -/
def truncation (N : ℕ) (a : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ s ∈ range (N + 1), a s * (u : ℂ) ^ s

theorem truncation_one (N : ℕ) (a : ℕ → ℂ) :
    truncation N a 1 = ∑ s ∈ range (N + 1), a s := by simp [truncation]

theorem exact_interpolation (hx : Function.Injective x) (a : ℕ → ℂ) :
    estimate x (fun j => truncation N a (x j)) = truncation N a 1 := by
  let P : ℂ[X] := ∑ s ∈ range (N + 1), Polynomial.C (a s) * X ^ s
  have hP : P.natDegree ≤ N :=
    natDegree_sum_le_of_forall_le _ _ fun s hs =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hs))
  have he (u : ℝ) : P.eval (u : ℂ) = truncation N a u := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, truncation]
  simp_rw [← he]
  rw [Complex.ofReal_one]
  exact polynomial_exact hx hP

end Reproduction

section Error

variable {a : ℕ → ℂ} {v : Index N → ℂ} {f : ℝ → ℂ}

/-- The factor `s` in the node sensitivity is the exponent of the monomial. -/
theorem power_error {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (s : ℕ) :
    |u ^ s - v ^ s| ≤ |u - v| * s := by
  exact (abs_pow_sub_pow_le u v s).trans
    (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le hu hv)))

theorem truncation_error {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hC : ∑ s ∈ range (N + 1), ‖a s‖ ≤ C) :
    ‖truncation N a u - truncation N a v‖ ≤ N * C * |u - v| := by
  rw [truncation, truncation, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ range (N + 1), ‖a s‖ * (|u - v| * N) := by
      refine sum_le_sum fun s hs => ?_
      rw [← mul_sub, norm_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((power_error hu hv s).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hs))) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (by ring)

/-- Separate the error in the supplied function value, the truncation at
the true node and the change of polynomial value caused by moving the node. -/
theorem nodal_error {u v : ℝ} {y : ℂ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hC : ∑ s ∈ range (N + 1), ‖a s‖ ≤ C)
    (hz : |u - v| ≤ ε) (hy : ‖y - f u‖ ≤ ε) (ht : ‖f u - truncation N a u‖ ≤ τ) :
    ‖y - truncation N a v‖ ≤ (1 + N * C) * ε + τ := by
  have hc : 0 ≤ C := (sum_nonneg fun _ _ => norm_nonneg _).trans hC
  have hp := (truncation_error hu hv hC).trans
    (mul_le_mul_of_nonneg_left hz (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f u) _).trans ?_
  have hs := (norm_sub_le_norm_sub_add_norm_sub _ (truncation N a u) _).trans (add_le_add ht hp)
  exact (add_le_add hy hs).trans_eq (by ring)

/-- The same approximate nodes occur in both the estimator and the
reproduction formula, so the residual is evaluated at those nodes. -/
theorem residual_le (hx : Function.Injective x) (a : ℕ → ℂ) (v : Index N → ℂ) :
    ‖estimate x v - truncation N a 1‖ ≤
      ∑ j, ‖v j - truncation N a (x j)‖ * |weight x j| := by
  rw [← exact_interpolation hx a, estimate, estimate, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans_eq ?_
  refine sum_congr rfl fun j _ => ?_
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]

theorem error_le (hx : Separated x ρ) (hz : ∀ j, z j ∈ Set.Icc 0 1)
    (hC : ∑ s ∈ range (N + 1), ‖a s‖ ≤ C)
    (hnode : ∀ j, |z j - x j| ≤ ε) (hdata : ∀ j, ‖v j - f (z j)‖ ≤ ε)
    (htail : ∀ j, ‖f (z j) - truncation N a (z j)‖ ≤ τ) :
    ‖estimate x v - truncation N a 1‖ ≤
      amplification N ρ * ((1 + N * C) * ε + τ) := by
  have he (j : Index N) : ‖v j - truncation N a (x j)‖ ≤ (1 + N * C) * ε + τ :=
    nodal_error ((abs_of_nonneg (hz j).1).trans_le (hz j).2)
      ((abs_of_pos (hx.mem j).1).trans_le (hx.mem j).2.le)
      hC (hnode j) (hdata j) (htail j)
  have hpos := (norm_nonneg _).trans (he 0)
  refine (residual_le hx.injective a v).trans ?_
  rw [mul_comm (amplification _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx.sum_weight_le hpos)
  rw [mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (he j) (abs_nonneg _)

end Error

/-! ## Separation under perturbations -/

/-- A descending sequence of positive nodes with ratio at most one half. -/
structure Halving (z : Index N → ℝ) : Prop where
  pos : ∀ i, 0 < z i
  upper : ∀ i, z i ≤ 1 / 2
  decay : ∀ {i j}, i < j → z j ≤ z i / 2

theorem Halving.antitone (h : Halving z) : Antitone z := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · linarith [h.decay hlt, h.pos i]

theorem Halving.last_le (h : Halving z) (j : Index N) :
    z (Fin.last N) ≤ z j := h.antitone (Fin.le_last _)

theorem Halving.sum_le (h : Halving z) : ∑ j, z j ≤ 2 * z 0 := by
  induction N with
  | zero =>
    rw [Fin.sum_univ_succ]
    simp
    linarith [h.pos 0]
  | succ N ih =>
    have ht : Halving (fun i : Index N => z i.succ) :=
      ⟨fun _ => h.pos _, fun _ => h.upper _, fun {_ _} hi => h.decay (Fin.succ_lt_succ_iff.mpr hi)⟩
    rw [Fin.sum_univ_succ]
    have hs := ih ht
    have hd := h.decay (Fin.succ_pos (0 : Index N))
    linarith

theorem Halving.gap (h : Halving z) {j l : Index N} (hj : j ≠ l) :
    z j / 2 ≤ |z j - z l| := by
  rcases lt_or_gt_of_ne hj with hlt | hlt
  · linarith [h.decay hlt, le_abs_self (z j - z l)]
  · linarith [h.decay hlt, h.pos j, neg_le_abs (z j - z l)]

/-- The perturbed distances are measured against the individual true node
`z j`, even when `z j` is much larger than the last node. -/
theorem Halving.approx_gap (h : Halving z) (he : ε < z (Fin.last N) / 8)
    (hn : ∀ i, |z i - x i| ≤ ε) {j l : Index N} (hj : j ≠ l) :
    z j / 4 ≤ |x j - x l| := by
  have hl := hn l
  rw [abs_sub_comm] at hl
  linarith only [he, h.last_le j, h.gap hj, hn j, hl,
    abs_sub_le (z j) (x j) (z l), abs_sub_le (x j) (x l) (z l)]

theorem Halving.approx_mem (h : Halving z) (he : ε < z (Fin.last N) / 8)
    (hn : ∀ i, |z i - x i| ≤ ε) (j : Index N) : x j ∈ Set.Ioo 0 1 := by
  have hj := abs_sub_le_iff.mp (hn j)
  constructor <;> linarith only [hj.1, hj.2, h.last_le j, h.pos j, h.upper j, he]

theorem Halving.separated (h : Halving z) (he : ε < z (Fin.last N) / 8)
    (hn : ∀ i, |z i - x i| ≤ ε) : Separated x (z (Fin.last N)) where
  pos := h.pos _
  mem := h.approx_mem he hn
  gap {i j} hij := (div_le_div_of_nonneg_right (h.last_le i) (by norm_num)).trans
    (h.approx_gap he hn hij)

theorem Halving.weight_le (h : Halving z) (he : ε < z (Fin.last N) / 8)
    (hn : ∀ i, |z i - x i| ≤ ε) (j : Index N) :
    |weight x j| ≤ (4 / z j) ^ N :=
  weight_le_of (h.pos j) (h.approx_mem he hn) j fun _ hj => h.approx_gap he hn hj

/-- Effect of changing all the weights while keeping the exact polynomial
samples fixed. Reproduction at both sets of nodes controls their aggregate
action without dividing by any quantity smaller than the node spacings. -/
theorem Halving.weight_error {a : ℕ → ℂ} (h : Halving z) (he : ε < z (Fin.last N) / 8)
    (hn : ∀ i, |z i - x i| ≤ ε) (hC : ∑ s ∈ range (N + 1), ‖a s‖ ≤ C) :
    ‖∑ j, truncation N a (z j) *
      (((weight x j : ℝ) : ℂ) - ((weight z j : ℝ) : ℂ))‖ ≤
      amplification N (z (Fin.last N)) * (N * C * ε) := by
  have hx := h.separated he hn
  have hz : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hg := h.gap hne
    rw [hij, sub_self, abs_zero] at hg
    linarith [h.pos j]
  have hc : 0 ≤ C := (sum_nonneg fun _ _ => norm_nonneg _).trans hC
  have hε := (abs_nonneg _).trans (hn 0)
  simp only [mul_sub, sum_sub_distrib]
  change ‖estimate x (fun j => truncation N a (z j)) -
    estimate z (fun j => truncation N a (z j))‖ ≤ _
  rw [exact_interpolation hz a]
  refine (residual_le hx.injective a _).trans ?_
  rw [mul_comm (amplification _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx.sum_weight_le (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hu := (abs_of_pos (h.pos j)).trans_le ((h.upper j).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
  have hv := (abs_of_pos (hx.mem j).1).trans_le (hx.mem j).2.le
  exact (truncation_error hu hv hC).trans
    (mul_le_mul_of_nonneg_left (hn j) (by positivity))

/-- The local factor `z j ^ (N+1)` offsets all `N` inverse powers in the
weight. One full factor `z j` remains. -/
theorem Halving.weighted_tail (h : Halving z) (he : ε < z (Fin.last N) / 8)
    (hn : ∀ i, |z i - x i| ≤ ε) (j : Index N) :
    z j ^ (N + 1) * |weight x j| ≤ 4 ^ N * z j := by
  have hp := h.pos j
  refine (mul_le_mul_of_nonneg_left (h.weight_le he hn j) (by positivity :
    0 ≤ z j ^ (N + 1))).trans_eq ?_
  rw [pow_succ', mul_assoc, ← mul_pow, mul_div_cancel₀ _ hp.ne', mul_comm]

/-- Refined estimate when the tails at individual nodes vanish to order
`N + 1`. The data error still uses the total absolute weight bound. -/
theorem error_le_refined {a : ℕ → ℂ} {v : Index N → ℂ} {f : ℝ → ℂ}
    (h : Halving z) (he : ε < z (Fin.last N) / 8)
    (hC : ∑ s ∈ range (N + 1), ‖a s‖ ≤ C)
    (hn : ∀ j, |z j - x j| ≤ ε) (hv : ∀ j, ‖v j - f (z j)‖ ≤ ε)
    (hτ : 0 ≤ τ) (ht : ∀ j, ‖f (z j) - truncation N a (z j)‖ ≤ τ * z j ^ (N + 1)) :
    ‖estimate x v - truncation N a 1‖ ≤
      amplification N (z (Fin.last N)) * ((1 + N * C) * ε) + 2 * 4 ^ N * τ * z 0 := by
  have hx := h.separated he hn
  have hc : 0 ≤ C := (sum_nonneg fun _ _ => norm_nonneg _).trans hC
  have hε := (abs_nonneg _).trans (hn 0)
  let E := (1 + N * C) * ε
  have hE : 0 ≤ E := by unfold E; positivity
  have hr (j : Index N) :
      ‖v j - truncation N a (x j)‖ ≤ E + τ * z j ^ (N + 1) :=
    nodal_error ((abs_of_pos (h.pos j)).trans_le ((h.upper j).trans (by norm_num)))
      ((abs_of_pos (hx.mem j).1).trans_le (hx.mem j).2.le)
      hC (hn j) (hv j) (ht j)
  refine (residual_le hx.injective a v).trans ?_
  calc
    _ ≤ ∑ j, (|weight x j| * E + τ * (4 ^ N * z j)) := by
      refine sum_le_sum fun j _ => ?_
      refine (mul_le_mul_of_nonneg_right (hr j) (abs_nonneg _)).trans ?_
      rw [add_mul, mul_comm E, mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.weighted_tail he hn j) hτ)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_right hx.sum_weight_le hE) ?_
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h.sum_le (by positivity : (0 : ℝ) ≤ 4 ^ N)) hτ).trans_eq
        (by ring)

/-! ## Gaussian nodes and geometric tails -/

/-- The nodes indexed by the consecutive positive integers `L + j`. -/
def node (N L : ℕ) (j : Index N) : ℝ := exp (-π * ((L : ℝ) + j.val) ^ 2)

variable {L b : ℕ}

theorem node_zero (N L : ℕ) : node N L 0 = exp (-π * (L : ℝ) ^ 2) := by
  simp [node]

theorem node_last (N L : ℕ) :
    node N L (Fin.last N) = exp (-π * ((L : ℝ) + N) ^ 2) := by simp [node]

theorem node_halving (N : ℕ) (hL : 0 < L) : Halving (node N L) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  constructor
  · exact fun _ => exp_pos _
  · intro i
    have h₁ : 1 ≤ ((L : ℝ) + i.val) ^ 2 :=
      one_le_pow₀ (le_add_of_le_of_nonneg hL' (by positivity))
    calc
      _ ≤ exp (-1) := exp_le_exp.mpr (by
        have hp : 1 ≤ π := by linarith [pi_gt_three]
        rw [neg_mul, neg_le_neg_iff]
        exact one_le_mul_of_one_le_of_one_le hp h₁)
      _ ≤ 1 / 2 := by
        rw [exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) exp_one_gt_two.le
  · intro i j hij
    have hd : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hu : ((L : ℝ) + i.val) ^ 2 + 1 ≤ ((L : ℝ) + j.val) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ (L : ℝ) + (i.val + 1))
        (add_le_add_right hd (L : ℝ)) 2
      nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
    unfold node
    refine le_trans (exp_le_exp.mpr (show -π * ((L : ℝ) + j.val) ^ 2 ≤
      -π * ((L : ℝ) + i.val) ^ 2 - 1 by
        linarith [mul_le_mul_of_nonneg_left hu pi_pos.le, pi_gt_three])) ?_
    rw [exp_sub]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) exp_one_gt_two.le

theorem node_amplification (N L : ℕ) :
    amplification N (node N L (Fin.last N)) =
      ((N : ℝ) + 1) * 4 ^ N * exp (π * N * ((L : ℝ) + N) ^ 2) := by
  rw [amplification, node_last, neg_mul, exp_neg, div_inv_eq_mul, mul_pow, ← exp_nat_mul,
    ← mul_assoc]
  congr 2
  ring

def series (a : ℕ → ℂ) (u : ℝ) : ℂ := ∑' s, a s * (u : ℂ) ^ s

/-- A geometric majorant proves absolute summability as well as the local
tail bound. The explicit factor `u^(N+1)` is preserved for cancellation. -/
theorem series_tail {a : ℕ → ℂ} {A D u : ℝ} (N : ℕ)
    (ha : ∀ s, ‖a s‖ ≤ A * D ^ s) (hd : 0 ≤ D) (hu : 0 ≤ u) (hr : D * u ≤ 1 / 2) :
    Summable (fun s => ‖a s * (u : ℂ) ^ s‖) ∧
      ‖series a u - truncation N a u‖ ≤ 2 * A * D ^ (N + 1) * u ^ (N + 1) := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (ha 0)
  let g (s : ℕ) := a s * (u : ℂ) ^ s
  let c := A * (D * u) ^ (N + 1)
  have hc : 0 ≤ c := by unfold c; positivity
  have hle (s : ℕ) : ‖g (s + (N + 1))‖ ≤ c * (1 / 2 : ℝ) ^ s := by
    unfold g
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hu]
    refine (mul_le_mul_of_nonneg_right (ha _) (pow_nonneg hu _)).trans ?_
    rw [mul_assoc, ← mul_pow, Nat.add_comm s _, pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hd hu) hr _) hc
  have hm := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left c
  have ht := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hs : Summable (fun s => ‖g s‖) := (summable_nat_add_iff (N + 1)).mp ht
  refine ⟨hs, ?_⟩
  change ‖(∑' s, g s) - ∑ s ∈ range (N + 1), g s‖ ≤ _
  rw [← hs.of_norm.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum hle hm).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  unfold c
  rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num, mul_pow]
  ring

/-- A shell count bound of the form in the ball construction yields the
explicit tail coefficient used below. -/
theorem shell_tail {a : ℕ → ℂ} (N : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hr : (2 : ℝ) ^ (2 * b) * u ≤ 1 / 2)
    (ha : ∀ s, ‖a s‖ ≤ (2 : ℝ) ^ (b + 1 + 2 * b * (s + 1))) :
    ‖series a u - truncation N a u‖ ≤
      (2 : ℝ) ^ (b + 2 + 2 * b * (N + 2)) * u ^ (N + 1) := by
  have h (s : ℕ) : ‖a s‖ ≤ (2 : ℝ) ^ (b + 1 + 2 * b) * (2 ^ (2 * b)) ^ s := by
    rw [← pow_mul, ← pow_add, show b + 1 + 2 * b + 2 * b * s =
      b + 1 + 2 * b * (s + 1) by ring]
    exact ha s
  refine (series_tail N h (by positivity) hu hr).2.trans_eq ?_
  rw [← pow_mul, ← pow_succ', ← pow_add]
  congr 2
  ring

theorem gaussian_error {a : ℕ → ℂ} {v : Index N → ℂ} (hL : 0 < L)
    (he : ε < node N L (Fin.last N) / 8)
    (hr : (2 : ℝ) ^ (2 * b) * node N L 0 ≤ 1 / 2)
    (ha : ∀ s, ‖a s‖ ≤ (2 : ℝ) ^ (b + 1 + 2 * b * (s + 1)))
    (hC : ∑ s ∈ range (N + 1), ‖a s‖ ≤ C)
    (hn : ∀ j, |node N L j - x j| ≤ ε)
    (hv : ∀ j, ‖v j - series a (node N L j)‖ ≤ ε) :
    ‖estimate x v - truncation N a 1‖ ≤
      amplification N (node N L (Fin.last N)) * ((1 + N * C) * ε) +
        2 * 4 ^ N * (2 : ℝ) ^ (b + 2 + 2 * b * (N + 2)) * node N L 0 := by
  have h := node_halving N hL
  refine error_le_refined h he hC hn hv (by positivity) fun j => ?_
  exact shell_tail N (h.pos j).le
    ((mul_le_mul_of_nonneg_left (h.antitone (Fin.zero_le j)) (by positivity)).trans hr) ha

/-! ## Explicit binary error budgets -/

/-- A sufficient number of bits for the nodes and their sampled values.
This leaves room for both the spacing condition and the amplified data error. -/
def workBits (N L b : ℕ) : ℕ := 8 * (N + 1) * (L + N) ^ 2 + 4 * N + 42 * b + 6

/-- The lower bound on `3 L²` required for the weighted tail. -/
def tailBits (N b : ℕ) : ℕ := 2 * N + 3 + 45 * b + 2 * b * N

variable {T : ℕ}

theorem scale_binary {p t : ℕ} (h : p + t ≤ T) :
    (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ T ≤ (1 / 2 : ℝ) ^ t := by
  have he := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2 : ℝ) ^ p)).trans_eq ?_
  rw [pow_add, ← mul_assoc, ← mul_pow]
  norm_num

theorem exp_pi_le_pow (s : ℕ) : exp (π * s) ≤ (2 : ℝ) ^ (8 * s) := by
  have h : exp π ≤ 2 ^ 8 := by
    calc
      _ ≤ exp ((4 : ℕ) * (1 : ℝ)) := exp_le_exp.mpr (by simpa using pi_lt_four.le)
      _ = (exp 1) ^ 4 := exp_nat_mul _ _
      _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ ≤ 2 ^ 8 := by norm_num
  rw [mul_comm, exp_nat_mul, pow_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h _

theorem exp_neg_pi_le_pow (s : ℕ) :
    exp (-π * s) ≤ (1 / 2 : ℝ) ^ (3 * s) := by
  have h : (2 : ℝ) ^ 3 ≤ exp π := by
    calc
      _ ≤ (exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
      _ = exp ((3 : ℕ) * (1 : ℝ)) := (exp_nat_mul _ _).symm
      _ ≤ _ := exp_le_exp.mpr (by simpa using pi_gt_three.le)
  rw [neg_mul, exp_neg, one_div, inv_pow, inv_le_inv₀ (exp_pos _) (by positivity),
    mul_comm π, exp_nat_mul, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h _

theorem node_tolerance (ht : workBits N L b ≤ T) :
    (1 / 2 : ℝ) ^ T < node N L (Fin.last N) / 8 := by
  have hs : 8 * (L + N) ^ 2 + 4 ≤ T := by
    refine le_trans ?_ ht
    unfold workBits
    nlinarith
  have h := (mul_le_mul_of_nonneg_right (exp_pi_le_pow ((L + N) ^ 2))
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ T)).trans (scale_binary hs)
  push_cast at h
  rw [node_last, neg_mul, exp_neg, lt_div_iff₀ (by norm_num), ← one_div (exp _),
    lt_div_iff₀ (exp_pos _)]
  linarith only [h]

theorem node_amplification_le (N L : ℕ) :
    amplification N (node N L (Fin.last N)) ≤
      (2 : ℝ) ^ (3 * N + 8 * (N * (L + N) ^ 2)) := by
  have hN : (N : ℝ) + 1 ≤ 2 ^ N := by exact_mod_cast (show N + 1 ≤ 2 ^ N from Nat.lt_two_pow_self)
  have h := exp_pi_le_pow (N * (L + N) ^ 2)
  push_cast at h
  rw [node_amplification, mul_assoc π]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hN (by positivity))
    h (exp_pos _).le (by positivity)).trans_eq ?_
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add,
    show N + 2 * N = 3 * N by omega]

theorem data_tolerance (ht : workBits N L b ≤ T) :
    amplification N (node N L (Fin.last N)) *
      ((1 + N * (2 : ℝ) ^ (2 * b + 1)) * (1 / 2 : ℝ) ^ T) <
        (1 / 2 : ℝ) ^ (40 * b) := by
  have hc : 1 + N * (2 : ℝ) ^ (2 * b + 1) ≤ (2 : ℝ) ^ (N + (2 * b + 1)) := by
    have hN : (N : ℝ) + 1 ≤ 2 ^ N :=
      by exact_mod_cast (show N + 1 ≤ 2 ^ N from Nat.lt_two_pow_self)
    rw [pow_add 2 N]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hN (by positivity))
    rw [add_mul, one_mul, add_comm]
    exact add_le_add le_rfl (one_le_pow₀ (by norm_num))
  have hs : (3 * N + 8 * (N * (L + N) ^ 2) + (N + (2 * b + 1))) + (40 * b + 1) ≤ T := by
    refine le_trans ?_ ht
    unfold workBits
    nlinarith
  rw [← mul_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul (node_amplification_le N L) hc (by positivity) (by positivity))
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ T)) ?_
  rw [← pow_add]
  exact (scale_binary hs).trans_lt (pow_lt_pow_right_of_lt_one₀ (by norm_num)
    (by norm_num) (Nat.lt_succ_self _))

theorem ratio_le_half (hl : tailBits N b ≤ 3 * L ^ 2) :
    (2 : ℝ) ^ (2 * b) * node N L 0 ≤ 1 / 2 := by
  have hs : 2 * b + 1 ≤ 3 * L ^ 2 := by unfold tailBits at hl; omega
  have he := exp_neg_pi_le_pow (L ^ 2)
  push_cast at he
  rw [node_zero]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans ((scale_binary hs).trans_eq (pow_one _))

theorem tail_tolerance (hl : tailBits N b ≤ 3 * L ^ 2) :
    2 * 4 ^ N * (2 : ℝ) ^ (b + 2 + 2 * b * (N + 2)) * node N L 0 ≤
      (1 / 2 : ℝ) ^ (40 * b) := by
  have he := exp_neg_pi_le_pow (L ^ 2)
  push_cast at he
  rw [node_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ', ← pow_add]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans (scale_binary ?_)
  unfold tailBits at hl
  nlinarith

/-- One simple choice of the shift, valid also for `N = 0`. -/
theorem linear_shift_suffices (N b : ℕ) : tailBits N b ≤ 3 * (N + 4 * b + 1) ^ 2 := by
  unfold tailBits
  nlinarith [Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) b]

/-- The larger precision used in the general construction is also sufficient. -/
theorem workBits_le (N b : ℕ) (hL : 0 < L) :
    workBits N L b ≤ 64 * (N + b + 1) * (L + N) ^ 2 := by
  have hp : 1 ≤ (L + N) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hq := Nat.mul_le_mul_left (N + b + 1) hp
  unfold workBits
  nlinarith

/-- The two interpolated contributions are each at most `2^(-40b)`, with
strict inequality for the perturbed data. -/
theorem extraction_error_lt {a : ℕ → ℂ} {v : Index N → ℂ}
    (hb : 0 < b) (hL : 0 < L) (hl : tailBits N b ≤ 3 * L ^ 2) (ht : workBits N L b ≤ T)
    (ha : ∀ s, ‖a s‖ ≤ (2 : ℝ) ^ (b + 1 + 2 * b * (s + 1)))
    (hC : ∑ s ∈ range (N + 1), ‖a s‖ ≤ (2 : ℝ) ^ (2 * b + 1))
    (hn : ∀ j, |node N L j - x j| ≤ (1 / 2 : ℝ) ^ T)
    (hv : ∀ j, ‖v j - series a (node N L j)‖ ≤ (1 / 2 : ℝ) ^ T) :
    ‖estimate x v - ∑ s ∈ range (N + 1), a s‖ < (1 / 2 : ℝ) ^ (39 * b) := by
  have h := gaussian_error hL (node_tolerance ht) (ratio_le_half hl) ha hC hn hv
  rw [truncation_one] at h
  refine h.trans_lt ((add_lt_add_of_lt_of_le (data_tolerance ht) (tail_tolerance hl)).trans_le ?_)
  rw [← two_mul]
  simpa only [pow_one] using
    (scale_binary (by omega : 1 + 39 * b ≤ 40 * b))

/-- The window error is an error of the desired sum itself. It enters
after interpolation and is never multiplied by the weight bound. -/
theorem final_error_lt {target window interpolated rounded : ℂ} (hb : 0 < b)
    (hw : ‖window - target‖ ≤ (1 / 2 : ℝ) ^ (28 * b))
    (hi : ‖interpolated - window‖ < (1 / 2 : ℝ) ^ (39 * b))
    (hr : ‖rounded - interpolated‖ ≤ (1 / 2 : ℝ) ^ (24 * b)) :
    ‖rounded - target‖ < (1 / 2 : ℝ) ^ (20 * b) := by
  have h := norm_sub_le_norm_sub_add_norm_sub rounded interpolated target
  have h' := norm_sub_le_norm_sub_add_norm_sub interpolated window target
  refine h.trans_lt ((add_lt_add_of_le_of_lt hr
    (h'.trans_lt (add_lt_add_of_lt_of_le hi hw))).trans_le ?_)
  have h₁ : (1 / 2 : ℝ) ^ (39 * b) ≤ (1 / 2 : ℝ) ^ (24 * b) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h₂ : (1 / 2 : ℝ) ^ (28 * b) ≤ (1 / 2 : ℝ) ^ (24 * b) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h₃ := scale_binary (by omega : 2 + 20 * b ≤ 24 * b)
  linarith only [h₁, h₂, h₃, show 0 ≤ (1 / 2 : ℝ) ^ (24 * b) by positivity]

end

/-- Round each rational component down to a common dyadic denominator. -/
def dyadic (d : ℕ) (q : ℚ) : ℚ := (⌊q * 2 ^ d⌋ : ℚ) / 2 ^ d

def output (b : ℕ) (x : Index N → ℚ) (v : Index N → ℚ × ℚ) : ℚ × ℚ :=
  let y := rationalEstimate x v
  (dyadic (24 * b + 2) y.1, dyadic (24 * b + 2) y.2)

noncomputable section

variable {b L T : ℕ}

theorem dyadic_error (d : ℕ) (q : ℚ) :
    |(dyadic d q : ℝ) - (q : ℝ)| < (1 / 2 : ℝ) ^ d := by
  have hp : 0 < (2 : ℚ) ^ d := by positivity
  have h : |dyadic d q - q| < (1 / 2 : ℚ) ^ d := by
    rw [abs_sub_comm, dyadic, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr
      (Int.floor_le _))), one_div_pow, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp, add_comm]
    exact Int.lt_floor_add_one _
  have ht := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at ht
  exact ht

theorem output_error (b : ℕ) (x : Index N → ℚ) (v : Index N → ℚ × ℚ) :
    ‖value (output b x v) - value (rationalEstimate x v)‖ ≤ (1 / 2 : ℝ) ^ (24 * b) := by
  let y := rationalEstimate x v
  have h := add_le_add (dyadic_error (24 * b + 2) y.1).le (dyadic_error (24 * b + 2) y.2).le
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (h.trans ?_)
  rw [← two_mul]
  simpa only [pow_one] using scale_binary (by omega : 1 + 24 * b ≤ 24 * b + 2)

/-- All divisions in the rational Lagrange weights have nonzero denominators. -/
theorem denominator_ne_zero {x : Index N → ℚ} (hL : 0 < L) (ht : workBits N L b ≤ T)
    (hn : ∀ j, |node N L j - (x j : ℝ)| ≤ (1 / 2 : ℝ) ^ T)
    {j l : Index N} (hjl : j ≠ l) : x j - x l ≠ 0 := by
  have hx := (node_halving N hL).separated (node_tolerance ht) hn
  exact sub_ne_zero.mpr fun h => hjl
    (hx.injective (congrArg (fun t : ℚ => (t : ℝ)) h))

/-- Complete extraction from rational input pairs. The coefficient and
tail controls describe the same fixed window at every true node. -/
theorem output_error_lt {a : ℕ → ℂ} {target : ℂ} {x : Index N → ℚ} {v : Index N → ℚ × ℚ}
    (hb : 0 < b) (hL : 0 < L) (hl : tailBits N b ≤ 3 * L ^ 2) (ht : workBits N L b ≤ T)
    (ha : ∀ s, ‖a s‖ ≤ (2 : ℝ) ^ (b + 1 + 2 * b * (s + 1)))
    (hC : ∑ s ∈ range (N + 1), ‖a s‖ ≤ (2 : ℝ) ^ (2 * b + 1))
    (hn : ∀ j, |node N L j - (x j : ℝ)| ≤ (1 / 2 : ℝ) ^ T)
    (hv : ∀ j, ‖value (v j) - series a (node N L j)‖ ≤ (1 / 2 : ℝ) ^ T)
    (hw : ‖(∑ s ∈ range (N + 1), a s) - target‖ ≤ (1 / 2 : ℝ) ^ (28 * b)) :
    ‖value (output b x v) - target‖ < (1 / 2 : ℝ) ^ (20 * b) := by
  refine final_error_lt hb hw ?_ (output_error b x v)
  rw [rationalEstimate_eq]
  exact extraction_error_lt hb hL hl ht ha hC hn hv

end
end DLog.BallInterpolation
