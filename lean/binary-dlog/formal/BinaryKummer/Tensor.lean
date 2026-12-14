import BinaryKummer.TensorBasic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The alternating tensor identity for Kummer circle matrices

All formulas are coordinate identities over an arbitrary commutative ring.
No division in the coefficient ring and no assumption of semisimplicity
are used. `pair x y i j A B` is the (i,j)-coordinate of the action of
A ⊗ B on the alternating tensor x ⊗ y − y ⊗ x.
-/

namespace BinaryKummer.Tensor

open Matrix

variable {F U R : Type*} [Field F] [Fintype F] [DecidableEq F] [CommGroup U]
  [Fintype U] [DecidableEq U] [CommRing R]

/-- Coordinate of an alternating tensor after two matrix actions. -/
def pair (x y : U → R) (i j : U) (A B : Matrix U U R) : R :=
  (A *ᵥ x) i * (B *ᵥ y) j - (A *ᵥ y) i * (B *ᵥ x) j

/-- The residual matrix of one eigenvector equation. -/
def residual (A : Matrix U U R) (a : R) := A - a • (1 : Matrix U U R)

section Correlation

section Basic

omit [CommGroup U] [DecidableEq U]

private def act (x y : U → R) (f : U → U → R) : R :=
  ∑ a, ∑ b, f a b * x a * y b

private theorem act_add (x y : U → R) (f g : U → U → R) :
    act x y (fun a b => f a b + g a b) = act x y f + act x y g := by
  simp only [act, add_mul, Finset.sum_add_distrib]

private theorem act_mul (x y : U → R) (f : U → U → R) (c : R) :
    act x y (fun a b => c * f a b) = c * act x y f := by
  simp only [act, Finset.mul_sum, mul_assoc]

private theorem act_sum (x y : U → R) (f : Fˣ → U → U → R) :
    act x y (fun a b => ∑ t, f t a b) = ∑ t, act x y (f t) := by
  simp only [act, Finset.sum_mul]
  conv_rhs =>
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

private theorem act_entry (x y : U → R) (i j : U) (A B : Matrix U U R) :
    act x y (fun a b => A i a * B j b) = (A *ᵥ x) i * (B *ᵥ y) j := by
  simp only [act, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem act_symm (x y : U → R) (f : U → U → R) (hf : ∀ a b, f a b = f b a) :
    act x y f = act y x f := by
  unfold act
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hf a b]
  ring

end Basic

variable {P N : Matrix U U R} {T : Fˣ → Matrix U U R} {q : ℕ} {c : Fˣ} {χ : F →*₀ R}

/-- Evaluate the symmetric four-index correlation on a simple tensor. -/
private theorem act_corr (x y : U → R) (i j : U) :
    act x y (correlation P N T q i j) =
      (∑ t, (T t *ᵥ x) i * (T t *ᵥ y) j) +
      (P *ᵥ x) i * (N *ᵥ y) j + (N *ᵥ x) i * (P *ᵥ y) j +
      ((P * J U R) *ᵥ x) i * ((N * J U R) *ᵥ y) j +
      ((N * J U R) *ᵥ x) i * ((P * J U R) *ᵥ y) j +
      (q:R) * (x i * y j + (J U R *ᵥ x) i * (J U R *ᵥ y) j) := by
  change act x y (fun a b => correlation P N T q i j a b) = _
  unfold correlation
  simp only [act_add, act_mul, act_sum, act_entry, one_mulVec]

/-- Equation (6), in alternating coordinates. -/
theorem Hyp.alternating (h : Hyp P N T q c χ) (x y : U → R) (i j : U) :
    (∑ t, pair x y i j (T t) (T t)) +
    pair x y i j P N + pair x y i j N P +
    pair x y i j (P * J U R) (N * J U R) + pair x y i j (N * J U R) (P * J U R) +
    (q:R) * (pair x y i j 1 1 + pair x y i j (J U R) (J U R)) = 0 := by
  have he := act_symm x y _ (h.corr i j)
  rw [act_corr, act_corr] at he
  simp only [pair, Finset.sum_sub_distrib, one_mulVec]
  linear_combination he

private theorem pair_parity {x y : U → R} {ε : R} (he : ε^2 = 1)
    (hx : J U R *ᵥ x = ε • x) (hy : J U R *ᵥ y = ε • y)
    (i j : U) (A B : Matrix U U R) :
    pair x y i j (A * J U R) (B * J U R) = pair x y i j A B := by
  simp only [pair, ← mulVec_mulVec, hx, hy, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm ε _ ε _, mul_mul_mul_comm ε _ ε _, ← pow_two, he]
  ring

private theorem Hyp.alternating_parity (h : Hyp P N T q c χ)
    {x y : U → R} {ε : R} (he : ε^2 = 1)
    (hx : J U R *ᵥ x = ε • x) (hy : J U R *ᵥ y = ε • y) (i j : U) :
    (∑ t, pair x y i j (T t) (T t)) +
      2 * (pair x y i j P N + pair x y i j N P) +
      2 * (q:R) * pair x y i j 1 1 = 0 := by
  have hJ := pair_parity he hx hy i j 1 1
  rw [Matrix.one_mul] at hJ
  have h0 := h.alternating x y i j
  rw [pair_parity he hx hy i j P N, pair_parity he hx hy i j N P, hJ] at h0
  linear_combination h0

end Correlation

variable {P N : Matrix U U R} {T : Fˣ → Matrix U U R} {q : ℕ} {c : Fˣ} {χ : F →*₀ R}
variable {ε h : R} {x y : U → R}

section Corrected

omit [CommGroup U] [DecidableEq U] in
private theorem pair_extra (x y : U → R) (i j : U) (A : Matrix U U R) (b : R) :
    pair x y i j (A + b • A) (A + b • A) =
    pair x y i j A A + (b^2 + 2*b) * pair x y i j A A := by
  simp only [pair, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem Hyp.correction (a : Hyp P N T q c χ) (x y : U → R) (i j : U) (t : Fˣ) :
    pair x y i j (M T q c t) (M T q c t) =
    pair x y i j (T t) (T t) +
      (if t = c then ((q:R)^2 + 2*q) * pair x y i j 1 1 else 0) +
      (if t = c⁻¹ then ((q:R)^2 + 2*q) * pair x y i j (J U R) (J U R) else 0) := by
  by_cases htc : t = c
  · subst t
    simp [M, a.diff, a.Tc, pair_extra]
  by_cases hti : t = c⁻¹
  · subst t
    simp [M, Ne.symm a.diff, a.Tinv, pair_extra]
  simp [M, htc, hti]

/-- Formula (10) on the sign eigenspace. -/
theorem Hyp.corrected (a : Hyp P N T q c χ) (he : ε^2 = 1)
    (hx : J U R *ᵥ x = ε • x) (hy : J U R *ᵥ y = ε • y) (i j : U) :
    (∑ t, pair x y i j (M T q c t) (M T q c t)) +
      2 * (pair x y i j P N + pair x y i j N P) =
      2 * (q:R) * (q+1) * pair x y i j 1 1 := by
  have hJ := pair_parity he hx hy i j 1 1
  rw [Matrix.one_mul] at hJ
  simp only [a.correction, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, hJ]
  linear_combination a.alternating_parity he hx hy i j

end Corrected

section Sums

omit [Fintype F] [DecidableEq F] in
private theorem char_mul_inv (χ : F →*₀ R) (t : Fˣ) :
    χ t.val * χ (t⁻¹).val = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

omit [Fintype F] [DecidableEq F] in
private theorem mu_square (χ : F →*₀ R) (h : R) (he : ε^2 = 1) (t : Fˣ) :
    (μ χ h ε t)^2 = h^2 * (χ t.val ^ 2 + χ (t⁻¹).val ^ 2 + 2 * ε) := by
  calc
    _ = h^2 * (χ t.val ^ 2 + ε^2 * χ (t⁻¹).val ^ 2 +
           2 * ε * (χ t.val * χ (t⁻¹).val)) := by unfold μ; ring
    _ = _ := by rw [he, char_mul_inv]; ring

theorem sum_mu_square (hc : Fintype.card F = q)
    (hs : (∑ t : Fˣ, χ t.val ^ 2) = 0) (h : R) (he : ε^2 = 1) :
    (∑ t : Fˣ, (μ χ h ε t)^2) = 2*ε*h^2*((q:R)-1) := by
  have hsi : (∑ t : Fˣ, χ (t⁻¹).val ^ 2) = 0 :=
    (Equiv.sum_comp (Equiv.inv Fˣ) (fun t : Fˣ => χ t.val ^ 2)).trans hs
  simp only [mu_square χ h he, ← Finset.mul_sum, Finset.sum_add_distrib,
    hs, hsi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_units, Nat.cast_sub (Fintype.one_lt_card.le), hc, Nat.cast_one]
  ring

private theorem Hyp.weighted (a : Hyp P N T q c χ) (h ε : R) :
    (∑ t : Fˣ, μ χ h ε t • M T q c t) =
      h • (-N - P * J U R) + (h*ε) • (-P - N * J U R) +
        (μ χ h ε c * (q:R)) • (1 : Matrix U U R) +
        (μ χ h ε c⁻¹ * (q:R)) • J U R := by
  have eq (t : Fˣ) :
      μ χ h ε t • M T q c t =
      (h • (χ t.val • T t) + (h*ε) • (χ (t⁻¹).val • T t)) +
        (if t = c then (μ χ h ε t * (q:R)) • (1 : Matrix U U R) else 0) +
        (if t = c⁻¹ then (μ χ h ε t * (q:R)) • J U R else 0) := by
    have e : μ χ h ε t • T t = h • (χ t.val • T t) + (h*ε) • (χ (t⁻¹).val • T t) := by
      rw [μ, mul_add, ← mul_assoc, add_smul, smul_smul, smul_smul]
    rw [M, smul_add, smul_add, e]
    simp only [smul_ite, smul_zero, smul_smul]
  simp only [eq, Finset.sum_add_distrib, ← Finset.smul_sum, a.sum_inv, a.sum_pos,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem Hyp.weighted_apply (a : Hyp P N T q c χ) (he : ε^2 = 1)
    (hh : h = χ (c⁻¹).val) (hx : J U R *ᵥ x = ε • x) (i : U) :
    ((∑ t : Fˣ, μ χ h ε t • M T q c t) *ᵥ x) i =
      2*(q:R)*(1+ε*h^2)*x i - 2*h*((N *ᵥ x) i + ε*(P *ᵥ x) i) := by
  have hc : μ χ h ε c = 1 + ε*h^2 := by
    rw [μ, ← hh, mul_add, mul_comm h (χ c.val)]
    have h1 : χ c.val * h = 1 := by rw [hh, char_mul_inv]
    rw [h1]
    ring
  have hc' : μ χ h ε c⁻¹ = h^2 + ε := by
    rw [μ, inv_inv, ← hh]
    have h1 : χ c.val * h = 1 := by rw [hh, char_mul_inv]
    linear_combination ε * h1
  rw [a.weighted, hc, hc']
  simp only [add_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec,
    ← mulVec_mulVec, hx, mulVec_smul, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination ((q:R) * x i - h * (N *ᵥ x) i) * he

end Sums

section Final

omit [CommGroup U] in
private theorem pair_residual (x y : U → R) (i j : U) (A B : Matrix U U R) (s t : R) :
    pair x y i j (residual A s) (residual B t) =
      pair x y i j A B - s * pair x y i j 1 B - t * pair x y i j A 1 +
      (s*t) * pair x y i j 1 1 := by
  simp only [pair, residual, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

omit [CommGroup U] in
private theorem pair_sum (x y : U → R) (i j : U)
    (A : Fˣ → Matrix U U R) (s : Fˣ → R) :
    (∑ t, s t * pair x y i j 1 (A t)) + (∑ t, s t * pair x y i j (A t) 1) =
    pair x y i j 1 (∑ t, s t • A t) + pair x y i j (∑ t, s t • A t) 1 := by
  simp only [pair, one_mulVec, sum_mulVec, smul_mulVec, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

private theorem Hyp.mixed (a : Hyp P N T q c χ) (he : ε^2 = 1)
    (hh : h = χ (c⁻¹).val) (hx : J U R *ᵥ x = ε • x) (hy : J U R *ᵥ y = ε • y)
    (i j : U) :
    (∑ t, μ χ h ε t * pair x y i j 1 (M T q c t)) +
      (∑ t, μ χ h ε t * pair x y i j (M T q c t) 1) =
    4*(q:R)*(1+ε*h^2)*pair x y i j 1 1 -
      2*h * (pair x y i j 1 N + pair x y i j N 1 +
        ε * pair x y i j 1 P + ε * pair x y i j P 1) := by
  rw [pair_sum]
  simp only [pair, one_mulVec, a.weighted_apply he hh hx, a.weighted_apply he hh hy]
  ring

/-- Formula (11). On a pair of vectors in the sign eigenspace, the
alternating residual tensor equals the scalar obstruction to lifting. -/
theorem Hyp.residual_identity (a : Hyp P N T q c χ)
    (hs : (∑ t : Fˣ, χ t.val ^ 2) = 0)
    (he : ε^2 = 1) (hh : h = χ (c⁻¹).val)
    (hx : J U R *ᵥ x = ε • x) (hy : J U R *ᵥ y = ε • y)
    (i j : U) :
    (∑ t : Fˣ, pair x y i j
      (residual (M T q c t) (μ χ h ε t)) (residual (M T q c t) (μ χ h ε t))) +
    2 * (pair x y i j (residual P h) (residual N (ε*h)) +
         pair x y i j (residual N (ε*h)) (residual P h)) =
    2 * ((q:R)-1) * ((q:R)-ε*h^2) * (x i*y j - y i*x j) := by
  have hu : pair x y i j 1 1 = x i*y j - y i*x j := by simp [pair]
  simp only [pair_residual, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sub_sub, a.mixed he hh hx hy i j, ← Finset.sum_mul]
  simp_rw [← pow_two (μ χ h ε _)]
  rw [sum_mu_square a.card hs h he, ← hu]
  linear_combination a.corrected he hx hy i j

end Final

end BinaryKummer.Tensor
