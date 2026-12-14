import BinaryKummer.MatrixBasic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# Correlations and weighted first moments on a Kummer circle

The ratio of two roots (inverting the second root before taking the ratio)
indexes a character sum of the counts `countN` and `countB`.  No division
in the coefficient ring is needed.  The two weighted first moments reduce
to the two excluded values of an auxiliary variable in the small field.
-/

namespace BinaryKummer.Sum

open Finset

variable {F R : Type*} [Field F] [CommRing R] [Fintype F] [DecidableEq F]

section Counts

variable (χ : F →*₀ R)

private theorem term (s : Fˣ) (a b : F) :
    (if tau (s:F) = a then χ (s:F) else 0) * H χ b =
      ∑ j : Fˣ, if tau (s:F) = a ∧ tau ((s / j : Fˣ):F) = b then χ (j:F) else 0 := by
  rw [H, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun t => ?_
  have he : s / (s*t) = t⁻¹ := by
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  have ht : tau ((t⁻¹ : Fˣ):F) = tau (t:F) := by
    rw [Units.val_inv_eq_inv_val, tau, tau, inv_inv, add_comm]
  rw [show (Equiv.mulLeft s) t = s*t from rfl, he, ht, Units.val_mul, map_mul]
  by_cases ha : tau (s:F) = a <;> simp [ha]

private theorem corr (x y x' y' : F) :
    (∑ t : Fˣ, H χ (jac t x y) * H χ (jac t x' y')) =
    ∑ j : Fˣ, χ (j:F) * (countN j x y x' y' : R) := by
  have h : ∀ (j : Fˣ), χ (j:F) * (countN j x y x' y' : R) =
      ∑ s : Fˣ, ∑ t : Fˣ, if solves j x y x' y' (s,t) then χ (j:F) else 0 := by
    intro j
    rw [countN, ← sum_boole, mul_sum, Fintype.sum_prod_type]
    simp only [mul_ite, mul_one, mul_zero]
  simp_rw [h]
  rw [sum_comm (f := fun j s : Fˣ =>
      ∑ t : Fˣ, if solves j x y x' y' (s,t) then χ (j:F) else 0)]
  conv_lhs =>
    arg 2
    ext t
    rw [H, sum_mul]
    arg 2
    ext s
    rw [term]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  rfl

private theorem edge_sum (x x' : F) :
    χ x * χ (x'⁻¹) = ∑ j : Fˣ, χ (j:F) * (edge j x x' : R) := by
  by_cases hx : x = 0
  · simp [hx, edge]
  by_cases hx' : x' = 0
  · simp [hx', hx, edge]
  let j : Fˣ := Units.mk0 (x / x') (div_ne_zero hx hx')
  have hj : x = (j:F) * x' := (div_mul_cancel₀ _ hx').symm
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · rw [edge, if_pos ⟨hj, hx⟩, Nat.cast_one, mul_one, ← map_mul, ← div_eq_mul_inv]
    rfl
  · intro b _ hb
    have hne : x ≠ (b:F) * x' := fun h => hb (Units.ext ((mul_left_inj' hx').mp (h.symm.trans hj)))
    simp [edge, hne]

/-- Regroup the four-index correlation by the multiplicative ratio `j`.
The last four products contribute all four endpoint corrections, including
their multiplicities when the ratio is one. -/
theorem expand (x y x' y' : F) :
    (∑ t : Fˣ, H χ (jac t x y) * H χ (jac t x' y')) +
      χ x * χ (x'⁻¹) + χ (x⁻¹) * χ x' + χ y * χ (y'⁻¹) + χ (y⁻¹) * χ y' =
    ∑ j : Fˣ, χ (j:F) * ((countN j x y x' y' + countB j x y x' y' : ℕ) : R) := by
  rw [corr, mul_comm (χ (x⁻¹)), mul_comm (χ (y⁻¹)), edge_sum χ x x',
    edge_sum χ x' x, edge_sum χ y y', edge_sum χ y' y]
  simp only [countB, Nat.cast_add, mul_add, sum_add_distrib, add_assoc]

end Counts

section First

variable [CharP F 2]

omit [Fintype F] [DecidableEq F] in
/-- After setting the root equal to `t*w`, multiplication by `t` produces
a linear equation in the bijective parameter `t²`. -/
private theorem ratio_equation (t w : Fˣ) (x y : F) :
    tau ((t * w : Fˣ):F) = jac t x y ↔
      (t:F)^2 * ((w:F)+x) = (w:F)⁻¹+y := by
  rw [← CharTwo.add_eq_zero, ← CharTwo.add_eq_zero (a := (t:F)^2 * ((w:F)+x))]
  have h : (t:F) * (tau (↑(t*w):F) + jac t x y) =
      (t:F)^2 * ((w:F)+x) + ((w:F)⁻¹+y) := by
    rw [tau, jac, Units.val_mul, mul_add, mul_add, mul_add, mul_div_cancel₀ _ t.ne_zero,
      mul_inv, ← mul_assoc (t:F) (t:F)⁻¹, mul_inv_cancel₀ t.ne_zero]
    ring
  rw [← h]
  simp [t.ne_zero]

omit [DecidableEq F] in
private theorem one_solution (b u : F) (hb : b ≠ 0) (hu : u ≠ 0) :
    ∃! t : Fˣ, (t:F)^2*b = u := by
  obtain ⟨v,hv⟩ := (Finite.injective_iff_surjective.mp CharTwo.sq_injective) (u/b)
  have h : v ^ 2 * b = u := (eq_div_iff hb).mp hv
  have hv0 : v ≠ 0 := by
    intro he
    exact hu (by simpa [he] using h.symm)
  refine ⟨Units.mk0 v hv0, h, fun t ht => Units.ext ?_⟩
  exact CharTwo.sq_injective ((mul_left_inj' hb).mp (ht.trans h.symm))

private theorem sum_over_t (χ : F →*₀ R) (w : Fˣ) (x y : F) (hxy : x*y ≠ 1) :
    (∑ t : Fˣ, if tau ((t * w : Fˣ):F) = jac t x y then χ (w:F) else 0) =
    χ (w:F) - (if (w:F) = x then χ (w:F) else 0) -
      (if (w:F) = y⁻¹ then χ (w:F) else 0) := by
  simp_rw [ratio_equation, ← inv_eq_iff_eq_inv (a := (w:F)) (b := y)]
  by_cases hx : (w:F) = x
  · have hy : (w:F)⁻¹ ≠ y :=
      fun h => hxy (by rw [← hx, ← h, mul_inv_cancel₀ w.ne_zero])
    have hu : (w:F)⁻¹ + y ≠ 0 := fun h => hy (CharTwo.add_eq_zero.mp h)
    simp [← hx, hy, CharTwo.add_self_eq_zero, Ne.symm hu]
  by_cases hy : (w:F)⁻¹ = y
  · have hb : (w:F)+x ≠ 0 := fun h => hx (CharTwo.add_eq_zero.mp h)
    simp [← hy, hx, CharTwo.add_self_eq_zero, hb]
  have hb : (w:F)+x ≠ 0 := fun h => hx (CharTwo.add_eq_zero.mp h)
  have hu : (w:F)⁻¹ + y ≠ 0 := fun h => hy (CharTwo.add_eq_zero.mp h)
  obtain ⟨t,ht,ht'⟩ := one_solution _ _ hb hu
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · simp [ht, hx, hy]
  · exact fun s _ hs => if_neg (fun h => hs (ht' s h))

omit [CharP F 2] in
private theorem eval_unit_sum (χ : F →*₀ R) (x : F) :
    (∑ w : Fˣ, if (w:F) = x then χ (w:F) else 0) = χ x := by
  by_cases hx : x = 0
  · simp [hx]
  let v := Units.mk0 x hx
  rw [sum_eq_single_of_mem v (mem_univ _)]
  · simp [v]
  · exact fun s _ hs => if_neg fun h => hs (Units.ext h)

variable (χ : F →*₀ R)

/-- The inverse-weighted scalar moment. -/
theorem scalar_inv (hs : (∑ t : Fˣ, χ (t:F)) = 0) (x y : F) (hxy : x*y ≠ 1) :
    (∑ t : Fˣ, χ (↑(t⁻¹):F) * H χ (jac t x y)) = -χ x - χ (y⁻¹) := by
  have he (t : Fˣ) : χ (↑(t⁻¹):F) * H χ (jac t x y) =
      ∑ w : Fˣ, if tau ((t*w : Fˣ):F) = jac t x y then χ (w:F) else 0 := by
    rw [H, mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun w => ?_
    rw [show Equiv.mulLeft t w = t*w from rfl, mul_ite, mul_zero, ← map_mul, ← Units.val_mul,
      inv_mul_cancel_left]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [sum_over_t χ _ x y hxy]
  rw [sum_sub_distrib, sum_sub_distrib, hs, zero_sub, eval_unit_sum, eval_unit_sum]

/-- Inversion exchanges both scalar parameters and both weights. -/
theorem scalar (hs : (∑ t : Fˣ, χ (t:F)) = 0) (x y : F) (hxy : x*y ≠ 1) :
    (∑ t : Fˣ, χ (t:F) * H χ (jac t x y)) = -χ (x⁻¹) - χ y := by
  have hyx : y*x ≠ 1 := by rwa [mul_comm]
  rw [sub_eq_add_neg, add_comm, ← sub_eq_add_neg, ← scalar_inv χ hs y x hyx]
  refine Fintype.sum_equiv (Equiv.inv Fˣ) _ _ fun t => ?_
  rw [show (Equiv.inv Fˣ) t = t⁻¹ from rfl, inv_inv]
  simp only [jac, Units.val_inv_eq_inv_val, div_eq_mul_inv, inv_inv]
  congr 2
  ring

variable {K U : Type*} [Field K] [CommGroup U] [Fintype U] [DecidableEq U] {q : ℕ}

private theorem timesJ (A : Matrix U U R) (i a : U) :
    (A * J U R) i a = A i a⁻¹ := by
  simp [Matrix.mul_apply, J, ← inv_eq_iff_eq_inv, mul_ite]

/-- First matrix moment weighted by the inverse character. -/
theorem first_inv (A : Circle F K U q) (c : Fˣ)
    (hs : (∑ t : Fˣ, χ (t:F)) = 0)
    (hxy : ∀ i a, A.X c i a * A.Y c i a ≠ 1) :
    (∑ t : Fˣ, χ (t⁻¹).val • T A c χ t) = -P A c χ - N A c χ * J U R := by
  ext i a
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, T, Matrix.of_apply,
    Matrix.sub_apply, Matrix.neg_apply, timesJ, P, N]
  exact scalar_inv χ hs _ _ (hxy i a)

/-- First matrix moment weighted by the character. -/
theorem first (A : Circle F K U q) (c : Fˣ)
    (hs : (∑ t : Fˣ, χ (t:F)) = 0)
    (hxy : ∀ i a, A.X c i a * A.Y c i a ≠ 1) :
    (∑ t : Fˣ, χ t.val • T A c χ t) = -N A c χ - P A c χ * J U R := by
  ext i a
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, T, Matrix.of_apply,
    Matrix.sub_apply, Matrix.neg_apply, timesJ, P, N]
  exact scalar χ hs _ _ (hxy i a)

end First

end BinaryKummer.Sum
