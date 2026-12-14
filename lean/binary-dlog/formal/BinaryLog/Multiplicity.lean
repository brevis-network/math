import BinaryLog.Gap

/-!
# Recovering digits from the factored polynomial

For distinct nonzero coefficients, the individual linear factors have
distinct roots. Their root multiplicities determine all the exponents.
The argument works over fields of any characteristic.
-/

open Polynomial Finset

namespace BinaryLog.Gap

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The multiplicity of the prescribed root is exactly its digit. -/
theorem factors_multiplicity (β : ι → K) (inj : Function.Injective β)
    (hne : ∀ i, β i ≠ 0) (a : ι → ℕ) (i : ι) :
    (factors β a).rootMultiplicity (-(β i)⁻¹) = a i := by
  classical
  let G := (∏ j ∈ univ.erase i, (1 + C (β j) * X) ^ a j) * C (β i) ^ a i
  have he : factors β a = G * (X - C (-(β i)⁻¹)) ^ a i := by
    have hf : 1 + C (β i) * X = C (β i) * (X - C (-(β i)⁻¹)) := by
      rw [mul_sub, ← map_mul, mul_neg, mul_inv_cancel₀ (hne i), map_neg, map_one]
      ring
    rw [factors, ← Finset.prod_erase_mul _ _ (mem_univ i), hf, mul_pow, ← mul_assoc]
  have heval : G.eval (-(β i)⁻¹) ≠ 0 := by
    unfold G
    rw [eval_mul, eval_prod, eval_pow, eval_C]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (pow_ne_zero _ (hne i))
    intro j hj
    rw [eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X, mul_neg, ← sub_eq_add_neg]
    refine pow_ne_zero _ (sub_ne_zero.mpr ?_)
    intro hz
    have hj' := (mem_erase.mp hj).1
    apply hj'
    apply inj
    have ht := congrArg (fun x => x * β i) hz
    simpa [mul_assoc, hne i] using ht.symm
  have hG : G ≠ 0 := fun h => heval (by rw [h, eval_zero])
  rw [he, rootMultiplicity_mul_X_sub_C_pow hG, rootMultiplicity_eq_zero heval, zero_add]

/-- Thus equality of the coefficient vectors implies equality of the digits. -/
theorem factors_injective (β : ι → K) (inj : Function.Injective β)
    (hne : ∀ i, β i ≠ 0) : Function.Injective (factors β) := by
  intro a b hab
  funext i
  rw [← factors_multiplicity β inj hne a i, hab, factors_multiplicity β inj hne b i]

theorem digits_of_coeff_eq (β : ι → K) (inj : Function.Injective β)
    (hne : ∀ i, β i ≠ 0) {a b : ι → ℕ}
    (h : (factors β a).coeff = (factors β b).coeff) : a = b :=
  factors_injective β inj hne (Polynomial.ext fun n => congrFun h n)

end BinaryLog.Gap
