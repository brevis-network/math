import BinaryHermite.Equations
import BinaryHermite.Local
import BinaryLog.ReadCoefficients

/-!
# Reading the digits from the recovered polynomial

Each linear factor has exactly one root, and the roots are distinct.
The multiplicity at the i-th root recovers the i-th digit regardless
of the nonzero scalar multiplying the table. The executable version
takes the coefficient vector and searches the finite Taylor expansion.
-/

namespace BinaryHermite

open Polynomial
open BinaryLog.Reconstruct.ScalarSystem

variable {K : Type*} [Field K] {d n q : ℕ}
  {b : Fin d → K} {P : K[X]} {u : K}

/-- Read the d multiplicities of the known linear factors. -/
noncomputable def read (b : Fin d → K) (P : K[X]) (i : Fin d) : ℕ :=
  P.rootMultiplicity (-(b i)⁻¹)

/-- The dual coordinates distinguish all factors. -/
theorem factor_multiplicity (hb : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    (i j : Fin d) :
    (factor (b j)).rootMultiplicity (-(b i)⁻¹) = if i = j then 1 else 0 := by
  classical
  have he : factor (b j) = C (b j) * (X - C (-(b j)⁻¹)) := by
    rw [factor,map_neg,sub_neg_eq_add,mul_add,← map_mul,mul_inv_cancel₀ (hb j),map_one,add_comm]
  rw [he,rootMultiplicity_mul (he ▸ factor_ne_zero (b j)),rootMultiplicity_C,zero_add,
    rootMultiplicity_X_sub_C]
  simp [hi.eq_iff]

private theorem order_product (b : Fin d → K) (y : Fin d → ℕ) (x : K)
    (s : Finset (Fin d)) :
    rootMultiplicity x (∏ j ∈ s, factor (b j) ^ y j) =
      ∑ j ∈ s, y j * rootMultiplicity x (factor (b j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp : ∏ j ∈ s, factor (b j) ^ y j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (factor_ne_zero (b j)))
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (factor_ne_zero (b i))) hp),
      Local.order_pow x (factor_ne_zero (b i)),ih]

theorem read_actual (hb : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    (y : Fin d → ℕ) (hu : u ≠ 0) : read b (actual b y u) = y := by
  funext i
  rw [read,actual,rootMultiplicity_mul (actual_ne_zero b y hu),rootMultiplicity_C,
    zero_add,powers,order_product]
  simp [factor_multiplicity hb hi]

/-- Even the unknown scaling factor is the constant coefficient. -/
theorem actual_constant (b : Fin d → K) (y : Fin d → ℕ) (u : K) :
    (actual b y u).eval 0 = u := by
  simp [actual,powers,factor,eval_prod]

/-- Two such products are equal exactly when both the scalar and
the digit vector agree. -/
theorem actual_injective (hb : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    {y y' : Fin d → ℕ} {u' : K} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (he : actual b y u = actual b y' u') : y = y' ∧ u = u' := by
  have hy := congrArg (read b) he
  rw [read_actual hb hi y hu,read_actual hb hi y' hu'] at hy
  exact ⟨hy,by rw [← actual_constant b y u,he,actual_constant]⟩

section Coefficients

variable [DecidableEq K]

/-- Finite code on the available field coefficients. No root
factorization, extension field search, or evaluation oracle is used. -/
def readCoeffs (b : Fin d → K) (v : Fin n → K) (i : Fin d) : ℕ :=
  multAt v (-(b i)⁻¹)

theorem readCoeffs_lt (b : Fin d → K) (v : Fin n → K) (hn : 0 < n) (i : Fin d) :
    readCoeffs b v i < n := multAt_lt v _ hn

variable [CharP K 2]

theorem readCoeffs_eq (b : Fin d → K) (hP : P.natDegree < n) :
    readCoeffs b (fun j : Fin n => P.coeff j.val) = read b P :=
  funext fun _ => multAt_coeff P hP _

theorem readCoeffs_actual (hb : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    (y : Fin d → ℕ) (hu : u ≠ 0)
    (hP : (actual b y u).natDegree < n) :
    readCoeffs b (fun j : Fin n => (actual b y u).coeff j.val) = y :=
  (readCoeffs_eq b hP).trans (read_actual hb hi y hu)

/-- A vector of length d*q+1 suffices simultaneously for all valid
tables. The hypothesis allows leading zero coefficients. -/
theorem readCoeffs_digits (hb : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    {y : Fin d → ℕ} (hy : ∀ i, y i < q) (hu : u ≠ 0)
    (v : Fin (d*q+1) → K)
    (hv : ∀ j, v j = (actual b y u).coeff j.val) : readCoeffs b v = y := by
  rw [funext hv]
  apply readCoeffs_actual hb hi y hu
  apply Nat.lt_succ_of_le
  apply (actual_degree_le b y u).trans
  have he : ∑ _i : Fin d, q = d*q := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [← he]
  exact Finset.sum_le_sum fun i _ => (hy i).le

end Coefficients
end BinaryHermite
