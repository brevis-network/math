import BinaryTwo.Basic
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# The isolated coefficient interval survives a residue projection

Every output exponent of the translated operator lies between one
quarter and five quarters of a period to the right of its source.
Consequently two sources contributing to one output differ by at
most one period. The separation argument is uniform in the field.
-/

namespace BinaryTwo.Window

open BinaryHermite Polynomial

variable {K : Type*} [Field K] {d s : ℕ} {Z P : K[X]}

/-- Transfer a residue bound from the entire trace expansion to the
isolated summand alone. -/
theorem transfer (sz : Size d s) (hP : P.natDegree ≤ 2*d*s)
    (heq : ∀ i, s+s*s/8+2*d*s+2 ≤ i → i ≤ s+s*s/2-1 →
      Z.coeff i = (X^(s+s*s/4+1)*P).coeff i)
    (op : K[X] → K[X]) (hsub : ∀ A B, op (A-B) = op A - op B)
    (hm : ∀ A n, (op A).coeff n ≠ 0 →
      ∃ i, A.coeff i ≠ 0 ∧ i+s/4 ≤ n ∧ n ≤ i+5*s/4)
    (hw : W s (2*d+2) (op Z)) : W s (2*d+2) (op (X^(s+s*s/4+1)*P)) := by
  let Z₀ := X^(s+s*s/4+1)*P
  intro n hn
  apply hw
  intro he
  have hdiff : (op (Z-Z₀)).coeff n ≠ 0 := by
    rw [hsub,coeff_sub,he,zero_sub]
    exact neg_ne_zero.mpr hn
  obtain ⟨i,hi,h₁,h₂⟩ := hm Z₀ n hn
  obtain ⟨j,hj,h₃,h₄⟩ := hm (Z-Z₀) n hdiff
  have hlo : s+s*s/4+1 ≤ i := by
    by_contra! h
    exact hi (by rw [show Z₀ = X^(s+s*s/4+1)*P from rfl, coeff_X_pow_mul', if_neg h.not_ge])
  have hu : i ≤ s+s*s/4+1+2*d*s := (le_natDegree_of_ne_zero hi).trans
    (natDegree_mul_le.trans (by rw [natDegree_X_pow]; exact Nat.add_le_add_left hP _))
  have hlarge := Nat.mul_le_mul_right s sz.hs
  rw [Nat.mul_assoc] at hlarge hu
  have hds : 2*s ≤ d*s := Nat.mul_le_mul_right _ sz.hd
  have hs : 64 ≤ s := by have := sz.hd; have := sz.hs; omega
  apply hj
  rw [coeff_sub]
  exact sub_eq_zero.mpr (heq j (by rw [Nat.mul_assoc 2 d s]; omega) (by omega))

/-- The monomial shifts used for polynomial rather than Laurent
representatives do not affect the order at a nonzero point. -/
theorem multiplicity {ξ : K} (hξ : ξ ≠ 0) (hP : P ≠ 0) (n : ℕ) :
    rootMultiplicity ξ (X^n * P) = rootMultiplicity ξ P := by
  have hne : ¬ IsRoot (X^n) ξ := by
    rw [IsRoot,eval_pow,eval_X]
    exact pow_ne_zero _ hξ
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n X_ne_zero) hP),
    rootMultiplicity_eq_zero hne,zero_add]

end BinaryTwo.Window
