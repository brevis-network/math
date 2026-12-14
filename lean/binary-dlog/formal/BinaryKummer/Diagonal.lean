import BinaryKummer.MatrixBasic
import Mathlib.Algebra.CharP.Two

/-!
# The diagonal correction in the four-index identity

The orbit may be smaller than four. The proof uses the union of the
four conditions, rather than counting a repeated orbit element twice.
-/

namespace BinaryKummer.Diagonal

variable {U : Type*} [CommGroup U] [DecidableEq U]

/-- Membership in the orbit under simultaneous inversion and transposition. -/
def same (i j a b : U) : ℕ :=
  if (i=j ∧ a=b) ∨ (i=j⁻¹ ∧ a=b⁻¹) ∨ (i=b ∧ a=j) ∨ (i=b⁻¹ ∧ a=j⁻¹)
    then 1 else 0

/-- Contributions of the identity and the inversion permutation. -/
def extra (i j a b : U) : ℕ :=
  (if a=i ∧ b=j then 1 else 0) + (if a=i⁻¹ ∧ b=j⁻¹ then 1 else 0)

private theorem distinct_case (hfix : ∀ z : U, z=z⁻¹ → z=1)
    (i j a b : U) (h₁ : ¬(i=j ∧ a=b)) (h₂ : ¬(i=j⁻¹ ∧ a=b⁻¹)) :
    same i j a b = extra i j b a := by
  have he : (i=b ∧ a=j) ↔ (b=i ∧ a=j) := and_congr eq_comm Iff.rfl
  have hi : (i=b⁻¹ ∧ a=j⁻¹) ↔ (b=i⁻¹ ∧ a=j⁻¹) := by
    exact and_congr (eq_comm.trans inv_eq_iff_eq_inv) Iff.rfl
  have hd : ¬((b=i ∧ a=j) ∧ (b=i⁻¹ ∧ a=j⁻¹)) := by
    rintro ⟨⟨rfl,rfl⟩,hb,ha⟩
    rw [hfix b hb, hfix a ha] at h₁
    exact h₁ ⟨rfl,rfl⟩
  unfold same extra
  rw [if_congr (show ((i = j ∧ a = b) ∨ (i = j⁻¹ ∧ a = b⁻¹) ∨
      (i = b ∧ a = j) ∨ (i = b⁻¹ ∧ a = j⁻¹)) ↔
      ((b = i ∧ a = j) ∨ (b = i⁻¹ ∧ a = j⁻¹)) by
        rw [he, hi, or_iff_right h₁, or_iff_right h₂]) rfl rfl]
  split_ifs <;> grind

theorem swap (hfix : ∀ z : U, z=z⁻¹ → z=1) (i j a b : U) :
    same i j a b + extra i j a b = same i j b a + extra i j b a := by
  by_cases h₁ : i=j ∧ a=b
  · rw [h₁.2]
  have h₁' : ¬(i=j ∧ b=a) := fun h => h₁ ⟨h.1,h.2.symm⟩
  by_cases h₂ : i=j⁻¹ ∧ a=b⁻¹
  · obtain ⟨rfl, rfl⟩ := h₂
    simp only [same, extra, inv_inv, and_self, or_true, true_or, ↓reduceIte]
    have hA : b⁻¹=j⁻¹ ↔ b=j := inv_inj
    have hB : b⁻¹=j ↔ b=j⁻¹ := inv_eq_iff_eq_inv
    simp only [hA,hB,and_self]
    omega
  have h₂' : ¬(i=j⁻¹ ∧ b=a⁻¹) := fun h => h₂ ⟨h.1, by rw [h.2, inv_inv]⟩
  rw [distinct_case hfix i j a b h₁ h₂, distinct_case hfix i j b a h₁' h₂']
  omega

omit [DecidableEq U] in
theorem circle_fixed {F K : Type*} [Field F] [Field K] [CharP K 2] {q : ℕ}
    (A : Circle F K U q) (z : U) (hz : z = z⁻¹) : z = 1 := by
  apply A.inj
  apply frobenius_inj K 2
  have hs : z*z=1 := (congrArg (z*·) hz).trans (mul_inv_cancel z)
  rw [frobenius_def, frobenius_def, ← map_pow, sq, hs, map_one, one_pow]

variable {R : Type*} [CommRing R]

theorem extra_cast (i j a b : U) :
    (extra i j a b : R) = (1 : Matrix U U R) i a * (1 : Matrix U U R) j b +
      J U R i a * J U R j b := by
  simp only [extra, J, Matrix.of_apply, Matrix.one_apply, Nat.cast_add, apply_ite Nat.cast,
    Nat.cast_one, Nat.cast_zero]
  have ii (p q : Prop) [Decidable p] [Decidable q] :
      (if p ∧ q then (1:R) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
    split_ifs <;> simp <;> grind
  simp only [ii, show a=i ↔ i=a from eq_comm, show b=j ↔ j=b from eq_comm]

end BinaryKummer.Diagonal
