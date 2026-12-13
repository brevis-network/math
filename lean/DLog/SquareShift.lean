import DLog.RationalGeometry

/-!
# Projecting a rectangular rational shift onto the column space

The Gram matrix keeps the original quadratic energy on the coefficient
space. The orthogonal residual of the shift contributes a constant squared
length and a constant phase. The phase identity holds for every invertible
square basis used to represent the coefficient space.
-/

namespace DLog.SquareShift

open Matrix Finset
open DLog.RationalGeometry (QMat QV inverse inverse_eq)

variable {ι : Type} [Fintype ι] {n : ℕ}

@[macro_inline] def gram (F : Matrix ι (Fin n) ℚ) : QMat n :=
  FastMatrix.tabulate (Fᵀ * F)

@[macro_inline] def center (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) : QV n :=
  inverse (gram F) *ᵥ (Fᵀ *ᵥ a)

@[macro_inline] def offset (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) : ι → ℚ :=
  a - F *ᵥ center F a

def delta (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) : ℚ :=
  let z := offset F a
  z ⬝ᵥ z

def turn (F : Matrix ι (Fin n) ℚ) (a ξ : ι → ℚ) : ℚ :=
  ξ ⬝ᵥ offset F a

@[macro_inline] def frequency (F : Matrix ι (Fin n) ℚ) (B : QMat n) (ξ : ι → ℚ) : QV n :=
  (inverse B)ᵀ *ᵥ (Fᵀ *ᵥ ξ)

variable {F : Matrix ι (Fin n) ℚ} {B : QMat n}

theorem gram_eq (F : Matrix ι (Fin n) ℚ) : gram F = Fᵀ * F :=
  FastMatrix.tabulate_eq _

theorem gram_dot (F : Matrix ι (Fin n) ℚ) (x y : QV n) :
    x ⬝ᵥ gram F *ᵥ y = (F *ᵥ x) ⬝ᵥ (F *ᵥ y) := by
  rw [gram_eq, ← mulVec_mulVec, dotProduct_mulVec x Fᵀ, vecMul_transpose]

private theorem square_nonneg (x : ι → ℚ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem gram_pos (hf : Function.Injective F.mulVec) : (gram F).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · apply isHermitian_iff_isSymm.mpr
    rw [IsSymm, gram_eq, transpose_mul, transpose_transpose]
  · intro x hx
    rw [star_trivial, gram_dot]
    exact lt_of_le_of_ne (square_nonneg _)
      (fun h => hx (hf ((dotProduct_self_eq_zero.mp h.symm).trans (mulVec_zero F).symm)))

theorem delta_nonneg (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) : 0 ≤ delta F a :=
  square_nonneg _

theorem normal_eq (hf : Function.Injective F.mulVec) (a : ι → ℚ) :
    gram F *ᵥ center F a = Fᵀ *ᵥ a := by
  have hu := (isUnit_iff_isUnit_det _).mp (gram_pos hf).isUnit
  rw [center, inverse_eq, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]

theorem offset_normal (hf : Function.Injective F.mulVec) (a : ι → ℚ) :
    Fᵀ *ᵥ offset F a = 0 := by
  rw [offset, mulVec_sub, mulVec_mulVec, ← gram_eq, normal_eq hf, sub_self]

theorem orthogonal (hf : Function.Injective F.mulVec) (a : ι → ℚ) (x : QV n) :
    offset F a ⬝ᵥ F *ᵥ x = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, offset_normal hf, zero_dotProduct]

theorem shift_eq (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) (x : QV n) :
    F *ᵥ x + a = offset F a + F *ᵥ (x + center F a) := by
  rw [offset, mulVec_add]
  abel

theorem energy_eq (hf : Function.Injective F.mulVec) (a : ι → ℚ) (x : QV n) :
    (F *ᵥ x + a) ⬝ᵥ (F *ᵥ x + a) =
      delta F a + (x + center F a) ⬝ᵥ gram F *ᵥ (x + center F a) := by
  have h := orthogonal hf a (x + center F a)
  have h' := (dotProduct_comm _ _).trans h
  rw [shift_eq, add_dotProduct, dotProduct_add, dotProduct_add, h, h', add_zero, zero_add,
    gram_dot]
  rfl

theorem frequency_dot (F : Matrix ι (Fin n) ℚ) (hB : B.det ≠ 0)
    (ξ : ι → ℚ) (x : QV n) :
    frequency F B ξ ⬝ᵥ B *ᵥ x = ξ ⬝ᵥ F *ᵥ x := by
  rw [frequency, inverse_eq, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB), one_mulVec, mulVec_transpose,
    ← dotProduct_mulVec]

theorem angle_eq (F : Matrix ι (Fin n) ℚ) (hB : B.det ≠ 0) (a ξ : ι → ℚ) (x : QV n) :
    ξ ⬝ᵥ (F *ᵥ x + a) =
      turn F a ξ + frequency F B ξ ⬝ᵥ (B *ᵥ x + B *ᵥ center F a) := by
  rw [shift_eq, dotProduct_add, ← mulVec_add, frequency_dot F hB, turn]

end DLog.SquareShift
