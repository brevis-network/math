import DLog.PairPoisson
import DLog.BallTheta
import DLog.RationalGeometry

/-!
# Rational lattice calls and precision for a real paired node

The exact lattice data have rational entries. A certified lattice
approximation and a certified approximation of the scalar prefactor
give the tolerance used by shell interpolation after one final rounding.
-/

namespace DLog.PairNode

open Matrix PairPoisson
open RationalGeometry (QMat QCols QV castMatrix castVec)
open Precision (eps)
open BallInterpolation (value)

variable {d k m : ℕ}

section Lattice

variable {ι κ : Type}

noncomputable def embed (F : Matrix ι κ ℚ) := F.map (Rat.cast : ℚ → ℝ)

noncomputable def vector (a : ι → ℚ) (i : ι) : ℝ := a i

theorem embed_basis (σ : ℚ) (A : QCols k d) (R : QCols m d) :
    embed (basis σ A R) = basis (σ : ℝ) (castMatrix A) (castMatrix R) := by
  have he := RationalGeometry.cast_mul R Aᵀ
  rw [RationalGeometry.cast_transpose] at he
  ext i j
  cases i <;> cases j
  · simp [basis, embed, Matrix.one_apply]
    split <;> simp
  · simp [basis, embed]
  · simp only [basis, embed, Matrix.map_apply, fromBlocks_apply₂₁, Matrix.neg_apply,
      Rat.cast_neg, ← he]
    rfl
  · rfl

theorem vector_shift (k : ℕ) (R : QCols m d) (c : QV d) :
    vector (shift k R c) = shift k (castMatrix R) (castVec c) := by
  rw [shift, shift, ← RationalGeometry.cast_mulVec, ← RationalGeometry.cast_neg]
  funext i
  cases i with
  | inl i => simp [vector]
  | inr i => rfl

theorem vector_modulation (k : ℕ) (R : QCols m d) (G : QMat d) (β : QV d) :
    vector (modulation k R G β) = modulation k (castMatrix R) (castMatrix G) (castVec β) := by
  rw [modulation, modulation, ← RationalGeometry.cast_mulVec]
  exact vector_shift k R _

theorem cast_factor {G : QMat d} {R : QCols m d} (hr : Rᵀ * R = G⁻¹) :
    (castMatrix R)ᵀ * castMatrix R = (castMatrix G)⁻¹ := by
  rw [← RationalGeometry.cast_transpose, ← RationalGeometry.cast_mul, hr,
    RationalGeometry.cast_inv]

/-- The exact shifted lattice sum for the entries supplied to an evaluator. -/
noncomputable def lattice [Fintype ι] [Fintype κ] (F : Matrix ι κ ℚ) (a ξ : ι → ℚ) : ℂ :=
  theta (embed F) (vector a) (vector ξ)

theorem lattice_eq (σ : ℚ) (G : QMat d) (β : QV d) (A : QCols k d) (c : QV d) (R : QCols m d) :
    lattice (basis σ A R) (shift k R c) (modulation k R G β) =
      theta (basis (σ : ℝ) (castMatrix A) (castMatrix R)) (shift k (castMatrix R) (castVec c))
        (modulation k (castMatrix R) (castMatrix G) (castVec β)) := by
  rw [lattice, embed_basis, vector_shift, vector_modulation]

theorem initial_eq {σ : ℚ} (hs : 0 < σ) {G : QMat d} (hG : (castMatrix G).PosDef)
    {R : QCols m d} (hr : Rᵀ * R = G⁻¹) (β : QV d) (δ : ℚ) (A : QCols k d) (c : QV d) :
    (∑' p, initial (σ : ℝ) (castMatrix G) (castVec β) (δ : ℝ) (castMatrix A) (castVec c) p) =
      (prefactor (castMatrix G) (δ : ℝ) : ℂ) *
        lattice (basis σ A R) (shift k R c) (modulation k R G β) := by
  rw [lattice_eq]
  exact (joint_theta (Rat.cast_pos.mpr hs) hG (cast_factor hr) _ _ _ _).2.2

end Lattice

/-- Common absolute precision for the prefactor and the theta value. -/
def guardBits (T u b : ℕ) : ℕ := T + u + 20 * b + 8

/-- Multiply exactly in ℚ and round once in each component. -/
def approx (T : ℕ) (q : ℚ) (z : ℚ × ℚ) : ℚ × ℚ := BallTheta.roundPair T (q * z.1, q * z.2)

private theorem value_mul (q : ℚ) (z : ℚ × ℚ) :
    value (q * z.1, q * z.2) = ((q : ℝ) : ℂ) * value z := by
  apply Complex.ext <;> simp [value]

/-- A product estimate with arbitrary binary magnitude bounds on both inputs. -/
theorem product_error {T t u v : ℕ} {x y x' y' : ℂ} (ht : T + u + v + 4 ≤ t)
    (hx : ‖x‖ ≤ (2 : ℝ)^v) (hy : ‖y‖ ≤ (2 : ℝ)^u)
    (ex : ‖x' - x‖ ≤ eps t) (ey : ‖y' - y‖ ≤ eps t) :
    ‖x' * y' - x * y‖ ≤ eps (T + 1) := by
  have hx' : ‖x'‖ ≤ (2 : ℝ)^(v + 1) := by
    have h := norm_sub_le_norm_sub_add_norm_sub x' x 0
    rw [sub_zero, sub_zero] at h
    rw [pow_succ]
    linarith [Precision.eps_le_one t, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := v)]
  refine (Precision.mul_error hx' hy ex ey).trans ?_
  rw [mul_comm (eps _)]
  refine (add_le_add (Precision.scale_eps_le (k := T + 2) (by omega))
    (Precision.scale_eps_le (k := T + 2) (by omega))).trans ?_
  rw [← two_mul]
  simpa only [pow_one] using
    (Precision.scale_eps_le (by omega : 1 + (T + 1) ≤ T + 2))

/-- Precision transfer to the complex sample required by ball interpolation. -/
theorem approx_error {T u b : ℕ} {a : ℝ} {w : ℂ} {q : ℚ} {z : ℚ × ℚ}
    (ha : |a| ≤ (2 : ℝ)^(17*b)) (hw : ‖w‖ ≤ (2 : ℝ)^u)
    (eq : |(q : ℝ) - a| ≤ eps (guardBits T u b))
    (ez : ‖value z - w‖ ≤ eps (guardBits T u b)) :
    ‖value (approx T q z) - (a : ℂ) * w‖ ≤ eps T := by
  have hq : ‖((q : ℝ) : ℂ) - (a : ℂ)‖ ≤ eps (guardBits T u b) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact eq
  have ha' : ‖(a : ℂ)‖ ≤ (2 : ℝ)^(17*b) := by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have hr := BallTheta.roundPair_error T (q * z.1, q * z.2)
  rw [value_mul] at hr
  refine (norm_sub_le_norm_sub_add_norm_sub _ (((q : ℝ) : ℂ) * value z) _).trans ?_
  have hp := product_error (T := T) (by unfold guardBits; omega) ha' hw hq ez
  refine (add_le_add (hr.trans (Precision.eps_anti (by omega : T + 1 ≤ T + 3))) hp).trans ?_
  rw [← two_mul]
  simpa only [pow_one] using (Precision.scale_eps_le (by omega : 1 + T ≤ T + 1))

end DLog.PairNode
