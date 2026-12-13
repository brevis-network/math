import DLog.SquareShift
import DLog.SquareApprox
import DLog.SquareSeries
import DLog.SquareStability

/-!
# A rank-preserving reduction from rectangular to square theta

Project the shift and keep the orthogonal residual in an exact scalar.
Round the Cholesky pivots upwards, recomputing the modulation exactly
in the new rational basis. Relative energy errors are charged against
a Gaussian of half the original decay rate. The square lattice has one
column per original column, regardless of the ambient row count.
-/

namespace DLog.SquareTheta

open Matrix Real
open DLog.RationalGeometry (QMat QV)
open DLog.Triangular (Z)
open DLog.PairNode (lattice)
open DLog.PairReference (position energy)
open DLog.SquareShift (gram center delta turn frequency)
open DLog.SquareSeries (height term scalar gain)
open DLog.SquareStability (kernel)
open DLog.RationalInput (value)
open DLog.Precision (eps)

variable {ι : Type} [Fintype ι] {n : ℕ} {F : Matrix ι (Fin n) ℚ}

/-- Frame of the column space before rounding. -/
def projected (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) := F *ᵥ center F a

def shift (F : Matrix ι (Fin n) ℚ) (B : QMat n) (a : ι → ℚ) := B *ᵥ center F a

private theorem min_energy (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) (z : Z n) :
    energy F (projected F a) z =
      let x := (fun i => (z i : ℚ)) + center F a
      x ⬝ᵥ (gram F *ᵥ x) := by
  dsimp only [energy, position, projected]
  rw [← mulVec_add, SquareShift.gram_dot]

theorem split_term (hf : Function.Injective F.mulVec) (a ξ : ι → ℚ) (z : Z n) :
    term F a ξ z =
      scalar (delta F a) (turn F a ξ) * term F (projected F a) ξ z := by
  have he : energy F a z = delta F a + energy F (projected F a) z := by
    rw [min_energy]
    exact SquareShift.energy_eq hf a _
  have ha : ξ ⬝ᵥ position F a z =
      turn F a ξ + ξ ⬝ᵥ position F (projected F a) z := by
    simp only [position, SquareShift.turn, SquareShift.offset, projected, dotProduct_sub,
      dotProduct_add]; ring
  rw [term, he, ha, Rat.cast_add, Rat.cast_add, mul_add, Real.exp_add, Complex.ofReal_mul,
    Poisson.e_add, SquareSeries.scalar, term]
  ring

theorem split_lattice (hf : Function.Injective F.mulVec) (a ξ : ι → ℚ) :
    lattice F a ξ = scalar (delta F a) (turn F a ξ) * lattice F (projected F a) ξ := by
  rw [← SquareSeries.term_sum hf, ← SquareSeries.term_sum hf, ← tsum_mul_left]
  exact tsum_congr (split_term hf a ξ)

def precision (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) (t : ℕ) :=
  t + height F (projected F a) + 2

def basis (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) (t : ℕ) :=
  SquareApprox.approx (gram F) (precision F a t)

theorem det_ne_zero (hf : Function.Injective F.mulVec) (a : ι → ℚ) (t : ℕ) :
    (basis F a t).det ≠ 0 :=
  SquareApprox.det_ne_zero (SquareShift.gram_pos hf) _

noncomputable def lifted (F : Matrix ι (Fin n) ℚ) (a : ι → ℚ) (z : Z n) :=
  (energy F a z : ℝ)

theorem relative (hf : Function.Injective F.mulVec) (a : ι → ℚ) (t : ℕ) (z : Z n) :
    let B := basis F a t
    let u := lifted F (projected F a) z
    let v := lifted B (shift F B a) z
    u ≤ v ∧ v ≤ (1 + (1 / 2 : ℝ) ^ precision F a t) * u := by
  let B := basis F a t
  let x := (fun i => (z i : ℚ)) + center F a
  have hs : energy B (shift F B a) z = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    simp only [energy, shift, position, x, mulVec_add]
  have he := SquareApprox.bounds (SquareShift.gram_pos hf) (precision F a t) x
  change x ⬝ᵥ (gram F *ᵥ x) ≤ (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ∧
    (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ (1 + (1 / 2 : ℚ) ^ precision F a t) * (x ⬝ᵥ (gram F *ᵥ x)) at he
  change (energy F (projected F a) z : ℝ) ≤ (energy B (shift F B a) z : ℝ) ∧
    (energy B (shift F B a) z : ℝ) ≤ (1 + (1 / 2 : ℝ) ^ precision F a t) *
      (energy F (projected F a) z : ℝ)
  rw [hs, min_energy]
  constructor
  · exact Rat.cast_le.mpr he.1
  · have h := Rat.cast_le (K := ℝ) |>.mpr he.2
    push_cast at h
    exact h

noncomputable def phase (F : Matrix ι (Fin n) ℚ) (a ξ : ι → ℚ) (z : Z n) :=
  Poisson.e ((ξ ⬝ᵥ position F (projected F a) z : ℚ) : ℝ)

theorem term_eq {B : QMat n} (hB : B.det ≠ 0) (F : Matrix ι (Fin n) ℚ)
    (a ξ : ι → ℚ) (z : Z n) :
    term B (shift F B a) (frequency F B ξ) z =
      kernel (lifted B (shift F B a)) (phase F a ξ) z := by
  have he : frequency F B ξ ⬝ᵥ position B (shift F B a) z =
      ξ ⬝ᵥ position F (projected F a) z := by
    rw [position, position, shift, projected, ← mulVec_add, ← mulVec_add,
      SquareShift.frequency_dot F hB]
  rw [term, he]
  rfl

theorem change_error (hf : Function.Injective F.mulVec) (a ξ : ι → ℚ) (t : ℕ) :
    let B := basis F a t
    ‖lattice B (shift F B a) (frequency F B ξ) - lattice F (projected F a) ξ‖ ≤ eps (t+1) := by
  let B := basis F a t
  have hd : B.det ≠ 0 := det_ne_zero hf a t
  have hm := SquareSeries.mass hf (projected F a)
  have ha (z : Z n) : 0 ≤ lifted F (projected F a) z :=
    Rat.cast_nonneg.mpr (PairReference.energy_nonneg ..)
  have hu (z : Z n) : ‖phase F a ξ z‖ = 1 := Poisson.norm_e _
  have hw := SquareStability.perturb_eps (t := t) (u := height F (projected F a))
    (b := lifted B (shift F B a)) ha (relative hf a t) hu hm.1 hm.2
  change ‖lattice B _ _ - lattice F _ _‖ ≤ _
  rw [← SquareSeries.term_sum (mulVec_injective_of_det_ne_zero hd), ← SquareSeries.term_sum hf]
  have hsq : (∑' z, term B (shift F B a) (frequency F B ξ) z) =
      ∑' z, kernel (lifted B (shift F B a)) (phase F a ξ) z :=
    tsum_congr (term_eq hd F a ξ)
  rw [hsq]
  exact hw

/-- One call in dimension `n`, independent of the number of rows. -/
def evaluate (O : BallTheta.Oracle) (F : Matrix ι (Fin n) ℚ) (a ξ : ι → ℚ) (t : ℕ) :
    ℚ × ℚ :=
  let B := basis F a t
  let c := shift F B a
  let p := t + height B c + 4
  Exponentials.mul (gain (delta F a) (turn F a ξ) p)
    (O n B c (frequency F B ξ) p)

theorem evaluate_error {O : BallTheta.Oracle} (ho : BallTheta.Correct O)
    (hf : Function.Injective F.mulVec) (a ξ : ι → ℚ) (t : ℕ) :
    ‖value (evaluate O F a ξ t) - lattice F a ξ‖ ≤ eps t := by
  let B := basis F a t
  let c := shift F B a
  let v := frequency F B ξ
  let p := t + height B c + 4
  let r := scalar (delta F a) (turn F a ξ)
  have hd : B.det ≠ 0 := det_ne_zero hf a t
  have hi := mulVec_injective_of_det_ne_zero hd
  have hr : ‖r‖ ≤ 1 := SquareSeries.norm_scalar (SquareShift.delta_nonneg F a) _
  have ho' : ‖value (O n B c v p) - lattice B c v‖ ≤ eps p := ho n B hd c v p
  have he := PairNode.product_error (T := t) (v := 0) (u := height B c)
    (show t + height B c + 0 + 4 ≤ p by simp [p]) (pow_zero (2 : ℝ) ▸ hr)
    (SquareSeries.norm_lattice hi c v) (SquareSeries.gain_error (SquareShift.delta_nonneg F a) _ p) ho'
  have hw : ‖r * lattice B c v - r * lattice F (projected F a) ξ‖ ≤ eps (t+1) := by
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (change_error hf a ξ t)
  rw [split_lattice hf, evaluate, Exponentials.value_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (r * lattice B c v) _).trans
    ((add_le_add he hw).trans_eq ?_)
  rw [← two_mul]
  simpa only [pow_one] using (Precision.scale_eps (i := 1) (j := t+1) (k := t) (by omega))

/-- Place the sum-indexed column blocks in a single finite order. -/
def lift (O : BallTheta.Oracle) : PairOracle.Oracle := fun _ _ _ F a ξ t =>
  evaluate O (F.submatrix id finSumFinEquiv.symm) a ξ t

theorem correct {O : BallTheta.Oracle} (ho : BallTheta.Correct O) :
    PairOracle.Correct (lift O) := by
  intro k d m F hf a ξ t
  rw [← PairReference.reorder_lattice F finSumFinEquiv.symm]
  exact evaluate_error ho (PairReference.reorder_injective hf finSumFinEquiv.symm) a ξ t

end DLog.SquareTheta
