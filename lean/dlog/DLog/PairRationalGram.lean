import DLog.PairGramBounds
import DLog.PairRational
import DLog.RationalGeometry

/-!
# Exact rational data for the paired real-node Gaussian

The evaluator takes only finite indices, Booleans and rational scalars.
Its matrix inverse and determinant use the executable elimination routines.
All real quantities occur in the specification of their casts.
-/

namespace DLog.PairGram

open Finset Matrix
open DLog.AnalyticSums (Pairs)
open DLog.RationalGeometry (QMat QV castMatrix castVec)
open DLog.PairCombine (DampingIndex PhaseIndex dampingPoint phasePoint)

variable {d m L C : ℕ}

/-- All data needed after square completion, including the dual energy matrix. -/
structure Output (d : ℕ) where
  G : QMat d
  inv : QMat d
  β : QV d
  δ : ℚ
  det : ℚ

/-- Equality of the five computed objects with their real counterparts. -/
structure Output.Represents (R : Output d) (P : Pairs d m) (T e : Fin d → ℝ) (ε τ : ℝ) : Prop where
  matrix : castMatrix R.G = gram P T ε τ
  inverse : castMatrix R.inv = (gram P T ε τ)⁻¹
  center : castVec R.β = PairGram.center P T e ε τ
  offset : (R.δ : ℝ) = PairGram.offset P T e ε τ
  determinant : (R.det : ℝ) = (gram P T ε τ).det

/-- Store the coordinates once when they will be reused. -/
@[macro_inline] private def tabulateVec (x : QV d) : QV d := (Vector.ofFn x).get

private theorem tabulateVec_eq (x : QV d) : tabulateVec x = x := by
  funext j
  simp [tabulateVec]

namespace Data

variable (D : Data ℚ d m)

noncomputable def asPairs (hs : ∀ j, |D.sign j| ≤ 1) : Pairs d m where
  index := D.index
  fine := D.fine
  upper := D.upper
  node j := D.node j
  sign j := D.sign j
  sign_le j := by exact_mod_cast hs j

/-- Assemble, invert and complete in rational arithmetic. -/
def compute (T e : QV d) (ε τ : ℚ) : Output d :=
  let G := FastMatrix.tabulate (D.gram T ε τ)
  let R := RationalGeometry.inverse G
  let b := tabulateVec (D.linear T τ)
  let u := tabulateVec (R *ᵥ b)
  ⟨G, R, tabulateVec (e - u), D.constant τ - b ⬝ᵥ u, FastMatrix.det G⟩

/-- Both interpolation points are actual rational grid entries. -/
def atNode (T e : QV d) (j : DampingIndex L) (k : PhaseIndex C) : Output d :=
  D.compute T e (PairRational.nodes (8192 * L) 2 (1 / 64) j)
    (PairRational.nodes (64 * C) 0 (1 / 4) k)

variable (hs : ∀ j, |D.sign j| ≤ 1)

theorem cast_scale (T : QV d) (i : Fin d) :
    (D.scale T i : ℝ) = (parameters (D.asPairs hs)).scale (castVec T) i := by
  cases h : D.upper i <;> cases h' : D.fine i <;>
    simp [scale, parameters, asPairs, h, h', castVec]

theorem cast_shift (i : Fin d) :
    (D.shift i : ℝ) = (parameters (D.asPairs hs)).shift i := by
  cases h : D.upper i <;> cases h' : D.fine i <;>
    simp [shift, parameters, asPairs, h, h']

theorem cast_a (j : Fin m) : (D.a j : ℝ) = (parameters (D.asPairs hs)).a j := by
  simp [a, parameters, asPairs]

theorem cast_coupling (τ : ℚ) (j : Fin m) :
    (D.coupling τ j : ℝ) = (parameters (D.asPairs hs)).coupling τ j := by
  simp [coupling, a, b, parameters, asPairs]

private theorem cast_ite {p : Prop} [Decidable p] (x y : ℚ) :
    ((if p then x else y : ℚ) : ℝ) = if p then (x : ℝ) else (y : ℝ) := by
  split <;> rfl

private theorem cast_block (i j : Fin d) (a c u v : ℚ) :
    castMatrix (block i j a c u v) = block i j (a : ℝ) c u v := by
  ext l k
  simp [castMatrix, block, Matrix.single_apply, cast_ite]

private theorem cast_firstOrder (i j : Fin d) (a c u v s t : ℚ) :
    castVec (firstOrder i j a c u v s t) = firstOrder i j (a : ℝ) c u v s t := by
  funext l
  simp [castVec, firstOrder, Pi.single_apply, cast_ite]

private theorem cast_sum_matrix (F : Fin m → QMat d) :
    castMatrix (∑ j, F j) = ∑ j, castMatrix (F j) := by
  ext l k
  simp only [castMatrix, Matrix.map_apply, Matrix.sum_apply, Rat.cast_sum]

private theorem cast_sum_vec (F : Fin m → QV d) :
    castVec (∑ j, F j) = ∑ j, castVec (F j) := by
  funext i
  simp only [castVec, Finset.sum_apply, Rat.cast_sum]

theorem cast_gram (T : QV d) (ε τ : ℚ) :
    castMatrix (D.gram T ε τ) = PairGram.gram (D.asPairs hs) (castVec T) ε τ := by
  have hadd (A B : QMat d) : castMatrix (A + B) = castMatrix A + castMatrix B := by
    ext i j
    simp [castMatrix]
  rw [gram, hadd, cast_sum_matrix, PairGram.gram, gram]
  congr 1
  · ext i j
    simp [castMatrix, Matrix.diagonal_apply, castVec, cast_ite]
  · refine sum_congr rfl fun j _ => ?_
    rw [cast_block, D.cast_scale hs, D.cast_scale hs, D.cast_a hs, D.cast_coupling hs]
    rfl

theorem cast_linear (T : QV d) (τ : ℚ) :
    castVec (D.linear T τ) = PairGram.linear (D.asPairs hs) (castVec T) τ := by
  rw [linear, cast_sum_vec, PairGram.linear, linear]
  refine sum_congr rfl fun j _ => ?_
  rw [cast_firstOrder, D.cast_scale hs, D.cast_scale hs, D.cast_a hs, D.cast_coupling hs,
    D.cast_shift hs, D.cast_shift hs]
  rfl

theorem cast_constant (τ : ℚ) : (D.constant τ : ℝ) = PairGram.constant (D.asPairs hs) τ := by
  rw [constant, Rat.cast_sum, PairGram.constant, constant]
  refine sum_congr rfl fun j _ => ?_
  simp only [pair, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_ofNat,
    D.cast_shift hs, D.cast_a hs, D.cast_coupling hs]
  rfl

theorem compute_represents (T e : QV d) (ε τ : ℚ) :
    (D.compute T e ε τ).Represents (D.asPairs hs) (castVec T) (castVec e) ε τ := by
  constructor <;>
    simp only [compute, FastMatrix.tabulate_eq, tabulateVec_eq, FastMatrix.det_eq,
      RationalGeometry.cast_sub, RationalGeometry.cast_dot, RationalGeometry.cast_mulVec,
      RationalGeometry.cast_inverse, RationalGeometry.cast_det, Rat.cast_sub,
      D.cast_gram hs, D.cast_linear hs, D.cast_constant hs, PairGram.center, PairGram.offset]

theorem atNode_represents (T e : QV d) (j : DampingIndex L) (k : PhaseIndex C) :
    (D.atNode T e j k).Represents (D.asPairs hs) (castVec T) (castVec e)
      (dampingPoint j) (phasePoint k) := by
  simpa [atNode, PairRational.nodes, dampingPoint, phasePoint, AnalyticSums.realGrid] using
    D.compute_represents hs T e (PairRational.nodes (8192 * L) 2 (1 / 64) j)
      (PairRational.nodes (64 * C) 0 (1 / 4) k)

end Data

/-! ## Positive definiteness in rational arithmetic -/

theorem posDef_of_cast {A : QMat d} (ha : (castMatrix A).PosDef) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · apply Matrix.isHermitian_iff_isSymm.mpr
    have h := Matrix.isHermitian_iff_isSymm.mp ha.1
    ext i j
    apply Rat.cast_injective (α := ℝ)
    exact congrFun (congrFun h i) j
  · intro x hx
    have hx' : castVec x ≠ 0 := by
      intro h
      apply hx
      funext i
      exact Rat.cast_injective (α := ℝ) ((congrFun h i).trans Rat.cast_zero.symm)
    have h := ha.dotProduct_mulVec_pos hx'
    rw [star_trivial, ← RationalGeometry.cast_mulVec, ← RationalGeometry.cast_dot] at h
    rw [star_trivial]
    exact Rat.cast_pos.mp h

namespace Output

def energy (R : Output d) (y : QV d) : ℚ :=
  (y - R.β) ⬝ᵥ R.G *ᵥ (y - R.β) + R.δ

variable {R : Output d} {P : Pairs d m} {T e : Fin d → ℝ} {ε τ : ℝ}

namespace Represents

theorem posDef (h : R.Represents P T e ε τ)
    (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) : R.G.PosDef := by
  apply posDef_of_cast
  rw [h.matrix]
  exact PairGram.posDef P hT hε hτ

theorem inv_posDef (h : R.Represents P T e ε τ)
    (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) : R.inv.PosDef := by
  apply posDef_of_cast
  rw [h.inverse]
  exact (PairGram.posDef P hT hε hτ).inv

theorem det_pos (h : R.Represents P T e ε τ)
    (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) : 0 < R.det := by
  apply (Rat.cast_pos (K := ℝ)).mp
  rw [h.determinant]
  exact (PairGram.posDef P hT hε hτ).det_pos

theorem inv_eq (h : R.Represents P T e ε τ) : R.inv = R.G⁻¹ := by
  have he : castMatrix R.inv = castMatrix R.G⁻¹ := by
    rw [RationalGeometry.cast_inv, h.inverse, h.matrix]
  ext i j
  exact Rat.cast_injective (α := ℝ) (congrFun (congrFun he i) j)

theorem det_eq (h : R.Represents P T e ε τ) : R.det = R.G.det := by
  apply Rat.cast_injective (α := ℝ)
  rw [RationalGeometry.cast_det, h.determinant, h.matrix]

theorem energy_eq (h : R.Represents P T e ε τ)
    (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) (y : QV d) :
    (R.energy y : ℝ) = form P T ε τ (castVec y - e) := by
  rw [energy, Rat.cast_add, RationalGeometry.cast_dot, RationalGeometry.cast_mulVec,
    RationalGeometry.cast_sub, h.center, h.matrix, h.offset, completed_real P e hT hε hτ]

theorem lattice_eq (h : R.Represents P T e ε τ)
    (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) (y : AnalyticSums.Lattice d) :
    P.diagonal T e ε y - τ * P.cross T e y = (R.energy (fun i => y i) : ℝ) := by
  rw [h.energy_eq hT hε hτ, RationalGeometry.cast_int]
  rfl

theorem offset_lower (h : R.Represents P T e ε τ)
    (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) : -3 * (d : ℚ) ≤ R.δ := by
  have hh := PairGram.offset_lower P e hT hε hτ
  rw [← h.offset] at hh
  exact_mod_cast hh

end Represents
end Output
end DLog.PairGram
