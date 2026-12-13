import DLog.Polyspace.AllFields
import DLog.Polyspace.LeafCount
import DLog.Polyspace.RationalQuadratic

/-!
# From a finite modular evaluation to the field answer

A request determines the finite index of scale choices, reference lattice
points and cells. Each point defines a quadratic over the Gaussian rationals.
The estimator below computes its Taylor moments by modular path summation.
Only the proof of accuracy uses exact real integration.

This file identifies the finite mathematical sum. Its type of indices
uses the analytic frame. The streamed realization will instead use the
rational basis change and integer coefficients.
-/

namespace DLog.FiniteTransform

open Finset DLog.DigitPhase DLog.MovingPoisson
open DLog.RationalGeometry (castVec castMatrix)
open DLog.Precision (bits eps)
open PrefixBlocks (Task FieldInput)
open IntegralError (Leaf)
open scoped Classical

noncomputable section

variable {d p m : ℕ}

def sideLengths (T : Task d) := lengths T.B T.u T.v T.k
def startAt (T : Task d) := corner T.B T.u T.v T.k
def prec (T : Task d) := bits T.b (d+d)

theorem lengths_pos {T : Task d} (hT : T.Valid) : ∀ i, 0 < sideLengths T i :=
  fun i => (UniformTail.task_lengths hT i).1

theorem volume_le {T : Task d} (hT : T.Valid) :
    ∏ i, sideLengths T i ≤ 2^(2*T.b) :=
  (DigitPhase.volume _ _ _ _).le.trans hT.volume

abbrev Points (T : Task d) (hl : ∀ i, 0 < sideLengths T i) :=
  LeafCount.Index (directFrame T.A hl (b := T.b)) (castVec T.c) (startAt T)

/-- An actual rational quadratic and coefficient for each retained triple. -/
def leaf (T : Task d) (hl : ∀ i, 0 < sideLengths T i) (i : Points T hl) : Leaf :=
  RationalQuadratic.data T.A i.1 (directFrame T.A hl i.1)
    T.c (startAt T) i.2.1.val i.2.2.val

theorem all_valid {T : Task d} (hT : T.Valid) (hl : ∀ i, 0 < sideLengths T i)
    (i : Points T hl) : (leaf T hl i).Valid (prec T) := by
  have hd := hT.dimension.1
  have hb := hT.dimension.2
  have hbd : T.B ^ (d + d) ≤ 2 ^ (4 * T.b) := by
    rw [pow_add, show 4 * T.b = 2 * T.b + 2 * T.b by omega, pow_add]
    exact Nat.mul_le_mul hT.budget hT.budget
  exact RationalQuadratic.data_valid T.A i.1 (directFrame T.A hl i.1) T.c (startAt T)
    i.2.1.val i.2.2.val (by omega) hl (by omega) (volume_le hT)
    hT.radix (fun j => (UniformTail.task_lengths hT j).2) hbd
    (UniformTail.task_matrix hT) i.2.1.property i.2.2.property

theorem count_le {T : Task d} (hT : T.Valid) (hl : ∀ i, 0 < sideLengths T i) :
    (univ : Finset (Points T hl)).card ≤ 2^(8 * prec T) := by
  have hd := hT.dimension.1
  have hb := hT.dimension.2
  exact LeafCount.card_le (directFrame T.A hl (b := T.b)) (castVec T.c) (startAt T)
    hl (by omega) (by omega) (volume_le hT)

theorem sum_exact {T : Task d} (hT : T.Valid) (hl : ∀ i, 0 < sideLengths T i) :
    UniformTail.taskValue T = ∑ i : Points T hl, (leaf T hl i).exact := by
  have hd := hT.dimension.1
  unfold sideLengths at hl
  unfold UniformTail.taskValue UniformTail.gridBox
  rw [dif_pos hl, LeafCount.gridValue_eq_sum _ _ _ (by omega)]
  refine sum_congr rfl fun i _ => ?_
  exact (RationalQuadratic.data_exact T.A i.1 (directFrame T.A hl i.1)
    T.c (startAt T) i.2.1.val i.2.2.val hl).symm

/-- Finite modular integration and dyadic output for all positive requests. -/
def answer (T : Task d) : ℚ × ℚ :=
  if hl : ∀ i, 0 < sideLengths T i then
    IntegralError.response (prec T) univ (leaf T hl)
  else (0,0)

theorem refines : ContinuousSolver.Refines (answer (d := d)) := by
  intro T hT
  have hl := lengths_pos hT
  have hb := hT.dimension.1.trans hT.dimension.2
  have ht := (UniformTail.task_stages T hT).2.2
  rw [sum_exact hT hl] at ht
  rw [answer, dif_pos hl]
  exact IntegralError.response_refines hb (Precision.base_le_bits _ _) univ
    (leaf T hl) (count_le hT hl) (fun i _ => all_valid hT hl i) ht

theorem close {T : Task d} (hT : T.Valid) : T.Close (answer T) :=
  ContinuousSolver.refines_close refines T hT

theorem accumulator {T : Task d} (hT : T.Valid) (hl : ∀ i, 0 < sideLengths T i)
    (t : Finset (Points T hl)) :
    let s := IntegralError.total (prec T) t (leaf T hl)
    |s.1| ≤ (2 : ℤ)^(146*prec T+1) ∧ |s.2| ≤ (2 : ℤ)^(146*prec T+1) :=
  IntegralError.accumulator_bound ((hT.dimension.1.trans hT.dimension.2).trans
    (Precision.base_le_bits _ _)) univ (leaf T hl) (count_le hT hl)
    (fun i _ => all_valid hT hl i) (subset_univ t)

theorem field_correct [Fact p.Prime] (R : FieldInput p m) :
    R.Correct (R.input.algorithm answer) :=
  AllFields.correct R refines

theorem field_main (A a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in Filter.atTop, ∀ (p m : ℕ) [Fact p.Prime], p^m = Q →
      ∀ R : FieldInput p m,
        R.Correct (R.input.algorithm answer) ∧
          (AllFields.operations R A a answer : ℝ) ≤
            Real.exp ((2 * Real.sqrt 6 + ε) * Cost.naturalScale Q) := by
  filter_upwards [AllFields.refinement A a hε] with Q hQ
  exact fun p m _ he R => hQ p m he R answer refines

end
end DLog.FiniteTransform
