import DLog.BallCRT
import DLog.AuxStream
import DLog.DigitPhase

/-!
# The phase of an integer ball times a filter digit box

For one auxiliary field, store the discrete logarithms of the nonzero
bases. Move the offset in the first factor to the linear coefficient of the
second factor. After frequency reduction the matrix and vector have entries
in [0,1), including when a ball coordinate is negative.
-/

namespace DLog.BallPhase

open Finset Matrix
open DLog.BallCRT (Query)
open DLog.IntegerBall (ball)
open DLog.FiniteField (radix digit)
open DLog.DigitBoxes (box extend vec)
open DLog.DigitPhase (start sideLength)

variable {p r k d : ℕ}

/-! ## A single auxiliary field -/

structure Data (k d r : ℕ) where
  w : ZMod r
  coeff : Vector (Vector ℕ d) k
  linear : Vector ℕ d

/-- Search for a primitive root and for just the logarithms in this query. -/
@[noinline] def prepare (Q : Query p) (r : ℕ) : Data Q.k Q.d r :=
  let w := AuxStream.root r
  { w := w
    coeff := Vector.ofFn fun i => Vector.ofFn fun j => AuxStream.logarithm w (Q.u i j)
    linear := Vector.ofFn fun j => AuxStream.logarithm w (Q.v j) }

namespace Data

variable (D : Data k d r)

def A (i : Fin k) (j : Fin d) : ℕ := (D.coeff.get i).get j

def V (j : Fin d) : ℕ := D.linear.get j

def linearLog (W : ℕ) (j : Fin d) : ℕ :=
  D.V j + W * ∑ i, D.A i j

def matrix (t : ℕ) : Matrix (Fin k) (Fin d) ℚ :=
  Matrix.of fun i j => Auxiliary.reduced (r - 1) t (D.A i j)

def vector (W t : ℕ) : Fin d → ℚ :=
  fun j => Auxiliary.reduced (r - 1) t (D.linearLog W j)

theorem matrix_mem [Fact r.Prime] (t : ℕ) (i : Fin k) (j : Fin d) :
    D.matrix t i j ∈ Set.Ico (0 : ℚ) 1 :=
  Auxiliary.reduced_mem (Auxiliary.order_pos r) _ _

theorem vector_mem [Fact r.Prime] (W t : ℕ) (j : Fin d) :
    D.vector W t j ∈ Set.Ico (0 : ℚ) 1 :=
  Auxiliary.reduced_mem (Auxiliary.order_pos r) _ _

def exponent (W : ℕ) (x : Fin k → ℤ) (y : Fin d → ℕ) : ℕ :=
  (∑ i, ∑ j, D.A i j * (BallLift.shifted W (x i) * y j)) + ∑ j, D.V j * y j

end Data

variable (Q : Query p)

theorem w_eq (r : ℕ) : (prepare Q r).w = Auxiliary.generator r := AuxStream.root_eq _

theorem w_spec [Fact r.Prime] : IsPrimitiveRoot (prepare Q r).w (r - 1) := by
  rw [w_eq]
  exact Auxiliary.generator_spec _

theorem A_spec [Fact r.Prime] (hv : Q.Valid r) (i : Fin Q.k) (j : Fin Q.d) :
    (prepare Q r).A i j < r - 1 ∧
      (prepare Q r).w ^ (prepare Q r).A i j = (Q.u i j : ZMod r) := by
  have h := Auxiliary.tableLog_spec (w_spec Q)
    (mt (ZMod.natCast_eq_zero_iff _ _).mp (hv.1 i j))
  simpa [Data.A, prepare, AuxStream.logarithm_eq] using h

theorem V_spec [Fact r.Prime] (hv : Q.Valid r) (j : Fin Q.d) :
    (prepare Q r).V j < r - 1 ∧
      (prepare Q r).w ^ (prepare Q r).V j = (Q.v j : ZMod r) := by
  have h := Auxiliary.tableLog_spec (w_spec Q)
    (mt (ZMod.natCast_eq_zero_iff _ _).mp (hv.2 j))
  simpa [Data.V, prepare, AuxStream.logarithm_eq] using h

/-- One lifted summand with an already expanded filter digit vector. -/
def term (x : Fin Q.k → ℤ) (y : Fin Q.d → ℕ) : ℕ :=
  BallLift.liftedTerm Q.g Q.h Q.B Q.Y Q.W Q.d Q.C x (extend y)

theorem term_fin (x : Fin Q.k → ℤ) (y : Fin Q.d → ℕ) :
    term Q x y = (∏ i, ∏ j, Q.u i j ^ (BallLift.shifted Q.W (x i) * y j)) *
      ∏ j, Q.v j ^ y j := by
  simp only [term, BallLift.liftedTerm, ← Fin.prod_univ_eq_prod_range,
    DigitBoxes.extend_fin, Query.u, Query.v]

theorem term_cast [Fact r.Prime] (hv : Q.Valid r) (x : Fin Q.k → ℤ) (y : Fin Q.d → ℕ) :
    (term Q x y : ZMod r) = (prepare Q r).w ^ (prepare Q r).exponent Q.W x y := by
  simp only [term_fin, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow,
    Data.exponent, pow_add, ← prod_pow_eq_pow_sum]
  congr 1
  · refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rw [pow_mul (prepare Q r).w, (A_spec Q hv i j).2]
  · refine prod_congr rfl fun j _ => ?_
    rw [pow_mul (prepare Q r).w, (V_spec Q hv j).2]

/-! ## Split only the filter prefix into boxes -/

def active (p d : ℕ) : Finset (Fin d) :=
  univ.filter fun j => digit (radix p d) (p - 1) j.val ≠ 0

def ys (p : ℕ) {d : ℕ} (j : Fin d) : Finset (Fin d → ℕ) :=
  box (radix p d) (p - 1) j

def points (j : Fin Q.d) : Finset ((Fin Q.k → ℤ) × (Fin Q.d → ℕ)) :=
  ball Q.k Q.N ×ˢ ys p j

theorem card_active (p d : ℕ) : (active p d).card ≤ d := by
  simpa [active] using card_filter_le (univ : Finset (Fin d))
    (fun j => digit (radix p d) (p - 1) j.val ≠ 0)

theorem mem_active (p : ℕ) (j : Fin d) : j ∈ active p d ↔ (ys p j).Nonempty := by
  have hY : 0 < radix p d := by unfold radix; positivity
  simp [active, ys, nonempty_iff_ne_empty, DigitBoxes.box_empty_iff hY]

theorem covers [Fact p.Prime] (hd : 0 < d) : p - 1 < radix p d ^ d :=
  (Nat.sub_lt (Fact.out : p.Prime).pos one_pos).trans_le (FiniteField.radix_covers p hd)

theorem card_ys [Fact p.Prime] (hd : 0 < d) (j : Fin d) : (ys p j).card ≤ p - 1 := by
  have h := DigitBoxes.card_union_boxes (covers (p := p) hd)
  exact (card_le_card (subset_biUnion_of_mem (box (radix p d) (p - 1))
    (mem_univ j))).trans_eq h

theorem card_points [Fact p.Prime] [Fact r.Prime] (hf : Q.Fits) (j : Fin Q.d) :
    (points Q j).card ≤ 2 ^ (2 * Auxiliary.bits p r) := by
  rw [points, card_product, two_mul, pow_add]
  have hp := (Auxiliary.bits_bounds p r).2.1
  exact Nat.mul_le_mul (hf.card.le.trans hp)
    ((card_ys hf.digits j).trans ((Nat.sub_le p 1).trans hp))

theorem term_vec (x : Fin Q.k → ℤ) (j : ℕ) :
    term Q x (vec Q.d Q.Y j) =
      BallLift.liftedTerm Q.g Q.h Q.B Q.Y Q.W Q.d Q.C x (digit Q.Y j) := by
  unfold term BallLift.liftedTerm
  refine congrArg₂ (· * ·) (prod_congr rfl fun _ _ => prod_congr rfl fun _ hj => ?_)
    (prod_congr rfl fun _ hj => ?_) <;> rw [DigitBoxes.extend_vec (mem_range.mp hj)]

theorem lift_boxes [Fact p.Prime] (hd : 0 < Q.d) :
    Q.lift = ∑ j ∈ active p Q.d, ∑ z ∈ points Q j, term Q z.1 z.2 := by
  calc
    Q.lift = ∑ x ∈ ball Q.k Q.N, ∑ j : Fin Q.d, ∑ y ∈ ys p j, term Q x y := by
      change (∑ x ∈ ball Q.k Q.N, ∑ j ∈ range (p - 1),
        BallLift.liftedTerm Q.g Q.h Q.B Q.Y Q.W Q.d Q.C x (digit Q.Y j)) = _
      refine sum_congr rfl fun x _ => ?_
      have he := DigitBoxes.sum_prefix_boxes Q.y_pos (covers hd) (term Q x)
      simp_rw [term_vec] at he
      exact he
    _ = ∑ j : Fin Q.d, ∑ z ∈ points Q j, term Q z.1 z.2 := by
      rw [sum_comm]
      simp only [points, sum_product]
    _ = _ := by
      refine (sum_subset (subset_univ _) fun j _ hj => ?_).symm
      have he := not_nonempty_iff_eq_empty.mp (mt (mem_active p j).mpr hj)
      simp [points, he]

end DLog.BallPhase
