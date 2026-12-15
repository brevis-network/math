import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
Addition tree transitions, the homogeneous finite-field test and the
interval rank obstruction.  The geometric formulas supplying the
separated kernel are proved in addition-moments.md.
-/
namespace ECIdentity.AdditionMoment

open Finset

variable {R A B I J : Type*}

theorem join [CommSemiring R] (a : Finset A) (b : Finset B)
    (s : Finset I) (t : Finset J)
    (w : A → R) (v : B → R)
    (f : A → I → R) (g : B → J → R) (C : I → J → R) :
    (∑ x ∈ a, ∑ y ∈ b,
      (w x * v y) * ∑ i ∈ s, ∑ j ∈ t, C i j * f x i * g y j) =
      ∑ i ∈ s, ∑ j ∈ t,
        C i j * (∑ x ∈ a, w x * f x i) * (∑ y ∈ b, v y * g y j) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm (s := a)]
  -- Put the axes in the same order on both sides.
  conv_lhs =>
    arg 2
    ext y
    rw [sum_comm (s := a)]
  rw [sum_comm (s := b)]
  apply sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2
    ext y
    rw [sum_comm (s := a)]
  rw [sum_comm (s := b)]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

def paramDegree : ℕ → ℕ
  | 0 => 0
  | j+1 => 4 * paramDegree j + 2

theorem degree_exact (j : ℕ) : 3 * paramDegree j + 2 = 2 * 4^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [paramDegree, pow_succ, ← mul_assoc, ← ih]
    omega

variable {k K : Type*} [Field k] [Fintype k] [Field K]

def read (k : Type*) [Fintype k] (y z : K) : K :=
  y ^ Fintype.card k - y * z ^ (Fintype.card k - 1)

theorem affine (φ : k →+* K) (r : k) (z : K) :
    read k (φ r * z) z = 0 := by
  have hcard : 1 ≤ Fintype.card k := Fintype.card_pos
  have hz : z ^ Fintype.card k = z * z ^ (Fintype.card k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hcard]
  rw [read, mul_pow, ← map_pow, FiniteField.pow_card, hz, ← mul_assoc, sub_self]

theorem origin (k : Type*) [Field k] [Fintype k] (y : K) :
    read k y 0 = y ^ Fintype.card k := by
  have hh : 1 < Fintype.card k := Fintype.one_lt_card
  rw [read, zero_pow (by omega : Fintype.card k - 1 ≠ 0), mul_zero, sub_zero]

theorem origin_ne (k : Type*) [Field k] [Fintype k] (y : K) (hy : y ≠ 0) :
    read k y 0 ≠ 0 := by
  rw [origin k]
  exact pow_ne_zero _ hy

/-- The two arguments can be arbitrary shifts. A nonzero scaling of the
    entry as a function of the pair of arguments is allowed. -/
def separated (K : Type*) [Field K] (D : ℕ) (hit : ℤ → Prop) : Prop :=
  ∃ l r : ℤ → Fin D → K, ∀ i j : ℤ,
    (∑ u : Fin D, l i u * r j u) ≠ 0 ↔ hit (i-j)

theorem triangular {L D : ℕ} (U : Matrix (Fin L) (Fin D) K)
    (V : Matrix (Fin D) (Fin L) K)
    (hd : ∀ i, (U * V) i i ≠ 0)
    (ht : (∀ i j, j < i → (U * V) i j = 0) ∨ (∀ i j, i < j → (U * V) i j = 0)) :
    L ≤ D := by
  have eq : (U * V).det = ∏ i, (U * V) i i := by
    rcases ht with h | h
    · exact Matrix.det_of_upperTriangular (fun {_ _} e => h _ _ e)
    · exact Matrix.det_of_lowerTriangular _ (fun {_ _} e => h _ _ e)
  have hdet : (U * V).det ≠ 0 := by
    rw [eq]
    exact prod_ne_zero_iff.mpr fun i _ => hd i
  have hu := (U * V).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  have hr := (Matrix.rank_mul_le_left U V).trans U.rank_le_width
  rwa [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at hr

theorem run_bound {D L : ℕ} {hit : ℤ → Prop} (h : separated K D hit)
    (b : ℤ) (hb : hit b)
    (empty : (∀ a : ℤ, b < a → a < b + L → ¬ hit a) ∨
             (∀ a : ℤ, b - L < a → a < b → ¬ hit a)) :
    L ≤ D := by
  obtain ⟨l,r,hr⟩ := h
  let U : Matrix (Fin L) (Fin D) K := Matrix.of fun i u => l (b + i.val) u
  let V : Matrix (Fin D) (Fin L) K := Matrix.of fun u j => r j.val u
  have hz (i j : Fin L) : (U * V) i j ≠ 0 ↔ hit (b + i.val - j.val) := by
    rw [Matrix.mul_apply]
    exact hr _ _
  apply triangular U V
  · intro i
    exact (hz i i).mpr (by simpa)
  rcases empty with hf | hb'
  · left
    intro i j hj
    exact not_ne_iff.mp (mt (hz i j).mp (hf _ (by omega) (by omega)))
  · right
    intro i j hj
    exact not_ne_iff.mp (mt (hz i j).mp (hb' _ (by omega) (by omega)))

theorem interval {D W b : ℕ} {hit : ℤ → Prop} (h : separated K D hit)
    (hw : b < W) (hb : hit b)
    (only : ∀ a : ℤ, 0 ≤ a → a < W → hit a → a = b) :
    max (b + 1) (W - b) ≤ D := by
  apply max_le
  · apply run_bound h b hb
    right
    intro a ha hf hhit
    have := only a (by omega) (by omega) hhit
    omega
  · apply run_bound h b hb
    left
    intro a ha hf hhit
    have := only a (by omega) (by omega) hhit
    omega

theorem half {D W b : ℕ} (ineq : max (b + 1) (W - b) ≤ D) :
    W + 1 ≤ 2 * D := by omega

#print axioms join
#print axioms degree_exact
#print axioms affine
#print axioms origin
#print axioms origin_ne
#print axioms triangular
#print axioms run_bound
#print axioms interval
#print axioms half

end ECIdentity.AdditionMoment
