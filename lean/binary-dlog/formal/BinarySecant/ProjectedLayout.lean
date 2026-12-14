import BinarySecant.ProjectedCost
import BinarySecant.Active
import BinaryCircle.LayoutBudget
import BinaryCircle.IntegerWidth

/-!
# Active-coordinate costs for the finite secant layout

Use the same scalar, quadratic, projective and divisor lists as in the
computed layout, with the active list obtained by doubling the scalar
labels. The cost covers a complete elimination even if a caller skips
the trivial modulus. No assumption on solution rank or nonfailure
enters these estimates.
-/

namespace BinarySecant.Projected

open BinaryHecke BinaryHecke.Model BinaryHermite BinaryHermite.Square
open BinaryLog.Linear.Cost

/-- A gcd or Bézout call on arguments bounded by the retained
modulus uses at most 2n divisions. Signed intermediates have
absolute value strictly below 2^n. -/
theorem euclid_bits {n a q d x y : ℕ} (P : Square n a q d)
    (hx : x ≤ remaining n q) (hy : y ≤ remaining n q) :
    steps x y ≤ 2*n ∧ peak x y 1 0 < 2^n ∧ peak x y 0 1 < 2^n := by
  let _ : NeZero (remaining n q) := ⟨P.remaining_pos.ne'⟩
  have hL : remaining n q < 2^n := by
    have h := Nat.le_of_dvd P.M_pos (remaining_dvd n q)
    have hp : 0 < 2^n := by positivity
    omega
  exact (BinaryCircle.Stream.euclid_bound hx hy).bits hL

section Layout

variable {q d n a : ℕ} {K E J : Type*} [Field K] [AddCommGroup E]
  {D : Elliptic.Data q d E K} [Fintype J] [DecidableEq J] (L : BinaryCircle.Layout n D J)

/-- The cost of the projected solver with the enumerated active labels. -/
def layoutWork : BinaryCircle.Stream.Work :=
  work L.plan.data index L.plan.scalar L.plan.quadratic L.plan.projective L.plan.pair
    (activeList L.plan.scalar)

/-- The matrix payload at an arbitrary row prefix. -/
def layoutBits (rs : List (Rows L.T L.Γ (Fin (q+1)) (Active L.T))) : ℕ :=
  storedBits L.plan.data index L.plan.scalar L.plan.projective (activeList L.plan.scalar) n rs

/-- Each row is materialized once, including columns whose coefficients
evaluate to zero. This counts requests, independently of their cost. -/
def layoutEntries : ℕ :=
  let js := activeList L.plan.scalar
  let cs := BinaryCircle.Stream.keys (auxiliary L.plan.scalar L.plan.projective) js
  let rs := rows L.plan.scalar L.plan.quadratic L.plan.pair js
  (rs.map fun r => (BinaryLog.Linear.save cs (matrix L.plan.data index r)).entries.length).sum

theorem layout_entries_bound (P : Square n a q d) (hn : 4 ≤ n)
    (cover : L.plan.Covers) (size : L.SizeBound) (hJ : Fintype.card J = q^2)
    {M : ℕ} (hq : q ≤ M*n^2) : layoutEntries L ≤ 6*M^5*n^10 := by
  have hlarge : 8 ≤ q := by have := P.d_le; have := P.N_eq; omega
  have hX : Fintype.card (Option J) ≤ q^2+1 := by rw [Fintype.card_option,hJ]
  have hj := activeList_covers cover.scalar
  have hjs := (activeList_length _).trans size.scalar
  have ha := rows_bound _ _ _ _ hlarge size.scalar size.quadratic size.pair.le hjs
  have hc := cols_bound _ _ cover.scalar hj hlarge size.scalar hjs hX
  rw [rows_length] at ha
  unfold layoutEntries
  rw [incoming_entries L.plan.data index _ _ _ _ _ cover.scalar cover.projective hj]
  calc
    _ ≤ 3*q^3 * (2*q^2) := Nat.mul_le_mul ha hc
    _ ≤ 3*(M*n^2)^3 * (2*(M*n^2)^2) := by gcongr
    _ = _ := by ring

theorem layout_bound (P : Square n a q d) (hn : 4 ≤ n)
    (cover : L.plan.Covers) (size : L.SizeBound) (hJ : Fintype.card J = q^2)
    {M : ℕ} (hq : q ≤ M*n^2) :
    (layoutWork L).weight n ≤
      BinaryCircle.Stream.costConstant (3*M^3) (2*M^2) (4*M^3) (2*M) * n^15 ∧
    ∀ rs, layoutBits L rs ≤ 4*M^4*n^9 := by
  let _ : NeZero (remaining n q) := ⟨P.remaining_pos.ne'⟩
  have hL : remaining n q ≤ 2^n :=
    (Nat.le_of_dvd P.M_pos (remaining_dvd _ _)).trans (Nat.sub_le _ _)
  have hlarge : 8 ≤ q := by have := P.d_le; have := P.N_eq; omega
  have hX : Fintype.card (Option J) ≤ q^2+1 := by rw [Fintype.card_option,hJ]
  have hj := activeList_covers cover.scalar
  have hjs := (activeList_length _).trans size.scalar
  exact ⟨weighted_bound L.plan.data index _ _ _ _ _ cover.scalar cover.projective hj
      hlarge hq size.scalar hjs hX (by omega) hL
      (sparse_of_matrix _ _ q size.sparse) size.quadratic size.pair.le,
    storage_bound L.plan.data index _ _ _ cover.scalar cover.projective hj
      hlarge hq size.scalar hjs hX⟩

end Layout

open BinaryCircle.FinitePlan
open BinaryTwo.Parameters (q square q_bound_input)

/-- A separate polynomial count for incoming coefficients, without
assuming a unit cost for geometry. -/
theorem standard_entries {k K J : Type} [Field k] [Field K] [Field J]
    [Algebra k K] [Algebra k J] [DecidableEq k] [DecidableEq K] [DecidableEq J]
    [CharP k 2] [CharP J 2] [Fintype k] [Fintype J] {n : ℕ} {A C : k}
    (hn : 4 ≤ n) (base : k ≃ Fin (q (2*n))) (enc : J ≃ Fin ((q (2*n))^2))
    (ι : J →+* K) (D : Elliptic.Data (q (2*n)) (2*n) (Point K A C) K) (hc : C ≠ 0) :
    let L := layout base enc ι D hc (square (by omega : 2 ≤ n))
    layoutEntries L ≤ 2^73*n^10 := by
  let P := square (by omega : 2 ≤ n)
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  have h := layout_entries_bound (layout base enc ι D hc P) P hn
    (covers base enc ι D hc P) (layout_size base enc ι D hc P) hJ (q_bound_input hn)
  exact h.trans (Nat.mul_le_mul_right _ (by decide))

/-- Applying the chosen square-field parameters gives uniform constants.
These weights cover inspected entries, modular products and gcd calls. -/
theorem standard_budget {k K J : Type} [Field k] [Field K] [Field J]
    [Algebra k K] [Algebra k J] [DecidableEq k] [DecidableEq K] [DecidableEq J]
    [CharP k 2] [CharP J 2] [Fintype k] [Fintype J] {n : ℕ} {A C : k}
    (hn : 4 ≤ n) (base : k ≃ Fin (q (2*n))) (enc : J ≃ Fin ((q (2*n))^2))
    (ι : J →+* K) (D : Elliptic.Data (q (2*n)) (2*n) (Point K A C) K) (hc : C ≠ 0) :
    let L := layout base enc ι D hc (square (by omega : 2 ≤ n))
    (layoutWork L).weight n ≤ 2^105*n^15 ∧
      ∀ rs, layoutBits L rs ≤ 2^58*n^9 := by
  let P := square (by omega : 2 ≤ n)
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  obtain ⟨ht, hs⟩ := layout_bound (layout base enc ι D hc P) P hn
    (covers base enc ι D hc P) (layout_size base enc ι D hc P) hJ (q_bound_input hn)
  exact ⟨ht.trans (Nat.mul_le_mul_right _ (by decide)),
    fun rs => (hs rs).trans (Nat.mul_le_mul_right _ (by decide))⟩

end BinarySecant.Projected
