import BinaryCircle.BitBudget
import BinaryCircle.PlaneSparsity
import BinaryCircle.FiniteRows
import BinaryTwo.Square

/-!
# Elimination budget for the computed finite layout

The concrete layout obtains its quadratic point labels by enumeration
and its planes from the three jet conditions. Its matrix has the desired
size and sparsity even before proving that the chosen coefficient gives
the correct isogeny or that the computed planes are rational. The charge
covers the solver on this matrix. It does not include finding the plane
coefficients or constructing the fields and curve.
-/

namespace BinaryCircle

open BinaryHecke BinaryHecke.Model BinaryHermite BinaryHermite.Square Finset

namespace NuLabels

variable {k J : Type*} [Field k] [Field J] [Algebra k J] [Fintype k] [Fintype J]
  [DecidableEq J] [CharP k 2] [CharP J 2] {q : ℕ} {C : k}

/-- After removal of duplicates the quadratic list has at most twice
the cardinality of the quadratic field. -/
theorem quadratic_bound (enc : J ≃ Fin (q^2)) (A : k) (hc : C ≠ 0)
    (hk : Fintype.card k = q) (hJ : Fintype.card J = q^2) :
    (quadratic enc A hc).length ≤ 2*q^2 := by
  let f : Point J A C → Nu.Gamma (π J A C) :=
    fun P => ⟨P, (Nu.mem_Gamma _ _).mpr (frob_square hk hJ P)⟩
  have hi : Function.Injective f := fun _ _ he => congrArg Subtype.val he
  let _ : Finite (Nu.Gamma (π J A C)) := Nu.finite_gamma A C
  rw [quadratic_card]
  exact (Nat.card_le_card_of_injective f hi).trans
    ((Nu.gamma_bound A C).trans_eq (by rw [hk]))

end NuLabels

namespace PointChoices

variable {T k J : Type*} [AddCommGroup T] [DecidableEq T]
  [Field k] [Field J] [Algebra k J] [Fintype k] [Fintype J]
  [DecidableEq J] [CharP J 2] {q : ℕ} {A C : k}

/-- Either the default branch has no active labels, or the computed
nonzero plane meets the Frobenius graph in at most q+1 points. -/
theorem active_labels (B : PointChoices T (Point J A C)) (hc : C ≠ 0)
    (hq : 1 < q) (j : Bool) (a : T) (i l : Fin (q+1)) :
    (univ.filter fun x => B.multiplicities hc q j a i l x ≠ 0).card ≤ q+1 := by
  by_cases h : B.marked ≠ -B.marked
  · rw [B.multiplicities_eq hc q j a i l h]
    exact Plane.Raw.support_bound _ hq (Plane.Covers.through_ne _ _ _ _)
  · simp [multiplicities, h]

end PointChoices

namespace Layout

variable {q d n a : ℕ} {K E J : Type*} [Field K] [AddCommGroup E]
  {D : Elliptic.Data q d E K} [Fintype J] [DecidableEq J] (L : Layout n D J)

/-- Bounds on actual enumerations and reduced row support. -/
structure SizeBound : Prop where
  scalar : L.plan.scalar.length ≤ 2*q
  quadratic : L.plan.quadratic.length ≤ 2*q^2
  projective : L.plan.projective.length = q^2+1
  pair : L.plan.pair.length = q+1
  sparse : ∀ j, (Matrix.locations (L.plan.data.matrix j)).card ≤ q+5

/-- The table computation skips elimination when the retained modulus
is one. Otherwise it uses the same row and projection schedule. -/
def eliminationWork : Stream.Work :=
  if remaining n q = 1 then ⟨0,0,0⟩ else
    Stream.work L.plan.data.matrix (Matrix.rows L.plan.scalar L.plan.quadratic L.plan.pair)
      (Matrix.copies L.plan.projective) L.plan.scalar

/-- The upper bound for the encoded residues in the basis matrix after
a given prefix of rows. -/
def storedBits (rows : List (Rows L.T L.Γ (Fin (q+1)))) : ℕ :=
  Stream.cells (Stream.basisColumns L.plan.data.matrix rows
    (Matrix.copies L.plan.projective) L.plan.scalar) * n

theorem elimination_bound (P : Square n a q d) (cover : L.plan.Covers) (size : L.SizeBound)
    (hJ : Fintype.card J = q^2) {M : ℕ} (hq : q ≤ M*n^2) :
    L.eliminationWork.weight n ≤
      Stream.costConstant (22*M^3) (6*M^2) (12*M^3) (6*M) * n^15 := by
  let _ : NeZero (remaining n q) := ⟨P.remaining_pos.ne'⟩
  have hL : remaining n q ≤ 2^n :=
    (Nat.le_of_dvd P.M_pos (remaining_dvd _ _)).trans (Nat.sub_le _ _)
  unfold eliminationWork
  split
  · simp [Stream.Work.weight]
  · exact L.plan.data.fast_degree_fifteen_sparse _ _ _ _ cover.scalar cover.projective
      (by have := P.hn; omega) P.q_pos hq hL size.sparse size.scalar size.quadratic size.pair.le
      (by rw [Fintype.card_option, hJ])

theorem storage_bound (P : Square n a q d) (cover : L.plan.Covers) (size : L.SizeBound)
    (hJ : Fintype.card J = q^2) {M : ℕ} (hq : q ≤ M*n^2)
    (rows : List (Rows L.T L.Γ (Fin (q+1)))) : L.storedBits rows ≤ 36*M^4*n^9 := by
  let _ : NeZero (remaining n q) := ⟨P.remaining_pos.ne'⟩
  exact L.plan.data.basis_storage _ _ cover.scalar cover.projective P.q_pos hq size.scalar
    (by rw [Fintype.card_option, hJ]) rows

end Layout

namespace FinitePlan

variable {k K J : Type} [Field k] [Field K] [Field J] [Algebra k K] [Algebra k J]
  [DecidableEq K] [DecidableEq J] [CharP k 2] [CharP J 2] [Fintype k] [Fintype J]
  {A C : k} {q d a n : ℕ}
  (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
  (D : Elliptic.Data q d (Point K A C) K) (hc : C ≠ 0)

theorem geometric_size (hk : Fintype.card k = q) (hJ : Fintype.card J = q^2)
    (P : Square n a q d) (coeff : {z : k // z ≠ 0}) :
    (geometricLayout base enc ι D hc hk hJ P coeff).SizeBound := by
  refine ⟨NuLabels.scalar_bound enc A coeff.property hk,
    NuLabels.quadratic_bound enc A coeff.property hk hJ,
    NuLabels.projective_length enc, List.length_finRange, ?_⟩
  intro r
  apply Data.sparse_of_labels
  intro j t i l
  exact (NuImages.choices base enc ι D hc coeff.property hk hJ).active_labels
    coeff.property (Fintype.one_lt_card.trans_eq hk) j t i l

variable [DecidableEq k]

theorem layout_size (P : Square n a q d) : (layout base enc ι D hc P).SizeBound := by
  rw [layout, layoutAt_eq]
  exact geometric_size base enc ι D hc _ _ P _

/-- No rank, logarithm or geometric nonfailure hypothesis is used
in the elimination bound for the executable layout. -/
theorem layout_budget (P : Square n a q d) {M : ℕ} (hq : q ≤ M*n^2) :
    let L := layout base enc ι D hc P
    L.eliminationWork.weight n ≤
      Stream.costConstant (22*M^3) (6*M^2) (12*M^3) (6*M) * n^15 ∧
    ∀ rows, L.storedBits rows ≤ 36*M^4*n^9 := by
  let L := layout base enc ι D hc P
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  have hcover := covers base enc ι D hc P
  have hsize := layout_size base enc ι D hc P
  exact ⟨L.elimination_bound P hcover hsize hJ hq,
    L.storage_bound P hcover hsize hJ hq⟩

end FinitePlan

namespace FinitePlan

open BinaryTwo.Parameters (q square q_bound_input)

/-- The actual choice of the auxiliary field has q at most 2^14 n².
This specializes the arithmetic budget and the stored residue payload
to constants depending on no layout or field parameters. -/
theorem standard_budget {k K J : Type} [Field k] [Field K] [Field J]
    [Algebra k K] [Algebra k J] [DecidableEq k] [DecidableEq K] [DecidableEq J]
    [CharP k 2] [CharP J 2] [Fintype k] [Fintype J] {n : ℕ} {A C : k}
    (hn : 4 ≤ n) (base : k ≃ Fin (q (2*n))) (enc : J ≃ Fin ((q (2*n))^2))
    (ι : J →+* K) (D : Elliptic.Data (q (2*n)) (2*n) (Point K A C) K) (hc : C ≠ 0) :
    let L := layout base enc ι D hc (square (by omega : 2 ≤ n))
    L.eliminationWork.weight n ≤ 2^111*n^15 ∧
      ∀ rows, L.storedBits rows ≤ 2^62*n^9 := by
  obtain ⟨ht, hs⟩ := layout_budget base enc ι D hc (square (by omega : 2 ≤ n)) (q_bound_input hn)
  exact ⟨ht.trans (Nat.mul_le_mul_right _ (by decide)),
    fun rows => (hs rows).trans (Nat.mul_le_mul_right _ (by decide))⟩

end FinitePlan

end BinaryCircle
