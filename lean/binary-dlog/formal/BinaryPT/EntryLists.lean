import BinaryPT.EntryData
import BinaryPT.ListMapDedup

/-!
# Enumeration of the projected matrix

The active list keeps exactly the last occurrence of each nonzero
double. The divisor choices in a plane row are ordered, including the
diagonal, and the copies of active coordinates come last.
-/

namespace BinaryPT.PPlan

open BinaryCircle BinaryHecke BinarySecant

variable {I : Type} {X : I → Tree} {K E T Γ U F : I → Type} {n q d : I → ℕ}
  [∀ i, Field (K i)] [∀ i, AddCommGroup (E i)]
  [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (Γ i)]
  [∀ i, Pack (E i)] [∀ i, Pack (T i)] [∀ i, Pack (Γ i)]
  [∀ i, Pack (U i)] [∀ i, Pack (F i)]
  {D : ∀ i, Elliptic.Data (q i) (d i) (E i) (K i)}
  {B : ∀ i, Plan (n i) (D i) (T i) (Γ i) (U i) (F i)}

theorem auxiliary (h : PPlan X B) :
    P X (fun i => Projected.auxiliary (B i).scalar (B i).projective) := by
  unfold Projected.auxiliary
  apply P.append
  · apply h.projective.map
    intro J Y σ _ x _ hx
    exact hx.inl
  · apply h.scalar.map
    intro J Y σ _ t _ ht
    exact ht.inr

theorem baseRows (h : PPlan X B) :
    P X (fun i => Projected.baseRows (B i).scalar (B i).quadratic (B i).pair) := by
  unfold Projected.baseRows
  apply P.append
  · apply P.append
    · apply h.scalar.map
      intro J Y σ _ t _ ht
      exact ht.inl
    · apply h.quadratic.map
      intro J Y σ _ t _ ht
      exact ht.inl.inr
  · apply (h.scalar.product (h.pair.product h.pair)).map
    intro J Y σ _ r _ hr
    exact hr.inr.inr

variable [∀ i, FaithfulPack (T i)] [∀ i, DecidableEq (T i)]

theorem activeList (h : PPlan X B) :
    P X (fun i => BinarySecant.activeList (B i).scalar) := by
  unfold BinarySecant.activeList
  apply P.dedup
  apply h.scalar.filterMap
  intro J Y σ hs x _ hx
  have hd := (h.pull hs).double hx
  refine ((hd.eq (h.zero.pull hs)).ite (P.none Y (fun j => T (σ j))) hd.some).of_encode ?_
  intro j
  by_cases he : (2 : ℕ) • x j = 0 <;> simp [he]

theorem rows (h : PPlan X B) :
    P X (fun i => Projected.rows (B i).scalar (B i).quadratic (B i).pair
      (BinarySecant.activeList (B i).scalar)) := by
  unfold Projected.rows
  apply P.append
  · apply h.baseRows.map
    intro J Y σ _ r _ hr
    exact hr.inl
  · apply h.activeList.map
    intro J Y σ _ r _ hr
    exact hr.inr

end BinaryPT.PPlan
