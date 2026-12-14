import BinaryPT.EntryLists
import BinaryPT.EntryQuery
import BinaryPT.Matrix

/-!
# Polynomial-time evaluation of the projected solution

The ordered labels and the coefficient query suffice for the cached
elimination. The result can be queried at any active scalar label.
-/

namespace BinaryPT.PPlan

open BinaryCircle BinaryHecke BinarySecant
open BinaryHermite.Square (remaining)

variable {I : Type} {X : I → Tree} {K E T Γ U F : I → Type} {n q d : I → ℕ}
  [∀ i, Field (K i)] [∀ i, AddCommGroup (E i)]
  [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (Γ i)]
  [∀ i, Pack (E i)] [∀ i, Pack (T i)] [∀ i, Pack (Γ i)]
  [∀ i, Pack (U i)] [∀ i, Pack (F i)]
  [∀ i, FaithfulPack (T i)] [∀ i, FaithfulPack (U i)]
  [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (U i)]
  {D : ∀ i, Elliptic.Data (q i) (d i) (E i) (K i)}
  {B : ∀ i, Plan (n i) (D i) (T i) (Γ i) (U i) (F i)}

/-- Full column order after removing duplicates in the auxiliary block. -/
theorem columns (h : PPlan X B) :
    P X (fun i => Stream.keys (Projected.auxiliary (B i).scalar (B i).projective)
      (BinarySecant.activeList (B i).scalar)) :=
  CachedMatrix.keysP h.auxiliary h.activeList

/-- A numerical bound for all coefficient requests, counting repeated rows. -/
theorem entryCount (h : PPlan X B) :
    Small X (fun i =>
      let js := BinarySecant.activeList (B i).scalar
      let rs := Projected.rows (B i).scalar (B i).quadratic (B i).pair js
      let cs := Stream.keys (Projected.auxiliary (B i).scalar (B i).projective) js
      (rs.map fun r => (BinaryLog.Linear.save cs
        (Projected.matrix (B i).data BinarySecant.index r)).entries.length).sum) := by
  apply (h.rows.length_small.mul h.columns.length_small).mono
  intro i
  exact (Stream.Cached.entries _ _ _).le

variable [∀ i, NeZero (remaining (n i) (q i))]

/-- The precise projection used in the biased sample table. -/
theorem projectedSolve (h : PPlan X B) (hm : P X (fun i => remaining (n i) (q i))) :
    PF X (fun i => Projected.solve (B i).data BinarySecant.index
      (B i).scalar (B i).quadratic (B i).projective (B i).pair
      (BinarySecant.activeList (B i).scalar)) :=
  cachedSolve (R := fun i r c => Projected.matrix (B i).data BinarySecant.index r c)
    hm (h.matrix hm) h.rows h.auxiliary h.activeList

end BinaryPT.PPlan
