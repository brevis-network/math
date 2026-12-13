import DLog.ParityBound
import DLog.ParityBuild
import DLog.ParityProjection
import DLog.DuplicationResult
import DLog.BallWindowWork

/-!
# From a basis to a complete theta evaluator

Rebuild an integral parity table on the LLL basis, transfer the coefficients
back, and retain all global ties in the half-shift classes. The resulting
rational oracle has no numerical or lattice preprocessing assumptions.
-/

namespace DLog.ParityTable

open Matrix
open VoronoiDescent (Basis Coeff Covers)
open ParityTransfer (reduce transfer)
open ParityBasis (stage)
open RationalGeometry (QMat QV)

variable {n : ℕ} {B : Basis n}

def family (B : Basis n) := stage (B * reduce B)

theorem valid (hb : B.det ≠ 0) : ParityBuild.Valid (family B) := by
  have hd := ParityTransfer.reduce_det_ne_zero hb
  have ho (s : ℕ) : ParityBuild.OrthogonalTail (family B s) s :=
    fun _ _ hj hne => ParityBasis.orthogonal hd hj hne
  exact ⟨fun i _ => ParityBasis.det_ne_zero hd i, ParityBuild.zero_of_orthogonal (ho 0),
    ParityBuild.step_of_orthogonal ho (fun _ _ hj => ParityBasis.agree _ (ne_of_lt hj)),
    ParityBound.bound _ hb⟩

/-- Materialize all coefficient vectors before the repeated nearest-point scans.
This separates evaluating the basis change from coordinate lookup. -/
@[noinline] private def cacheRows (L : List (Coeff n)) : List (Vector ℤ n) :=
  L.map Vector.ofFn

private theorem cache_eq (L : List (Coeff n)) : (cacheRows L).map Vector.get = L := by
  rw [cacheRows, List.map_map]
  have he : (Vector.get ∘ Vector.ofFn : Coeff n → Coeff n) = id :=
    funext fun z => funext (Vector.get_ofFn z)
  rw [he, List.map_id]

/-- A table in the coefficient frame of the original input. -/
def table (B : Basis n) : List (Coeff n) :=
  let C := RationalLLL.readTable (RationalLLL.store B)
  let U := RationalLLL.readTable (RationalLLL.store (reduce C))
  let A := stage (FastMatrix.tabulate (C * U))
  (cacheRows (transfer U (ParityBuild.build A))).map Vector.get

theorem table_eq (B : Basis n) :
    table B = transfer (reduce B) (ParityBuild.build (family B)) := by
  simp only [table, RationalLLL.read_store, FastMatrix.tabulate_eq, cache_eq, family]

theorem table_length (B : Basis n) : (table B).length = 2 * 2 ^ n := by
  rw [table_eq, ParityTransfer.transfer_length, ParityBuild.build_length]

theorem covers (hb : B.det ≠ 0) : Covers B (table B) := by
  rw [table_eq]
  have h := ParityBuild.build_covers (valid hb)
  have he : family B n = ParityBasis.den (B * reduce B) • (B * reduce B) := by
    rw [family, ParityBasis.stage_end, natCast_zsmul]
  rw [he] at h
  exact ParityTransfer.covers_reduce (ParityBasis.den_pos _) h

/-- Exactly one parity list is needed even for arbitrary future shifts. -/
def prepare (F : QMat n) := table (ClosestShell.basis F 0)

theorem prepare_correct {F : QMat n} (hf : F.det ≠ 0) (a : QV n) :
    Covers (ClosestShell.basis F a) (prepare F) := by
  have hr : (RationalGeometry.castMatrix F).det ≠ 0 := by
    rw [← RationalGeometry.cast_det]
    exact Rat.cast_ne_zero.mpr hf
  exact DuplicationTable.cover_shift (covers (ClosestShell.basis_nonsingular 0 hr)) a

def theta : BallTheta.Oracle := fun _ F c ξ t =>
  DuplicationTable.theta F c ξ (prepare F) t

theorem theta_correct : BallTheta.Correct theta := by
  intro d F hf c ξ t
  rw [norm_sub_rev]
  exact (DuplicationTable.theta_error hf (prepare_correct hf c) ξ t).le

end DLog.ParityTable
