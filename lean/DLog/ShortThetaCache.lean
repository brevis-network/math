import DLog.ShortThetaData

/-!
# Reusing one-dimensional theta responses

For each auxiliary prime the finite set of slopes is obtained from the
active boxes and frequency indices. The precomputed normalized responses
depend only on the bit parameter and the slope. The transform receives
only the table, and every lookup in the actual calculation is a hit.
-/

namespace DLog.ShortTheta

open Finset
open DLog.BallPhase (active)
open DLog.BallTheta (Oracle)
open DLog.DuplicationTable (Pair unit)

variable {p : ℕ}

/-- Number of point visits before repeated slopes are combined. -/
def visits (Q : BallCRT.Query p) (r : ℕ) : ℕ :=
  ∑ j ∈ active p Q.d, ∑ t ∈ range (r - 1), (BallFourier.input Q r j t).filterBox.card

def keys (Q : BallCRT.Query p) (r : ℕ) : Finset ℚ :=
  (active p Q.d).biUnion fun j =>
    (range (r - 1)).biUnion fun t =>
      let T := BallFourier.input Q r j t
      T.filterBox.image (slope T)

theorem mem_keys (Q : BallCRT.Query p) {r t : ℕ} {j : Fin Q.d}
    (hj : j ∈ active p Q.d) (ht : t ∈ range (r - 1))
    {y : Fin Q.d → ℤ} (hy : y ∈ (BallFourier.input Q r j t).filterBox) :
    slope (BallFourier.input Q r j t) y ∈ keys Q r :=
  mem_biUnion.mpr ⟨j, hj, mem_biUnion.mpr ⟨t, ht, mem_image_of_mem _ hy⟩⟩

def atSlope (O : Oracle) (b : ℕ) (z u : ℚ) : Pair := extract z (response O b u)

@[noinline] def table (O : Oracle) (b : ℕ) (z : ℚ) (xs : List ℚ) : List (ℚ × Pair) :=
  xs.map fun u => (u, atSlope O b z u)

def lookup (u : ℚ) : List (ℚ × Pair) → Pair
  | [] => 0
  | (v, w) :: rest => if u = v then w else lookup u rest

theorem lookup_table (O : Oracle) (b : ℕ) (z u : ℚ) (xs : List ℚ) (h : u ∈ xs) :
    lookup u (table O b z xs) = atSlope O b z u := by
  induction xs with
  | nil => simp at h
  | cons v rest ih =>
    simp only [table, List.map_cons, lookup]
    split
    · next he => rw [he]
    · next he => exact ih ((List.mem_cons.mp h).resolve_left he)

/-- Demand-driven table, with one retained value per distinct slope. -/
def cache (O : Oracle) (Q : BallCRT.Query p) (r : ℕ) : List (ℚ × Pair) :=
  let b := Auxiliary.bits p r
  table O b (node b) ((keys Q r).sort (· ≤ ·))

theorem cache_length (O : Oracle) (Q : BallCRT.Query p) (r : ℕ) :
    (cache O Q r).length = (keys Q r).card := by
  simp [cache, table]

def fromTable (M : List (ℚ × Pair)) : BallFourier.Evaluator := fun T =>
  ∑ y ∈ T.filterBox, Exponentials.mul (unit (22 * T.b + 2) (linear T y))
    (lookup (slope T y) M)

theorem fromTable_eq (O : Oracle) (Q : BallCRT.Query p) {r t : ℕ} {j : Fin Q.d}
    (hj : j ∈ active p Q.d) (ht : t ∈ range (r - 1)) :
    fromTable (cache O Q r) (BallFourier.input Q r j t) =
      evaluate O (BallFourier.input Q r j t) := by
  rw [fromTable, evaluate]
  refine sum_congr rfl fun y hy => ?_
  have hu := mem_keys Q hj ht hy
  have hx := (Finset.mem_sort (· ≤ ·)).mpr hu
  simp only [cache, lookup_table _ _ _ _ _ hx]
  rfl

/-- The transform sees the stored values only. -/
@[noinline] def usingTable (Q : BallCRT.Query p) (r : ℕ) (M : List (ℚ × Pair)) : ℕ :=
  BallShared.residue (fromTable M) Q r

def cachedResidue (O : Oracle) (Q : BallCRT.Query p) (r : ℕ) : ℕ :=
  usingTable Q r (cache O Q r)

theorem cachedResidue_eq (O : Oracle) (Q : BallCRT.Query p) : cachedResidue O Q = residue O Q := by
  funext r
  rw [cachedResidue, usingTable, residue, BallShared.residue_eq, BallShared.residue_eq]
  simp only [BallFourier.residue]
  apply congrArg ZMod.val
  refine sum_congr rfl fun j hj => ?_
  simp only [BallFourier.rounded, AuxStream.sum_eq]
  congr 3
  refine sum_congr rfl fun t ht => ?_
  exact congrArg _ (fromTable_eq O Q hj ht)

def cachedCount (O : Oracle) (Q : BallCRT.Query p) (rs : List ℕ) : ZMod p :=
  ((p - 1 : ℕ) : ZMod p)⁻¹ *
    (CRT.stream rs id (cachedResidue O Q) (Recover.scale rs.length) p : ZMod p)

theorem cachedCount_eq (O : Oracle) (Q : BallCRT.Query p) (rs : List ℕ) :
    cachedCount O Q rs = count O Q rs := by
  rw [cachedCount, cachedResidue_eq, count]

end DLog.ShortTheta
