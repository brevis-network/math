import DLog.GramMatrix
import DLog.MatrixSearch
import DLog.RationalSegment

/-!
# A terminating rational implementation of the alternating split

A proposed local integer change is checked by its determinant and the
inequalities for every contiguous block of Gram–Schmidt lengths. Exact
HKZ passes this check. The executable fallback searches integer matrices
and is provided to make evaluation unconditional. There is no efficient
time bound for the fallback.
-/

namespace DLog.GramLoop

open Matrix DLog.Realization DLog.Triangular DLog.Segment
open DLog.RationalGeometry (QMat castMatrix)
open DLog.GramMatrix (Valid change onPrefix reverseDual)
open DLog.GramData (squares)
open DLog.SplitGeometry (dualR dualR_positive dualR_lengths)

variable {n k l : ℕ}

/-- Store a proposal as data, so reading a second entry need not rerun a
function returning a matrix. -/
abbrev Table (n : ℕ) := Vector (Vector ℤ n) n

@[noinline] def store (M : ZMat n) : Table n :=
  Vector.ofFn fun i => Vector.ofFn (M i)

def readTable (T : Table n) : ZMat n :=
  Matrix.of fun i j => (T.get i).get j

@[simp] theorem read_store (M : ZMat n) : readTable (store M) = M := by
  ext i j
  simp [readTable, store]

/-- A candidate reduction is a function of a single rational Gram matrix. -/
abbrev Proposal := ∀ n : ℕ, QMat n → Table n

/-- A finite test. Squaring the block inequalities makes them rational. -/
def accepts (G : QMat n) (M : ZMat n) : Bool :=
  decide (|FastMatrix.integerDet M| = 1) && RationalSegment.check (squares (change G M))

theorem accepts_iff {G : QMat n} {M : ZMat n} :
    accepts G M = true ↔ IsUnit M ∧ RationalSegment.check (squares (change G M)) = true := by
  simp [accepts, FastMatrix.integerDet_eq, isUnit_iff_isUnit_det, Int.isUnit_iff_abs_eq]

/-- In particular an exact local projected-shortest basis is accepted. -/
theorem accepts_reduced {F : Mat n} {G : QMat n} (hg : castMatrix G = Fᵀ * F)
    (T : Canonical.Reduced F) : accepts G T.change.M = true := by
  refine accepts_iff.mpr ⟨T.change.unit, ?_⟩
  have e := GramData.squares_eq _ T.pos (GramMatrix.gram_act hg T.change)
  exact (RationalSegment.check_iff _ (lengths_pos T.pos) e).mpr (segment_bound T.pos T.shortest)

theorem exists_accepted (G : QMat n) (hg : Valid G) : ∃ M, accepts G M = true := by
  obtain ⟨F, hf, h⟩ := hg
  obtain ⟨r⟩ := Canonical.reduced_nonempty HKZ.exists_reduction F hf
  exact ⟨_, accepts_reduced h r⟩

/-- A proposal cannot affect correctness. The exhaustive search is used
only when it fails the finite test. -/
@[macro_inline] def choose (S : Proposal) (G : QMat n) (hg : Valid G) : ZMat n :=
  let M := readTable (S n G)
  if accepts G M then M else MatrixSearch.find (accepts G) (exists_accepted G hg)

theorem choose_spec (S : Proposal) (G : QMat n) (hg : Valid G) :
    accepts G (choose S G hg) = true := by
  simp only [choose]
  split
  · assumption
  · exact MatrixSearch.find_spec _ _

theorem no_fallback {S : Proposal} {G : QMat n} (hg : Valid G) (h : accepts G (readTable (S n G)) = true) :
    choose S G hg = readTable (S n G) := by simp [choose, h]

theorem reduced_valid (S : Proposal) (G : QMat n) (hg : Valid G) :
    Valid (change G (choose S G hg)) :=
  hg.change (accepts_iff.mp (choose_spec S G hg)).1

/-- Only integer data return from a recursive call. -/
structure Output (n : ℕ) where
  k : ℕ
  M : ZMat n

def identity (n : ℕ) : Output n := ⟨0, 1⟩

def combine (M : ZMat n) (x : Output k) : Output n :=
  ⟨k - x.k, FastMatrix.tabulate (M * onPrefix n (reverseDual x.M))⟩

/-- One call per active positive rank. A fuel of n+1 suffices. The last
branch is unreachable, since the cut is the length of a prefix. -/
def split (S : Proposal) : ℕ → {n : ℕ} → (G : QMat n) → Valid G → Output n
  | 0, n, _, _ => identity n
  | fuel+1, n, G, h =>
      if n = 0 then identity n else
        let M := choose S G h
        let E := change G M
        let k := RationalSegment.cut (squares E)
        if hk : k ≤ n then
          combine M (split S fuel (GramData.dualPrefix E k) ((reduced_valid S G h).child hk))
        else identity n

/-- Default proposal for evaluating examples with no external reduction code. -/
def trivial : Proposal := fun _ _ => store 1

end DLog.GramLoop
