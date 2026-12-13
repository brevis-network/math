import DLog.Polyspace.LeafCount
import DLog.Polyspace.ContinuousCost

/-!
# Instrumenting the executable traversal

The first projection of each instrumented traversal agrees with the
corresponding evaluator in DLog.LeafCount. Its second projection is exactly
the weighted charge of DLog.ContinuousCost. The counters include empty
intervals and internal nodes, so a failed search for a lattice point
still has a positive cost.

Each visited lattice node is charged the full face allowance. This is a
uniform mathematical weight for a possible leaf evaluation. The result
does not assert a bound for arbitrary code supplied as a leaf callback.
-/

namespace DLog.LeafWork

open Finset
open DLog.ContinuousCost
open DLog.Triangular (Z)
open DLog.MovingPoisson (referenceInput radiusSquare)
open DLog.LeafCount (familyScan)

variable {M : Type} [AddCommMonoid M]

/-! ## Counting all internal nodes in a streamed rational ball -/

private def sweep (lo : ℤ) (step : ℤ → M → M) : ℕ → M → M
  | 0, acc => acc
  | k + 1, acc => sweep lo step k (step (lo + k) acc)

private theorem sweep_eq (lo : ℤ) (step : ℤ → M → M) (f : ℤ → M)
    (hs : ∀ i acc, step i acc = acc + f i) (count : ℕ) (acc : M) :
    sweep lo step count acc = acc + ∑ j ∈ range count, f (lo + j) := by
  induction count generalizing acc with
  | zero => simp [sweep]
  | succ k ih =>
    rw [sweep, ih, hs, sum_range_succ]
    ac_rfl

/-- The current call costs one visit whether it is a leaf, an internal
node with children or an internal node with an empty branching interval. -/
def ball (center : List ℤ → ℚ) (leaf : List ℤ → M) :
    List ℚ → ℚ → List ℤ → M × ℕ → M × ℕ
  | [], _, z, acc => acc + (leaf z.reverse, 1)
  | q :: t, E, z, acc =>
    let c := center z
    let u := BallStream.bounds c q E
    sweep u.1 (fun i => ball center leaf t (E - q * ((i : ℚ) - c)^2) (i :: z))
      u.2 (acc + (0, 1))

theorem ball_eq (center : List ℤ → ℚ) (leaf : List ℤ → M) (sq : List ℚ) (B : ℚ)
    {t : List ℚ} {E : ℚ} {z : List ℤ} (hz : ExactBall.rationalState center sq B z = (t,E))
    (acc : M × ℕ) :
    ball center leaf t E z acc =
      acc + (RationalSum.foldLeaves (ExactBall.rationalChoices center sq B) leaf t.length z,
        ExactBall.nodeCount (ExactBall.rationalChoices center sq B) t.length z) := by
  induction t generalizing z E acc with
  | nil => rfl
  | cons q t ih =>
    let branch := ExactBall.rationalChoices center sq B
    let f (i : ℤ) :=
      (RationalSum.foldLeaves branch leaf t.length (i :: z),
        ExactBall.nodeCount branch t.length (i :: z))
    let step (i : ℤ) := ball center leaf t (E - q * ((i : ℚ) - center z)^2) (i :: z)
    have hs (i : ℤ) (x : M × ℕ) : step i x = x + f i :=
      ih (by rw [ExactBall.rationalState, hz]) x
    have hc : branch z = ExactBall.rationalInterval (center z) q E := by
      unfold branch; rw [ExactBall.rationalChoices, hz]
    rw [ball, List.length_cons, RationalSum.foldLeaves, ExactBall.nodeCount,
      sweep_eq _ step f hs]
    have he :
        (∑ i ∈ branch z, f i) =
          ∑ j ∈ range (BallStream.bounds (center z) q E).2,
            f ((BallStream.bounds (center z) q E).1 + j) := by
      rw [hc, BallStream.bounds_eq, sum_map]
      rfl
    rw [← he, add_assoc]
    congr 1
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum,
      Prod.snd_sum, f, branch, zero_add]

theorem ball_root (center : List ℤ → ℚ) (leaf : List ℤ → M) (sq : List ℚ) (B : ℚ) :
    ball center leaf sq B [] 0 =
      (BallStream.fold center leaf sq B [] 0, ExactBall.rationalVisits center sq B) := by
  rw [ball_eq center leaf sq B (z := []) rfl, zero_add,
    BallStream.fold_eq center leaf sq B (z := []) rfl, zero_add]
  rfl

/-! ## Exact alignment with the cost schedule -/

variable {n r : ℕ} {L : Sides n}

abbrev Callback (n : ℕ) (M : Type) := List ℤ → CellIntegral.Index (rank n) → M

theorem cell_count (hn : 2 ≤ n) (w : Window n r L) :
    (CellIntegral.cells w).card = (slabs w).card := by
  have hb : 1 ≤ bits n r := by unfold bits; omega
  exact LeafCount.cells_card_eq w (rank_pos hn) hb

theorem centers_zero (z : Z (rank n)) (w : Window n r L) :
    MovingPoisson.centersQ z w 0 = centers z w := by
  funext i
  simp only [MovingPoisson.centersQ, Pi.zero_apply, mul_zero, add_zero, centers]

theorem traversal_eq (z : Z (rank n)) (P : Phase n) (w : Window n r L) :
    let I := referenceInput P.matrix P.linear z w
      (Direct.changes (digits n) P.matrix (widths w))
    ExactBall.rationalVisits I.center I.sq (radiusSquare (bits n r) (rank n)) =
      tree n r P.matrix P.linear (widths w) (centers z w) := by
  dsimp only [referenceInput, MovingPoisson.shiftQ, MovingPoisson.frequencyQ]
  rw [centers_zero]
  rfl

/-- Count the reduction calls and traversal visits. The face budget is
charged per visit, as in the proof, even for nodes with no leaf value. -/
def cell (z : Z (rank n)) (P : Phase n) (w : Window n r L)
    (f : List ℤ → M) : M × ℕ :=
  let X := Measured.changes (digits n) P.matrix (widths w)
  let I := referenceInput P.matrix P.linear z w X.1
  let result := ball I.center f I.sq (radiusSquare (bits n r) (rank n)) [] 0
  (result.1, 1 + X.2 + result.2 * faceUnits (2 * rank n))

theorem cell_eq (z : Z (rank n)) (P : Phase n) (w : Window n r L)
    (f : List ℤ → M) :
    cell z P w f =
      (LeafCount.ballFold P.matrix P.linear z w f, groupUnits z P w) := by
  simp only [cell, Measured.changes_eq, ball_root]
  exact Prod.ext rfl (congrArg (fun k => 1 + (Measured.changes (digits n) P.matrix
    (widths w)).2 + k * faceUnits (2 * rank n)) (traversal_eq z P w))

/-- The cell recursion itself returns its number of visits. The first
component sums pairs of values and lattice charges over the accepted cells. -/
def window (z : Z (rank n)) (P : Phase n) (w : Window n r L)
    (f : Callback n M) : M × ℕ :=
  let u := LeafCount.scan w (fun j => cell z P w (fun q => f q j))
  (u.1.1, 1 + u.2 + u.1.2)

theorem window_eq (hn : 2 ≤ n) (z : Z (rank n)) (P : Phase n) (w : Window n r L)
    (f : Callback n M) :
    window z P w f =
      ((LeafCount.directScan P.matrix P.linear z w f).1, windowUnits z P w) := by
  have hb : 1 ≤ bits n r := by unfold bits; omega
  simp only [window, LeafCount.directScan, LeafCount.scan_eq w (rank_pos hn) hb,
    Prod.fst_sum, Prod.snd_sum, cell_eq, sum_const, smul_eq_mul, cell_count hn]
  rfl

/-- Simultaneously accumulate all leaf values and the full charge used
in the asymptotic theorem. The family recursion generates one choice at
a time, with no table of families, cells or coefficient vectors. -/
def measured (A : ℕ) (z : Z (rank n)) (P : Phase n)
    (f : Window n r L → Callback n M) : M × ℕ :=
  let x := LeafCount.families (bits n r) (rank n) L (fun w => window z P w (f w))
  (x.1, 2^(A * rank n) * x.2)

/-- Exact equality of both projections for arbitrary callbacks. -/
theorem measured_eq (hn : 2 ≤ n) (A : ℕ) (z : Z (rank n)) (P : Phase n)
    (f : Window n r L → Callback n M) :
    measured A z P f =
      (familyScan P.matrix P.linear z f, positive A n r L z P) := by
  simp only [measured, familyScan, LeafCount.families_eq, Prod.fst_sum, Prod.snd_sum,
    window_eq hn, positive]

/-- The coefficient-3 bound applies to this measured traversal. -/
theorem measured_le (hn : 2 ≤ n) (hr : r ≤ limit n)
    (hl : ∀ i, 0 < L i ∧ L i ≤ radix n) (A : ℕ) (z : Z (rank n)) (P : Phase n)
    (f : Window n r L → Callback n M) :
    (measured A z P f).2 ≤ core n A := by
  rw [measured_eq hn]
  exact positive_le hn hr hl A z P


/-! ## One reduction shared by the evaluator and all leaf constructors -/

abbrev Handler (n : ℕ) (M : Type) :=
  RationalFrameSum.Change (digits n) (digits n) → Callback n M

/-- Compute the change only once. As a conservative weight, charge the
measured preparation at every retained cell. Every visited lattice node
is charged one full cube of twice the rank, including dummy coordinates. -/
def windowWith (z : Z (rank n)) (P : Phase n) (w : Window n r L)
    (f : Handler n M) : M × ℕ :=
  let X := Measured.changes (digits n) P.matrix (widths w)
  let I := referenceInput P.matrix P.linear z w X.1
  let leaf := f X.1
  let u := LeafCount.scan w fun j =>
    let y := ball I.center (fun q => leaf q j) I.sq (radiusSquare (bits n r) (rank n)) [] 0
    (y.1, 1 + X.2 + y.2 * faceUnits (2 * rank n))
  (u.1.1, 1 + u.2 + u.1.2)

theorem windowWith_eq (z : Z (rank n)) (P : Phase n) (w : Window n r L)
    (f : Handler n M) :
    windowWith z P w f = window z P w (f (Direct.changes (digits n) P.matrix (widths w))) := by
  rw [← Measured.changes_eq]
  rfl

def measuredWith (A : ℕ) (z : Z (rank n)) (P : Phase n)
    (f : Window n r L → Handler n M) : M × ℕ :=
  let x := LeafCount.families (bits n r) (rank n) L (fun w => windowWith z P w (f w))
  (x.1, 2^(A * rank n) * x.2)

theorem measuredWith_eq (hn : 2 ≤ n) (A : ℕ) (z : Z (rank n)) (P : Phase n)
    (f : Window n r L → Handler n M) :
    measuredWith A z P f =
      (LeafCount.familyScanWith P.matrix P.linear z f, positive A n r L z P) := by
  let f' := fun w => f w (Direct.changes (digits n) P.matrix (widths w))
  have h : measuredWith A z P f = measured A z P f' := by
    simp only [measuredWith, windowWith_eq, measured, f']
  rw [h, measured_eq hn, LeafCount.familyScanWith_eq]
  rfl

open PrefixBlocks (Task)

variable {d : ℕ}

/-- A scalar estimate attached to a prescribed positive-frequency task,
with its two exact dimensions and the actual precision of the prime. -/
theorem measuredTask_eq (hn : 2 ≤ n) (A : ℕ) (r : ℕ) (T : Task (digits n))
    (f : Window n r (DigitPhase.lengths T.B T.u T.v T.k) → Handler n M) :
    let z := DigitPhase.corner T.B T.u T.v T.k
    measuredWith A z ⟨T.A,T.c⟩ f =
      (LeafCount.familyScanWith T.A T.c z f,
        taskBudget A (n := n) rfl r T) := by
  intro z
  exact measuredWith_eq hn A z ⟨T.A,T.c⟩ f

abbrev TaskHandler (T : Task d) (M : Type) :=
  MovingPoisson.Family T.b (DigitPhase.lengths T.B T.u T.v T.k) →
    RationalFrameSum.Change d d → List ℤ → CellIntegral.Index (d+d) → M

def taskMeasured (A : ℕ) (T : Task d) (f : TaskHandler T M) : M × ℕ :=
  let z := DigitPhase.corner T.B T.u T.v T.k
  let u := LeafCount.families T.b (d+d) (DigitPhase.lengths T.B T.u T.v T.k) fun g =>
    let X := Measured.changes d T.A (MovingPoisson.widths g)
    let I := referenceInput T.A T.c z g X.1
    let leaf := f g X.1
    let t := LeafCount.scan g fun j =>
      let y := ball I.center (fun q => leaf q j) I.sq (radiusSquare T.b (d+d)) [] 0
      (y.1, 1 + X.2 + y.2 * faceUnits (2 * (d+d)))
    (t.1.1, 1 + t.2 + t.1.2)
  (u.1, 2^(A * (d+d)) * u.2)

/-- The counter runs with the fields of the task itself. Only the
comparison with the external budget needs the two parameter equalities. -/
theorem taskMeasured_eq (hn : 2 ≤ n) (A : ℕ) (hd : d = digits n) (r : ℕ)
    (T : Task d) (hb : T.b = bits n r) (f : TaskHandler T M) :
    taskMeasured A T f =
      (LeafCount.familyScanWith T.A T.c (DigitPhase.corner T.B T.u T.v T.k) f,
        taskBudget A hd r T) := by
  subst d
  obtain ⟨b,B,u,v,k,X,c⟩ := T
  dsimp only at hb
  subst b
  exact measuredTask_eq hn A r ⟨bits n r,B,u,v,k,X,c⟩ f

/-! ## Full face allowance for every retained leaf -/

open DLog.MovingPoisson (directFrame referenceBall)
open DLog.RationalGeometry (castVec)

/-- The number of points in the reference ball is at most the number of
visited search nodes counted in the cost schedule. -/
theorem points_le_tree (hl : ∀ i, 0 < L i) (z : Z (rank n)) (P : Phase n)
    (w : Window n r L) :
    (referenceBall (directFrame P.matrix hl w) (castVec P.linear) z).card ≤
      tree n r P.matrix P.linear (widths w) (centers z w) := by
  have h := MovingPoisson.referenceVisits_eq P.matrix P.linear z w (directFrame P.matrix hl w)
  rw [← MovingPoisson.directFrame_spec P.matrix hl w] at h
  refine le_trans ?_ (traversal_eq z P w).le
  exact (ExactBall.card_ball_le_visits _ (directFrame P.matrix hl w).run.order.2 _).trans_eq h.symm

/-- Even a full face calculation at every leaf fits the charge for the
corresponding positive transform. This uses the actual dependent index
set, without the coarse power-of-two bound used for numerical errors. -/
theorem leaves_paid (hn : 2 ≤ n) (A : ℕ) (hl : ∀ i, 0 < L i) (z : Z (rank n))
    (P : Phase n) :
    (univ : Finset (LeafCount.Index
        (directFrame P.matrix hl (b := bits n r)) (castVec P.linear) z)).card *
        faceUnits (2 * rank n) ≤ positive A n r L z P := by
  rw [LeafCount.card_eq, sum_mul, positive]
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
  apply sum_le_sum
  intro w _
  rw [cell_count hn, mul_comm _ (slabs w).card, mul_assoc]
  unfold windowUnits
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (points_le_tree hl z P w)).trans
    (Nat.le_add_left _ _))

/-! ## Executable checks of values and accounting -/

-- A two-dimensional unit ball includes all four boundary points and
-- the origin. There are nine visits in all, including the root.
#guard ball 0 (fun _ => ((1 : ℤ), (-2 : ℤ))) [1,1] 1 [] 0 == ((5,-10),9)

-- A half-integral shift and a zero radius leave no children.
#guard ball (fun _ => 1/2) (fun _ => ((1 : ℤ), (-2 : ℤ))) [1] 0 [] 0 == ((0,0),1)

-- A rank-four traversal on one fixed family. The independent schedule
-- and the counter embedded in the traversal give the same price.
private def checkWindow : Window 2 3 (fun _ => 8192) := fun _ => none
private def checkPhase : Phase 2 := ⟨0,0⟩

#guard windowWith 0 checkPhase checkWindow (fun _ _ _ => ((1 : ℤ), (-2 : ℤ))) ==
  ((1,-2), windowUnits 0 checkPhase checkWindow)

end DLog.LeafWork
