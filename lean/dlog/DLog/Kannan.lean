import DLog.ProgramWork
import DLog.RationalLLL
import DLog.PrimitiveColumn
import DLog.GramShortest

/-!
# A rational Kannan reduction proposal for the checked program

Use LLL, recursively reduce the projected suffix, shorten the first
pair when necessary, and enumerate the quasi-HKZ basis. The first
shortest vector is extended by Bézout operations, then the suffix is
reduced again. The bounded loop is total even on malformed Gram inputs.

Correctness of the final logarithm below is by the independent rational
checks in GramLoop. KannanCost proves that this preparation already
succeeds on every valid input. The bit-cost analysis is in the paper.
-/

namespace DLog.Kannan

open Matrix Filter
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (change)
open DLog.FastMatrix (tabulate)

variable {n p : ℕ}

/-- Materialize the full change before returning from each recursive call.
The flag records exhaustion of the local quasi-HKZ loop. -/
structure Step (n : ℕ) where
  table : Vector (Vector ℤ n) n
  finished : Bool

def Step.matrix (x : Step n) : ZMat n :=
  Matrix.of fun i j => (x.table.get i).get j

@[noinline] def save (M : ZMat n) (finished : Bool) : Step n :=
  ⟨Vector.ofFn (fun i => Vector.ofFn (M i)), finished⟩

theorem save_matrix (M : ZMat n) (finished : Bool) : (save M finished).matrix = M := by
  ext i j
  simp [Step.matrix, save]

/-- Gram of the projection orthogonal to the first column. -/
@[macro_inline] def project (G : QMat (n+1)) : QMat n :=
  tabulate (Matrix.of fun i j =>
    G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0)

/-- Keep the first column fixed. -/
def onTail (M : ZMat n) : ZMat (n+1) :=
  Matrix.of (Fin.cases (Matrix.vecCons 1 0)
    (fun i => Matrix.vecCons 0 (M i)))

/-- Lift a projected change, and size-reduce the whole result. -/
def tailStep (red : QMat n → Step n) (G : QMat (n+1)) (x : Step (n+1)) : Step (n+1) :=
  let H := change G x.matrix
  let y := red (project H)
  let M := tabulate (x.matrix * onTail y.matrix)
  let N := RationalLLL.sizeReduce (change G M)
  save (M * N) (x.finished && y.finished)

/-- Successful completion is the quasi-HKZ test on the first two columns.
When the test fails, replace this pair by its Gauss reduction. -/
def improve (red : QMat (n+2) → Step (n+2)) (G : QMat (n+3)) :
    ℕ → Step (n+3) → Step (n+3)
  | 0, x => {x with finished := false}
  | fuel+1, x =>
    let y := tailStep red G x
    let H := change G y.matrix
    if 3 * H 0 0 ≤ 4 * H 1 1 then y else
      let f := Fin.castLE (show 2 ≤ n+3 by omega)
      let N := RationalLLL.gauss (H.submatrix f f)
      improve red G fuel (save (y.matrix * GramMatrix.onPrefix (n+3) N) y.finished)

/-- Enumerate the quasi-HKZ basis exactly. An unchanged shortest first
column makes the last projected reduction unnecessary. -/
def finish (red : QMat (n+2) → Step (n+2)) (G : QMat (n+3)) (x : Step (n+3)) :
    Step (n+3) :=
  let H := change G x.matrix
  let z := GramShortest.search H
  if z = GramShortest.first (n+3) then x else
    let M := tabulate (x.matrix * PrimitiveColumn.extend z)
    let N := RationalLLL.lll (change G M)
    tailStep red G (save (M * N) x.finished)

/-- Work entirely with the rational Gram matrix. The initial LLL guarantee
and the strict 3/4 decrease already suffice for this generous fuel bound. -/
def reduce : (n : ℕ) → QMat n → Step n
  | 0, _ => save 1 true
  | 1, _ => save 1 true
  | 2, G => save (RationalLLL.gauss G) true
  | n+3, G =>
    let red := reduce (n+2)
    let x := save (RationalLLL.lll G) true
    finish red G (improve red G (4*(n+3)+4) x)

/-- The candidate uses only the active rational Gram matrix. -/
def proposal : GramLoop.Proposal := fun n G => (reduce n G).table

/-- Direct test that the proposed local reductions along the alternating
recursion finish and never need a replacement. -/
def checkedPath : ℕ → {n : ℕ} → QMat n → Bool
  | 0, n, _ => decide (n = 0)
  | fuel+1, n, G =>
    if n = 0 then true else
      let x := reduce n G
      let E := change G x.matrix
      let k := RationalSegment.cut (GramData.squares E)
      x.finished && GramLoop.accepts G x.matrix &&
        checkedPath fuel (GramData.dualPrefix E k)

def solve (g h : (ZMod p)ˣ) := Program.runWith proposal g h

theorem solve_correct [Fact p.Prime] (g h : (ZMod p)ˣ) :
    match solve g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  Program.runWith_correct proposal g h

theorem solve_eq [Fact p.Prime] (g h : (ZMod p)ˣ) :
    solve g h = Solver.solve g h :=
  Program.runWith_eq proposal g h

/-- Weighted count for these concrete changes. This is not a bit-cost
formalization of the internal reduction steps. -/
theorem rate (a C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g h : (ZMod p)ˣ,
      ((match solve g h with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
        (ProgramWork.operations proposal g h a C : ℝ) ≤
        Real.exp ((2 * Real.sqrt 10 + ε) * Cost.naturalScale p)) := by
  filter_upwards [ProgramWork.all_proposals a C hε] with p hp
  exact fun hprime g h => hp hprime g h proposal

end DLog.Kannan
