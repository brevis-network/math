import DLog.PairShell
import DLog.PairResult

/-!
# The paired search from full damped Gaussian sums

The signed ball is extracted by rational interpolation before the two
real-grid extrapolations. Each input to the algorithm now approximates
a sum over the full integer lattice at a positive real shell node.
-/

namespace DLog.PairShellResult

open DLog.BallPhase (Task)
open DLog.BallWindow (Requested)
open DLog.BallInterpolation (Index value)
open DLog.PairSparse (Pairing)
open DLog.PairBox (windows)
open DLog.PairPrimes (dim)
open DLog.PairProducts (cutoff)
open DLog.PairRational (Group Outer Item Inner)
open DLog.PairCombine (dampingPoint phasePoint)
open DLog.Precision (eps)

abbrev Samples (T : Task) :=
  Group T → Outer T → Item T → Inner T → Index T.N → ℚ × ℚ

abbrev Source := (T : Task) → Samples T

variable {p : ℕ} {T : Task} {P : Pairing T.d} {g h : (ZMod p)ˣ} {Y : Source}

def work (T : Task) := PairShell.work T (cutoff T.b T.d)

/-- Only one extra shell index is used for each product on the two grids. -/
def extract (T : Task) (v : Samples T) : PairStream.Samples T :=
  fun a j q k => PairShell.output T (cutoff T.b T.d) (v a j q k)

def source (Y : Source) : PairStream.Source := fun T => extract T (Y T)

def positive (Y : Source) : BallFourier.Evaluator := PairStream.positive (source Y)

def solve (g h : (ZMod p)ˣ) (Y : Source) : Option ℕ := PairStream.solve g h (source Y)

noncomputable def pairs (T : Task) (P : Pairing T.d) (a : Group T) (q : Item T) :=
  PairModes.toPairs P (windows T a).fine q.2

/-- The two integer blocks have no truncation, and the quadratic weight
in both blocks is real. The bilinear phase may be complex. -/
noncomputable def target (T : Task) (P : Pairing T.d) (a : Group T) (j : Outer T)
    (q : Item T) (k : Inner T) (l : Index T.N) : ℂ :=
  PairShell.sample T (windows T a) (pairs T P a q) (dampingPoint j) (phasePoint k)
    (cutoff T.b T.d) l

def NodeAccurate (P : Pairing T.d) (v : Samples T) : Prop :=
  ∀ a j q k l, ‖value (v a j q k l) - target T P a j q k l‖ ≤ eps (work T)

def Accurate (g h : (ZMod p)ˣ) (Y : Source) : Prop :=
  ∀ T : Task, ∀ r : Requested g h (dim p) T,
    NodeAccurate (PairResult.pairing (PairResult.even r)) (Y T)

/-- The sampled real-node condition for the paired streams follows by
shell interpolation, with all shifted nodes computed internally. -/
theorem node_accurate (ht : T.Valid) (hd : T.d ≤ T.b)
    (hl : ∀ i, T.L i ≤ 2 ^ (T.b ⌈/⌉ T.d)) {v : Samples T}
    (hv : NodeAccurate P v) : PairResult.NodeAccurate P (extract T v) := by
  intro a j q k
  have hw := PairBox.widths_of_bound ht hl a
  exact PairShell.real_error ht (PairShell.cutoff_ge T) hd
    (W := windows T a) (fun i => (hw i).1) (fun i => (hw i).2)
    (pairs T P a q) j k (hv a j q k)

theorem accurate [Fact p.Prime] (hy : Accurate g h Y) : PairResult.Accurate g h (source Y) := by
  intro T r
  have ht := r.good (BallFourier.pair_digits_pos p) (BallWindow.pair_digits_le p)
  exact node_accurate ht.toValid ht.digits_le (PairResult.side_le r) (hy T r)

theorem fourier_accurate [Fact p.Prime] (hy : Accurate g h Y) :
    BallFourier.Accurate g h (dim p) (BallFourier.interpret (positive Y)) :=
  PairResult.fourier_accurate (accurate hy)

theorem solve_correct [Fact p.Prime] (hy : Accurate g h Y) :
    match solve g h Y with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  PairResult.solve_correct (accurate hy)

open Filter in
theorem correct_and_cost (a c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (Y : Source)
      (cost : PairBridge.Event g h (positive Y) → ℕ),
      Accurate g h Y → (∀ i, cost i ≤ PairWork.unitCost p a c v) →
      ((match solve g h Y with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
        ((∑ i, cost i : ℕ) : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p)) := by
  filter_upwards [PairResult.correct_and_cost a c v hε] with p hp
  intro hprime g h Y cost hy hc
  let _ : Fact p.Prime := ⟨hprime⟩
  exact hp hprime g h (source Y) cost (accurate hy) hc

end DLog.PairShellResult
