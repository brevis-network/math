import DLog.BallWindow
import DLog.BallTheta

/-!
# Discrete logarithms conditional on the requested lattice evaluations

The node approximations, summation of the signed Gaussian products, interpolation,
weighted Fourier inversion and streamed CRT are the concrete rational algorithms.
The remaining numerical hypothesis specifies the accuracy of the lattice calls.

Both choices of filter dimension below use the single-coordinate sparse window.
These correctness statements make no assertion about the cost of a paired
integral expansion or the running time of a supplied lattice evaluator.
-/

namespace DLog.BallWindowSolve

open DLog.BallPhase (Task)
open DLog.BallWindow (Good Requested)
open DLog.BallTheta (Oracle)

variable {p d : ℕ} {g h : (ZMod p)ˣ} {O : Oracle} {T : Task}

/-- The positive transform now takes only an evaluator on rational lattice data. -/
def positive (O : Oracle) : BallFourier.Evaluator :=
  BallWindow.evaluator BallTheta.nodeApprox (BallTheta.eval O)

/-- Both rational input approximations follow from the elementary Gaussian
evaluator and the error bound on precisely the products used at this task. -/
theorem samples (ht : Good T) (ho : BallTheta.Accurate O T) :
    BallWindow.Samples BallTheta.nodeApprox (BallTheta.eval O) T :=
  ⟨BallTheta.node_error T, BallTheta.eval_error ht ho⟩

theorem close (ht : Good T) (ho : BallTheta.Accurate O T) :
    BallFourier.Close (BallFourier.interpret (positive O)) T :=
  BallWindow.close ht (samples ht ho)

/-- All interpolation denominators of the concrete algorithm are nonzero. -/
theorem separated (T : Task) {i j : BallInterpolation.Index T.N} (hij : i ≠ j) :
    BallTheta.nodeApprox T i - BallTheta.nodeApprox T j ≠ 0 :=
  BallWindow.denominator_ne_zero (BallTheta.node_error T) hij

/-- Restrict the accuracy requirement to selected primes, active boxes,
needed frequencies, nodes and retained Gaussian products. -/
def Accurate (O : Oracle) (g h : (ZMod p)ˣ) (d : ℕ) : Prop :=
  ∀ T : Task, Requested g h d T → BallTheta.Accurate O T

theorem accurate_of_correct [Fact p.Prime] (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1)
    (ho : BallTheta.Correct O) : Accurate O g h d :=
  fun _ ht => ho.accurate (ht.good hd hdn)

theorem fourier_accurate [Fact p.Prime] (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1)
    (ho : Accurate O g h d) :
    BallFourier.Accurate g h d (BallFourier.interpret (positive O)) :=
  BallWindow.accurate hd hdn (fun T ht => samples (ht.good hd hdn) (ho T ht))

/-- Both the count of modular queries and the answer coincide with the result
of the direct signed-ball implementation. -/
theorem run_eq [Fact p.Prime] (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1)
    (ho : Accurate O g h d) :
    BallFourier.run g h d (positive O) = BallLift.run g h :=
  BallFourier.run_eq hd (fourier_accurate hd hdn ho)

theorem solve_correct [Fact p.Prime] (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1)
    (ho : Accurate O g h d) :
    match BallFourier.solve g h d (positive O) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallFourier.solve_correct hd (fourier_accurate hd hdn ho)

/-- The actual asymmetric ball algorithm with the filter dimension from the
single-coordinate expansion. -/
def solveBall (g h : (ZMod p)ˣ) (O : Oracle) : Option ℕ :=
  BallFourier.solveBall g h (positive O)

/-- The same certified evaluator also accepts the rounded even digit count. -/
def solvePair (g h : (ZMod p)ˣ) (O : Oracle) : Option ℕ :=
  BallFourier.solvePair g h (positive O)

theorem solveBall_correct [Fact p.Prime]
    (ho : Accurate O g h (BallLimit.digits (Nat.clog 2 p))) :
    match solveBall g h O with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  solve_correct (BallFourier.ball_digits_pos p) (BallWindow.ball_digits_le p) ho

theorem solvePair_correct [Fact p.Prime]
    (ho : Accurate O g h (PairLimit.digits (Nat.clog 2 p))) :
    match solvePair g h O with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  solve_correct (BallFourier.pair_digits_pos p) (BallWindow.pair_digits_le p) ho

/-- A single uniform error specification on nonsingular rational lattice
inputs discharges every numerical premise of the first solver. -/
theorem solveBall_of_correct [Fact p.Prime] (g h : (ZMod p)ˣ) (ho : BallTheta.Correct O) :
    match solveBall g h O with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  solveBall_correct (accurate_of_correct (BallFourier.ball_digits_pos p)
    (BallWindow.ball_digits_le p) ho)

theorem solvePair_of_correct [Fact p.Prime] (g h : (ZMod p)ˣ) (ho : BallTheta.Correct O) :
    match solvePair g h O with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  solvePair_correct (accurate_of_correct (BallFourier.pair_digits_pos p)
    (BallWindow.pair_digits_le p) ho)

end DLog.BallWindowSolve
