import DLog.BallWindowProducts
import DLog.BallTrace

/-!
# Lattice evaluations on a single adaptive ball search

Each product and node determine one input to the lattice evaluator. A
single rational pair contributes to both components of the result. Only
the selected primes and tasks in one adaptive trace need accurate answers.
-/

namespace DLog.BallWindowTrace

open Finset
open DLog.BallWindow (Slot Requested)
open DLog.BallTheta (Oracle)
open DLog.BallInterpolation (Index weight dyadic)
open DLog.BallPhase (Task active)
open DLog.BallSearch (ModCounter)
open DLog.BallTrace (queries counter reference)

variable {p d : ℕ} {g h : (ZMod p)ˣ} {O : Oracle} {F : ModCounter p} {T : Task}

/-- Both components use the same lattice value and rational multiplier. -/
def raw (T : Task) (v : Slot T → ℚ × ℚ) (j : Index T.N) : ℚ × ℚ :=
  ∑ k : ↥(BallTheta.products T),
    let z := v (j, k)
    let c := BallTheta.scale T k.val
    (c * z.1, c * z.2)

/-- Accumulate both Lagrange sums in one pass through the nodes. -/
def finish (T : Task) (v : Slot T → ℚ × ℚ) : ℚ × ℚ :=
  let y := ∑ j : Index T.N,
    let u := BallTheta.roundPair (BallWindow.work T) (raw T v j)
    let w := weight (BallTheta.nodeApprox T) j
    (u.1 * w, u.2 * w)
  (dyadic (24 * T.b + 2) y.1, dyadic (24 * T.b + 2) y.2)

def response (O : Oracle) (T : Task) (s : Slot T) : ℚ × ℚ :=
  BallTheta.query O T s.1 s.2.val

def positive (O : Oracle) : BallFourier.Evaluator := fun T => finish T (response O T)

theorem raw_eq (O : Oracle) (T : Task) (j : Index T.N) :
    raw T (response O T) j = BallTheta.raw O T j := by
  unfold BallTheta.raw
  rw [sum_subtype _ (p := fun k => k ∈ BallTheta.products T) (fun _ => Iff.rfl)]
  rfl

theorem positive_eq (O : Oracle) : positive O = BallWindowSolve.positive O := by
  funext T
  simp only [positive, finish, raw_eq, Prod.fst_sum, Prod.snd_sum, BallWindowSolve.positive,
    BallWindow.evaluator, BallInterpolation.output, BallInterpolation.rationalEstimate,
    BallTheta.eval]

/-- Only tasks in the adaptive trace of the counter `F`. -/
def Visited (g h : (ZMod p)ˣ) (d : ℕ) (F : ModCounter p) (T : Task) : Prop :=
  ∃ Q ∈ queries g h d F, ∃ r ∈ Q.primes, ∃ j ∈ active p Q.d, ∃ t ∈ range (r - 1),
    T = BallFourier.input Q r j t

theorem Visited.requested [Fact p.Prime] (ht : Visited g h d F T) :
    Requested g h d T := by
  obtain ⟨Q, hQ, he⟩ := ht
  exact ⟨Q, BallTrace.query_needed hQ, he⟩

def AccurateOn (O : Oracle) (g h : (ZMod p)ˣ) (d : ℕ) (F : ModCounter p) : Prop :=
  ∀ T, Visited g h d F T → BallTheta.Accurate O T

theorem accurate_of_correct [Fact p.Prime] (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1)
    (ho : BallTheta.Correct O) : AccurateOn O g h d F :=
  fun _ ht => ho.accurate (ht.requested.good hd hdn)

theorem fourier_accurate [Fact p.Prime] (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1)
    (ho : AccurateOn O g h d F) :
    BallTrace.AccurateOn g h d F (BallFourier.interpret (positive O)) := by
  rw [positive_eq]
  intro Q hQ r hr j hj t ht
  have hv : Visited g h d F (BallFourier.input Q r j t) :=
    ⟨Q, hQ, r, hr, j, hj, t, ht, rfl⟩
  exact BallWindowSolve.close (hv.requested.good hd hdn) (ho _ hv)

/-- Correctness including the number of modular calls, assuming accuracy only
on the actual trace. -/
theorem run_eq [Fact p.Prime] (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1)
    (ho : AccurateOn O g h d (counter g d (positive O))) :
    BallFourier.run g h d (positive O) = BallLift.run g h :=
  BallTrace.run_eq hd (fourier_accurate hd hdn ho)

theorem solve_correct [Fact p.Prime] (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1)
    (ho : AccurateOn O g h d (counter g d (positive O))) :
    match BallFourier.solve g h d (positive O) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallTrace.solve_correct hd (fourier_accurate hd hdn ho)

/-- Accuracy can alternatively be required along a trace independent of the
approximation algorithm. -/
theorem solve_correct_of_reference [Fact p.Prime] (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p + 1)
    (ho : AccurateOn O g h d (reference g)) :
    match BallFourier.solve g h d (positive O) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallTrace.solve_correct_of_reference hd (fourier_accurate hd hdn ho)

def solve (g h : (ZMod p)ˣ) (O : Oracle) : Option ℕ := BallFourier.solveBall g h (positive O)

theorem solve_eq (g h : (ZMod p)ˣ) (O : Oracle) :
    solve g h O = BallWindowSolve.solveBall g h O := by
  rw [solve, positive_eq, BallWindowSolve.solveBall]

theorem solveBall_correct [Fact p.Prime]
    (ho : AccurateOn O g h (BallLimit.digits (Nat.clog 2 p))
      (counter g (BallLimit.digits (Nat.clog 2 p)) (positive O))) :
    match solve g h O with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  solve_correct (BallFourier.ball_digits_pos p) (BallWindow.ball_digits_le p) ho

end DLog.BallWindowTrace
