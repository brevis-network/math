import DLog.PairShellTrace
import DLog.PairShellReference

/-!
# Computing both components in one scan of the shell nodes

For a fixed window, quadrature entry and two real grid points, the rational
Gram factor and the scalar prefactor are shared by all shell nodes. The
outer fold reads one complex response per index and updates both rational
accumulators. A second fold generates the factors of its Lagrange weight.
-/

namespace DLog.PairShellStream

open Finset
open DLog.BallPhase (Task)
open DLog.BallInterpolation (Index dyadic)
open DLog.PairRational (Scalar)
open DLog.PairOracle (Oracle)
open DLog.PairGram (Output)
open DLog.PairProducts (cutoff)
open DLog.PairShellNode (argument bits factor)
open DLog.PairShellResult (work)

variable {n p N : ℕ}

def foldProduct (v : Fin n → ℚ) : ℚ := n.fold (fun i hi x => x * v ⟨i, hi⟩) 1

theorem foldProduct_eq (v : Fin n → ℚ) : foldProduct v = ∏ i, v i := by
  induction n with
  | zero => simp [foldProduct]
  | succ n ih =>
    rw [foldProduct, Nat.fold_succ, Fin.prod_univ_castSucc]
    exact congrArg (· * v (Fin.last n)) (ih (fun i => v i.castSucc))

def foldSum {M : Type} [AddCommMonoid M] (v : Fin n → M) : M :=
  n.fold (fun i hi x => x + v ⟨i, hi⟩) 0

theorem foldSum_eq {M : Type} [AddCommMonoid M] (v : Fin n → M) :
    foldSum v = ∑ i, v i := by
  induction n with
  | zero => simp [foldSum]
  | succ n ih =>
    rw [foldSum, Nat.fold_succ, Fin.sum_univ_castSucc]
    exact congrArg (· + v (Fin.last n)) (ih (fun i => v i.castSucc))

def weight (x : Index N → ℚ) (j : Index N) : ℚ :=
  let xj := x j
  foldProduct fun i => if i ≠ j then
    let xi := x i
    (1 - xi) / (xj - xi)
  else 1

theorem weight_eq (x : Index N → ℚ) (j : Index N) :
    weight x j = BallInterpolation.weight x j := by
  rw [weight, BallInterpolation.weight, ← filter_ne', prod_filter]
  exact foldProduct_eq _

/-- One pair and one counter increment per sample. -/
def counted (b : ℕ) (x : Index N → ℚ) (v : Index N → Scalar) : Scalar × ℕ :=
  let s : Scalar × ℕ := foldSum fun j : Index N =>
    let z := v j
    let w := weight x j
    ((z.1 * w, z.2 * w), 1)
  ((dyadic (24 * b + 2) s.1.1, dyadic (24 * b + 2) s.1.2), s.2)

theorem counted_eq (b : ℕ) (x : Index N → ℚ) (v : Index N → Scalar) :
    counted b x v = (BallInterpolation.output b x v, N + 1) := by
  simp only [counted, foldSum_eq, Prod.fst_sum, Prod.snd_sum, weight_eq,
    BallInterpolation.output, BallInterpolation.rationalEstimate,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- These rational objects are independent of the shell node. Only the
outer diagonal of the matrix depends on the scanned index. -/
def extract (O : Oracle) (T : Task) (D : Output T.d) : Scalar × ℕ :=
  let F := factor D
  let s := PairPoisson.shift T.k F.R T.c
  let ξ := PairPoisson.modulation T.k F.R D.G D.β
  let t := bits T
  let c := PairFactor.approx D.G D.δ t
  let C := cutoff T.b T.d
  let w := work T
  counted (512 * C) (PairShell.nodeApprox T C) fun l =>
    let M := PairPoisson.basis (argument T l) T.A F.R
    PairNode.approx w c (O T.k T.d F.m M s ξ t)

theorem extract_eq (O : Oracle) (T : Task) (D : Output T.d) :
    extract O T D =
      (PairShell.output T (cutoff T.b T.d) (PairShellNode.sample O T D), T.N + 1) :=
  counted_eq _ _ _

/-- The shell index in the paired workload counts exactly these samples. -/
theorem extract_count (O : Oracle) (T : Task) (D : Output T.d) :
    (extract O T D).2 = T.N + 1 := by rw [extract_eq]

/-- Summing the counters at every retained window and both common grids
recovers the exact cardinality used for this task in the event model. -/
theorem task_count (O : Oracle) (T : Task) (P : PairSparse.Pairing T.d) :
    (∑ a : PairRational.Group T, ∑ j : PairRational.Outer T, ∑ q : PairRational.Item T,
      ∑ k : PairRational.Inner T,
        (extract O T (PairGramInput.output T P a j q k)).2) =
      Fintype.card (PairBridge.TaskIndex T) := by
  rw [PairBridge.taskIndex_card]
  simp only [extract_count, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    PairProducts.card_group, PairProducts.card_quad, PairBridge.taskUnits,
    PairProducts.count, PairWork.repeats, PairWork.damping, PairWork.phase]
  ring

def source (O : Oracle) : PairStream.Source :=
  fun T a j q k => if he : Even T.d then
    (extract O T (PairGramInput.output T (PairResult.pairing he) a j q k)).1
  else 0

theorem source_eq (O : Oracle) :
    source O = PairShellResult.source (PairShellNode.source O) := by
  funext T a j q k
  by_cases he : Even T.d
  · simp only [source, dif_pos he, extract_eq, PairShellResult.source, PairShellResult.extract]
    congr 1
    funext l
    rw [PairShellNode.source, dif_pos he]
  · simp [source, he, PairShellResult.source, PairShellResult.extract, PairShellNode.source,
      PairShell.output, BallInterpolation.output, BallInterpolation.rationalEstimate, dyadic]
    rfl

def positive (O : Oracle) : BallFourier.Evaluator := PairStream.positive (source O)
def solve (g h : (ZMod p)ˣ) (O : Oracle) : Option ℕ := PairStream.solve g h (source O)

theorem positive_eq (O : Oracle) : positive O = PairShellNode.positive O := by
  rw [positive, source_eq]
  rfl

theorem solve_eq (g h : (ZMod p)ˣ) (O : Oracle) :
    solve g h O = PairShellNode.solve g h O := by
  rw [solve, source_eq]
  rfl

theorem solve_correct [Fact p.Prime] (g h : (ZMod p)ˣ) {O : Oracle}
    (ho : PairOracle.Correct O) :
    match solve g h O with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  rw [solve_eq]
  exact PairShellNode.solve_correct g h ho

/-- A finite reference computation, independent of any accuracy assumption.
No cost bound for its direct lattice enumeration is asserted. -/
def reference (g h : (ZMod p)ˣ) := solve g h PairReference.evaluator

theorem reference_eq (g h : (ZMod p)ˣ) : reference g h = PairShellReference.solve g h :=
  solve_eq _ _ _

theorem reference_correct [Fact p.Prime] (g h : (ZMod p)ˣ) :
    match reference g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  solve_correct g h PairReference.correct

open Filter in
theorem correct_and_cost (A c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (O : Oracle)
      (cost : PairBridge.Event g h (positive O) → ℕ),
      PairShellTrace.Accurate O g h →
      (∀ i, cost i ≤ PairShellTrace.price g h (positive O) A c v i) →
      ((match solve g h O with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
        ((∑ i, cost i : ℕ) : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p)) := by
  filter_upwards [PairShellTrace.correct_and_cost A c v hε] with p hp
  intro hprime g h O
  rw [positive_eq, solve_eq]
  exact hp hprime g h O

end DLog.PairShellStream
