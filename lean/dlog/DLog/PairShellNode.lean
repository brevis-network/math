import DLog.PairShellSize
import DLog.PairGramInput
import DLog.PairFactor
import DLog.PairSquares
import DLog.PairOracle

/-!
# The paired algorithm with a rational rectangular lattice evaluator

The filter form is completed over the rationals. A rational rectangular
factor of its inverse determines the basis, translation and modulation
of one lattice sum. The only numerical accuracy premise is on that sum.
All normalization factors, nodes and interpolation steps are computed.
-/

namespace DLog.PairShellNode

open Matrix
open DLog.BallPhase (Task)
open DLog.BallWindow (Requested)
open DLog.BallInterpolation (Index value)
open DLog.PairGram (Output)
open DLog.PairGramInput (output)
open DLog.PairOracle (Oracle)
open DLog.PairSparse (Pairing)
open DLog.PairBox (windows)
open DLog.PairPrimes (dim)
open DLog.PairProducts (lam cutoff)
open DLog.PairRational (Group Outer Item Inner)
open DLog.PairCombine (dampingPoint phasePoint)
open DLog.PairShellResult (work pairs)
open DLog.RationalGeometry (castMatrix castVec)
open DLog.Precision (eps)

variable {p : ℕ} {g h : (ZMod p)ˣ} {T : Task} {O : Oracle}

/-- The requested theta precision includes nine times the joint bit
parameter for its magnitude and the prefactor error margin. -/
def bits (T : Task) : ℕ := PairNode.guardBits (work T) (9 * lam T.b T.d) T.b

def argument (T : Task) (l : Index T.N) : ℚ :=
  (PairShell.shift T (cutoff T.b T.d) : ℚ) + l.val

theorem argument_pos (T : Task) (l : Index T.N) : 0 < argument T l := by
  have := PairShell.shift_pos T (cutoff T.b T.d)
  unfold argument
  positivity

theorem argument_eq (T : Task) (l : Index T.N) :
    (argument T l : ℝ) = PairShell.argument T (cutoff T.b T.d) l := by
  simp [argument, PairShell.argument]

/-- The factor of the inverse is computed from the stored rational inverse. -/
def factor {d : ℕ} (D : Output d) := PairSquares.factor D.inv

def basis (T : Task) (D : Output T.d) (l : Index T.N) :=
  PairPoisson.basis (argument T l) T.A (factor D).R

def shift (T : Task) (D : Output T.d) := PairPoisson.shift T.k (factor D).R T.c

def modulation (T : Task) (D : Output T.d) :=
  PairPoisson.modulation T.k (factor D).R D.G D.β

noncomputable def theta (T : Task) (D : Output T.d) (l : Index T.N) : ℂ :=
  PairNode.lattice (basis T D l) (shift T D) (modulation T D)

def query (O : Oracle) (T : Task) (D : Output T.d) (l : Index T.N) : ℚ × ℚ :=
  O T.k T.d (factor D).m (basis T D l) (shift T D) (modulation T D) (bits T)

def sample (O : Oracle) (T : Task) (D : Output T.d) (l : Index T.N) : ℚ × ℚ :=
  PairFactor.sample D.G D.δ (work T) (9 * lam T.b T.d) T.b (query O T D l)

/-- One rational lattice computation supplies the full complex input. -/
def Close (O : Oracle) (T : Task) (D : Output T.d) (l : Index T.N) : Prop :=
  ‖value (query O T D l) - theta T D l‖ ≤ eps (bits T)

section Entry

variable (T : Task) (P : Pairing T.d) (a : Group T) (j : Outer T) (q : Item T) (k : Inner T)

local notation "D" => output T P a j q k

theorem gram_pos (hv : T.Valid) : (castMatrix (D).G).PosDef := by
  rw [(PairGramInput.represents T P a j q k).matrix]
  exact PairGram.posDef _ (fun i => PairInterval.width_pos (hv.lengths i) (a i))
    (show 2 ≤ dampingPoint j from AnalyticSums.damping_node_ge _ j) (PairShell.phasePoint_bound k)

theorem factor_eq (hv : T.Valid) : (factor D).Rᵀ * (factor D).R = (D).G⁻¹ := by
  have hh := PairGramInput.represents T P a j q k
  have hp : (castMatrix (D).inv).PosDef := by
    rw [hh.inv_eq, RationalGeometry.cast_inv]
    exact (gram_pos T P a j q k hv).inv
  exact (PairSquares.factor_eq hp).trans hh.inv_eq

theorem basis_injective (hv : T.Valid) (l : Index T.N) :
    Function.Injective (basis T D l).mulVec := by
  have hg : (D).G.det ≠ 0 := by
    have hp := (gram_pos T P a j q k hv).det_pos
    rw [← RationalGeometry.cast_det] at hp
    exact (Rat.cast_pos.mp hp).ne'
  exact PairPoisson.basis_injective (argument_pos T l).ne' hg
    (factor_eq T P a j q k hv) T.A

theorem target_eq (hv : T.Valid) (l : Index T.N) :
    PairShellResult.target T P a j q k l =
      (PairPoisson.prefactor (castMatrix (D).G) ((D).δ : ℝ) : ℂ) * theta T D l := by
  have hh := PairGramInput.represents T P a j q k
  have he := PairNode.initial_eq (argument_pos T l) (gram_pos T P a j q k hv)
    (factor_eq T P a j q k hv) (D).β (D).δ T.A T.c
  refine Eq.trans ?_ he
  rw [PairShellResult.target, PairShell.sample, PairShell.initial_completed T (windows T a) (pairs T P a q)
    (fun i => PairInterval.width_pos (hv.lengths i) (a i))
    (show 2 ≤ dampingPoint j from AnalyticSums.damping_node_ge _ j) (PairShell.phasePoint_bound k),
    argument_eq, hh.matrix, hh.center, hh.offset]
  rfl

theorem theta_bound (hv : T.Valid) (hd : T.d ≤ T.b) (hk : T.k ≤ T.b)
    (hl : ∀ i, T.L i ≤ 2 ^ (T.b ⌈/⌉ T.d)) (l : Index T.N) :
    ‖theta T D l‖ ≤ (2 : ℝ) ^ (9 * lam T.b T.d) := by
  have hh := PairGramInput.represents T P a j q k
  have hr := PairNode.cast_factor (factor_eq T P a j q k hv)
  rw [hh.matrix] at hr
  rw [theta, basis, shift, modulation, PairNode.lattice_eq, argument_eq, hh.matrix]
  exact PairShell.theta_window hv hd hk hl a (pairs T P a q) j k l (castVec (D).β) hr

theorem prefactor_bound (hv : T.Valid) (hd : T.d ≤ T.b)
    (hl : ∀ i, T.L i ≤ 2 ^ (T.b ⌈/⌉ T.d)) :
    PairPoisson.prefactor (castMatrix (D).G) ((D).δ : ℝ) ≤ 2 ^ (17 * T.b) := by
  have hh := PairGramInput.represents T P a j q k
  rw [PairPoisson.prefactor, hh.matrix, ← hh.determinant]
  exact (PairGramInput.bounds T P a j q k hv hd hl).prefactor

theorem sample_error (hv : T.Valid) (hd : T.d ≤ T.b) (hk : T.k ≤ T.b)
    (hl : ∀ i, T.L i ≤ 2 ^ (T.b ⌈/⌉ T.d)) (l : Index T.N) (ho : Close O T D l) :
    ‖value (sample O T D l) - PairShellResult.target T P a j q k l‖ ≤ eps (work T) := by
  rw [target_eq T P a j q k hv]
  exact PairFactor.sample_error (gram_pos T P a j q k hv) (prefactor_bound T P a j q k hv hd hl)
    (theta_bound T P a j q k hv hd hk hl l) ho

end Entry

/-- The unused odd branch extends the evaluator to arbitrary task records. -/
def source (O : Oracle) : PairShellResult.Source :=
  fun T a j q k l =>
    if he : Even T.d then sample O T (output T (PairResult.pairing he) a j q k) l else 0

def positive (O : Oracle) : BallFourier.Evaluator := PairShellResult.positive (source O)

def solve (g h : (ZMod p)ˣ) (O : Oracle) : Option ℕ := PairShellResult.solve g h (source O)

/-- A local numerical premise, restricted to the selected auxiliary primes,
active boxes, retained products and three real grids. -/
def Accurate (O : Oracle) (g h : (ZMod p)ˣ) : Prop :=
  ∀ (T : Task) (r : Requested g h (dim p) T), ∀ a j q k l,
    Close O T (output T (PairResult.pairing (PairResult.even r)) a j q k) l

theorem accurate_of_correct [Fact p.Prime] (ho : PairOracle.Correct O) : Accurate O g h := by
  intro T r a j q k l
  have ht := r.good (BallFourier.pair_digits_pos p) (BallWindow.pair_digits_le p)
  exact ho _ _ _ _ (basis_injective T _ a j q k ht.toValid l) _ _ _

theorem shell_accurate [Fact p.Prime] (ho : Accurate O g h) :
    PairShellResult.Accurate g h (source O) := by
  intro T r a j q k l
  have ht := r.good (BallFourier.pair_digits_pos p) (BallWindow.pair_digits_le p)
  rw [source, dif_pos (PairResult.even r)]
  exact sample_error T _ a j q k ht.toValid ht.digits_le ht.dim_le
    (PairResult.side_le r) l (ho T r a j q k l)

theorem fourier_accurate [Fact p.Prime] (ho : Accurate O g h) :
    BallFourier.Accurate g h (dim p) (BallFourier.interpret (positive O)) :=
  PairShellResult.fourier_accurate (shell_accurate ho)

theorem run_eq [Fact p.Prime] (ho : Accurate O g h) :
    BallFourier.run g h (dim p) (positive O) = BallLift.run g h :=
  BallFourier.run_eq (BallFourier.pair_digits_pos p) (fourier_accurate ho)

theorem solve_of_accurate [Fact p.Prime] (ho : Accurate O g h) :
    match solve g h O with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  PairShellResult.solve_correct (shell_accurate ho)

theorem solve_correct [Fact p.Prime] (g h : (ZMod p)ˣ) (ho : PairOracle.Correct O) :
    match solve g h O with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  solve_of_accurate (accurate_of_correct ho)

open Filter in
/-- The error assumption is now solely on rational lattice inputs. The bit
cost of each event, including lattice computation, remains an independent premise. -/
theorem correct_and_cost (a c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (O : Oracle)
      (cost : PairBridge.Event g h (positive O) → ℕ),
      Accurate O g h → (∀ i, cost i ≤ PairWork.unitCost p a c v) →
      ((match solve g h O with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
        ((∑ i, cost i : ℕ) : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p)) := by
  filter_upwards [PairShellResult.correct_and_cost a c v hε] with p hp
  intro hprime g h O cost ho hc
  let _ : Fact p.Prime := ⟨hprime⟩
  exact hp hprime g h (source O) cost (shell_accurate ho) hc

end DLog.PairShellNode
