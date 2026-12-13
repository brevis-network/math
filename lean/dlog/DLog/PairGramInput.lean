import DLog.PairRationalGram
import DLog.PairResult

/-!
# Rational square completion at the actual paired quadrature indices

All endpoints, widths, quadrature abscissas and interpolation nodes are
computed from the finite indices of the streamed solver. The remaining
numerical interface takes a task and the rational Gram data of one sample.
-/

namespace DLog.PairGramInput

open Finset Matrix
open DLog.BallPhase (Task)
open DLog.AnalyticSums (Lattice Sizes side)
open DLog.PairCombine (character dampingPoint phasePoint)
open DLog.PairProducts (Axis cutoff)
open DLog.PairSparse (Pairing)
open DLog.PairRational (Group Outer Item Inner)
open DLog.PairGram (Data Output)
open DLog.RationalGeometry (QV castVec castMatrix)
open DLog.PairBox (windows)

variable {d b L : ℕ}

/-- The coarse grid uses the full interval length. A detail choice halves
the width once per positive level. -/
def axisWidth (a : Axis b L) : ℚ := (L : ℚ) / 2 ^ PairInterval.level a

def axisCenter (z : ℤ) (a : Axis b L) : ℚ := (PairInterval.endpoint z a : ℚ) - 1 / 2

theorem axisWidth_eq (a : Axis b L) : (axisWidth a : ℝ) = PairInterval.width a := by
  simp [axisWidth, PairInterval.width, Boundary.scale]

theorem axisCenter_eq (z : ℤ) (a : Axis b L) :
    (axisCenter z a : ℝ) = PairInterval.center z a := by
  simp [axisCenter, PairInterval.center, Boundary.leftEnd]

variable (T : Task) (p : Pairing T.d) (g : Group T) (j : Outer T) (q : Item T) (k : Inner T)

def widths : QV T.d := fun i => axisWidth (g i)
def centers : QV T.d := fun i => axisCenter (T.z i) (g i)

theorem widths_eq : castVec (widths T g) = (windows T g).width :=
  funext fun i => axisWidth_eq (g i)

theorem centers_eq : castVec (centers T g) = (windows T g).center :=
  funext fun i => axisCenter_eq (T.z i) (g i)

/-- Read one upper/lower bit on each axis and one midpoint and sign per pair. -/
def parameters : Data ℚ T.d (T.d / 2) where
  index := p
  fine i := (g i).isSome
  upper i := Sum.elim (fun t => (q.2 t).1.1) (fun t => (q.2 t).1.2.1) (p.symm i)
  node t := PairModes.abscissa (q.2 t)
  sign t := PairWeights.sign (q.2 t).1.2.2

theorem sign_le (i : Fin (T.d / 2)) : |(parameters T p g q).sign i| ≤ 1 := by
  change |PairWeights.sign (q.2 i).1.2.2| ≤ 1
  cases (q.2 i).1.2.2 <;> simp [PairWeights.sign]

theorem parameters_eq :
    (parameters T p g q).asPairs (sign_le T p g q) =
      PairModes.toPairs p (windows T g).fine q.2 := rfl

/-- Fully rational data of one real quadrature sample. -/
def output : Output T.d :=
  (parameters T p g q).atNode (widths T g) (centers T g) j k

theorem represents :
    (output T p g j q k).Represents (PairModes.toPairs p (windows T g).fine q.2)
      (windows T g).width (windows T g).center (dampingPoint j) (phasePoint k) := by
  have h := (parameters T p g q).atNode_represents (sign_le T p g q)
    (widths T g) (centers T g) j k
  rw [parameters_eq, widths_eq, centers_eq] at h
  exact h

/-- The original integer ball and bilinear character, with the completed
positive quadratic in the filter variable. -/
noncomputable def target (R : Output T.d) : ℂ :=
  ∑ x ∈ IntegerBall.ball T.k T.N, ∑' y : Lattice T.d,
    character T x y * (Real.exp (-Real.pi * (R.energy (fun i => y i) : ℝ)) : ℂ)

theorem realValues_eq (ht : T.Valid) :
    PairRules.realValues T p (windows T) g j q k = target T (output T p g j q k) := by
  have hw (i : Fin T.d) : 0 < (windows T g).width i :=
    PairInterval.width_pos (ht.lengths i) (g i)
  have h := (represents T p g j q k).lattice_eq hw
    (AnalyticSums.damping_node_ge _ j) (PairGram.phasePoint_abs k)
  exact sum_congr rfl fun x _ => tsum_congr fun y => by rw [h y]

/-- The matrix, its inverse and determinant are all rational. The final
inequalities concern the normalization needed after Poisson summation. -/
structure Bounds (R : Output T.d) : Prop where
  positive : R.G.PosDef
  inv_positive : R.inv.PosDef
  inverse : R.inv = R.G⁻¹
  det_eq : R.det = R.G.det
  det_pos : 0 < R.det
  offset : -3 * (T.d : ℚ) ≤ R.δ
  lower : ∀ x : Fin T.d → ℝ, (∑ i, x i ^ 2) / (2 * side T.b T.d ^ 2) ≤
    x ⬝ᵥ castMatrix R.G *ᵥ x
  prefactor : Real.exp (-Real.pi * (R.δ : ℝ)) / Real.sqrt (R.det : ℝ) ≤ 2 ^ (17 * T.b)

theorem bounds (ht : T.Valid) (hd : T.d ≤ T.b)
    (hl : ∀ i, T.L i ≤ 2 ^ (T.b ⌈/⌉ T.d)) : Bounds T (output T p g j q k) := by
  have h := represents T p g j q k
  have hw := PairBox.widths_of_bound ht hl g
  have hs : Sizes (IntegerBall.ball T.k T.N) (windows T g).width T.b T.b :=
    ⟨ht.lattice, hd, le_rfl, fun i => (hw i).1, fun i => (hw i).2⟩
  have he : 2 ≤ dampingPoint j := AnalyticSums.damping_node_ge _ j
  have hk := PairGram.phasePoint_abs k
  refine ⟨h.posDef hs.width_pos he hk, h.inv_posDef hs.width_pos he hk,
    h.inv_eq, h.det_eq, h.det_pos hs.width_pos he hk, h.offset_lower hs.width_pos he hk, ?_, ?_⟩
  · rw [h.matrix]
    exact PairGram.lower _ hs.width_pos hs.width_le he hk
  · rw [h.offset, h.determinant]
    exact PairGram.prefactor_node_le _ _ hs j k

/-! ## The remaining numerical interface -/

open DLog.BallWindow (Requested)
open DLog.PairPrimes (dim)
open DLog.RationalInput (value)

abbrev Evaluator := (T : Task) → Output T.d → ℚ × ℚ

/-- The odd branch makes the function total on arbitrary tasks. The paired
solver only requests tasks whose digit dimension is even. -/
def samples (f : Evaluator) : PairStream.Source :=
  fun T g j q k =>
    if h : Even T.d then f T (output T (PairResult.pairing h) g j q k) else 0

def solve {r : ℕ} (u v : (ZMod r)ˣ) (f : Evaluator) : Option ℕ :=
  PairStream.solve u v (samples f)

def Close (f : Evaluator) (T : Task) (R : Output T.d) : Prop :=
  ‖target T R - value (f T R)‖ ≤ Precision.eps (384 * cutoff T.b T.d)

def Accurate {r : ℕ} (u v : (ZMod r)ˣ) (f : Evaluator) : Prop :=
  ∀ (T : Task) (h : Requested u v (dim r) T), ∀ g j q k,
    Close f T (output T (PairResult.pairing (PairResult.even h)) g j q k)

variable {T : Task} {r : ℕ} {u v : (ZMod r)ˣ} {f : Evaluator}

theorem requested_bounds [Fact r.Prime] (h : Requested u v (dim r) T)
    (g : Group T) (j : Outer T) (q : Item T) (k : Inner T) :
    Bounds T (output T (PairResult.pairing (PairResult.even h)) g j q k) := by
  have ht := h.good (BallFourier.pair_digits_pos r) (BallWindow.pair_digits_le r)
  exact bounds _ _ _ _ _ _ ht.toValid ht.digits_le (PairResult.side_le h)

theorem accurate_of_bounds [Fact r.Prime]
    (hf : ∀ T : Task, T.Valid → T.d ≤ T.b → ∀ R : Output T.d, Bounds T R → Close f T R) :
    Accurate u v f := by
  intro T h g j q k
  have ht := h.good (BallFourier.pair_digits_pos r) (BallWindow.pair_digits_le r)
  exact hf T ht.toValid ht.digits_le _ (requested_bounds h g j q k)

theorem samples_accurate [Fact r.Prime] (hf : Accurate u v f) :
    PairResult.Accurate u v (samples f) := by
  intro T h g j q k
  have ht := h.good (BallFourier.pair_digits_pos r) (BallWindow.pair_digits_le r)
  rw [realValues_eq _ _ _ _ _ _ ht.toValid, samples, dif_pos (PairResult.even h)]
  exact hf T h g j q k

/-- Every argument of the numerical evaluator is integral or rational. -/
theorem solve_correct [Fact r.Prime] (hf : Accurate u v f) :
    match solve u v f with
    | none => v ∉ Subgroup.zpowers u
    | some i => IsLeast {j : ℕ | u ^ j = v} i :=
  PairResult.solve_correct (samples_accurate hf)

end DLog.PairGramInput
