import DLog.PairRational
import DLog.PairRules

/-!
# Streaming the rational evaluator for the paired filters

A caller supplies only the numerical values of the real quadratic sums.
Every axis sign, rational midpoint coefficient, change of quadrature level,
and interpolation weight is computed here or in the imported arithmetic.
The large products over axes and over paired nodes are traversed by a
recursive coordinate scan. The tables used in the proof give a finite
sum specification independent of the traversal.
-/

namespace DLog.PairStream

open Finset
open DLog.BallPhase (Task)
open DLog.PairRational (Scalar Group Item Outer Inner quantize phase damping embed value_embed)
open DLog.RationalInput (value)
open DLog.Exponentials (mul)
open DLog.PairProducts (Axis Node retained cutoff lam QuadIndex)
open DLog.PairSparse (Pairing)
open DLog.PairRules (TaskWindows)

variable {n b d j L : ℕ}

/-- Sum a dependent Cartesian product without building its full list. -/
def scan : (n : ℕ) → (A : Fin n → Type) → ((i : Fin n) → Fintype (A i)) →
    (((i : Fin n) → A i) → Scalar) → Scalar
  | 0, _, _, f => f (fun i => Fin.elim0 i)
  | n+1, A, inst, f =>
    letI : Fintype (A 0) := inst 0
    ∑ a : A 0, scan n (fun i => A i.succ) (fun i => inst i.succ)
      (fun v => f (Fin.cons a v))

theorem scan_eq (A : Fin n → Type) [inst : (i : Fin n) → Fintype (A i)]
    (f : ((i : Fin n) → A i) → Scalar) :
    scan n A inst f = ∑ v, f v := by
  induction n with
  | zero =>
    rw [scan]
    symm
    exact Fintype.sum_unique _ |>.trans (congrArg f (Subsingleton.elim _ _))
  | succ n ih =>
    rw [scan]
    have hs := Fintype.sum_equiv (Fin.consEquiv A)
      (fun v => f (Fin.cons v.1 v.2)) f (fun _ => rfl)
    rw [← hs, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => ih (fun i => A i.succ) (fun v => f (Fin.cons a v))

def axisSign : Axis b L → ℚ
  | none => 1
  | some (upper, _) => if upper then -1 else 1

def sign {T : Task} (g : Group T) : Scalar :=
  embed (∏ i, axisSign (g i))

def coefficient (q : QuadIndex b d) : Scalar :=
  PairRational.product (fun i => (0, -PairModes.amplitude (q.2 i))) (List.finRange (d/2))

theorem coefficient_eq (q : QuadIndex b d) :
    value (coefficient q) = PairModes.scalar q.2 := by
  have he : (List.finRange (d/2)).toFinset = univ := by ext i; simp
  rw [coefficient, PairRational.value_product,
    ← List.prod_toFinset _ (List.nodup_finRange _), he, PairModes.scalar]
  refine prod_congr rfl fun i _ => ?_
  rw [PairModes.coeff, div_eq_mul_inv, Complex.inv_I]
  apply Complex.ext <;> simp [value]

abbrev Samples (T : Task) := Group T → Outer T → Item T → Inner T → Scalar

def nodes (b d : ℕ) (f : QuadIndex b d → Scalar) :=
  ∑ k : ↥(retained b d),
    scan (d/2) (fun i => Node (k.val i)) (fun _ => inferInstance) fun v => f ⟨k,v⟩

theorem nodes_eq (f : QuadIndex b d → Scalar) :
    nodes b d f = ∑ q, f q := by
  rw [nodes, Fintype.sum_sigma]
  exact sum_congr rfl fun k _ => scan_eq _ _

variable {T : Task}

/-- This table expresses the numerical specification. In the streamed
program below the two large Cartesian sums are generated as needed. -/
def table (Y : Samples T) : PairRational.Table T where
  sign := sign
  terms _ _ := univ
  coeff _ _ := coefficient
  sample := Y

def term (Y : Samples T) (g : Group T) (a : Outer T) (q : Item T) : Scalar :=
  quantize (30 * cutoff T.b T.d)
    (mul (coefficient q) (mul (PairRational.Table.factor T) (phase (Y g a q))))

def node (Y : Samples T) (g : Group T) (a : Outer T) : Scalar :=
  nodes T.b T.d (term Y g a)

def contribution (Y : Samples T) (g : Group T) : Scalar :=
  quantize (100 * lam T.b T.d) (mul (sign g) (damping (node Y g)))

def estimate (Y : Samples T) : Scalar :=
  quantize (24 * T.b + 2)
    (scan T.d (fun i => Axis T.b (T.L i)) (fun _ => inferInstance) (contribution Y))

theorem node_eq (Y : Samples T) (g : Group T) (a : Outer T) :
    node Y g a = (table Y).node g a := by
  rw [node, nodes_eq]
  rfl

theorem contribution_eq (Y : Samples T) (g : Group T) :
    contribution Y g = (table Y).contribution g := by
  rw [contribution, show node Y g = (table Y).node g from funext (node_eq Y g)]
  rfl

theorem estimate_eq (Y : Samples T) : estimate Y = (table Y).estimate := by
  rw [estimate, scan_eq, PairRational.Table.estimate]
  exact congrArg _ (sum_congr rfl fun g _ => contribution_eq Y g)

noncomputable def samples (Y : Samples T) : PairRules.TaskSamples T :=
  fun g j q k => value (Y g j q k)

theorem represents (Y : Samples T) (p : Pairing T.d) (W : TaskWindows T)
    (hσ : ∀ g, value (sign (T := T) g) = (W g).sign) :
    (table Y).Represents (PairRules.taskData T p W (samples Y)) where
  sign := hσ
  terms _ _ := rfl
  coeff _ _ q _ := coefficient_eq q
  sample _ _ _ _ _ := rfl

/-- The real-node values are the only input approximations. Both complex
extrapolations in this statement have been replaced by rational arithmetic. -/
theorem bound (Y : Samples T) (p : Pairing T.d) (W : TaskWindows T)
    (ht : T.Valid) (hd : T.d ≤ T.b)
    (hw : ∀ g i, 0 < (W g).width i ∧ (W g).width i ≤ AnalyticSums.side T.b T.d)
    (hσ : ∀ g, value (sign (T := T) g) = (W g).sign)
    (hs : ∀ g, ‖(W g).sign‖ ≤ 1)
    (hbox : ‖T.target - PairCombine.exactWindows (IntegerBall.ball T.k T.N)
      (PairCombine.character T) univ W‖ ≤ Precision.eps (26 * T.b))
    (he : ∀ g j q k, ‖PairRules.realValues T p W g j q k - value (Y g j q k)‖ ≤
      Precision.eps (384 * cutoff T.b T.d)) :
    ‖value (estimate Y) - T.target‖ ≤ (1 / 2 : ℝ) ^ (20 * T.b) := by
  rw [estimate_eq]
  exact (table Y).close ht (represents Y p W hσ) (PairRules.conditions p W ht hd hw hs hbox he)

abbrev Source := (T : Task) → Samples T

def positive (Y : Source) : BallFourier.Evaluator := fun T => estimate (Y T)

def solve {p : ℕ} (g h : (ZMod p)ˣ) (Y : Source) := BallFourier.solvePair g h (positive Y)

-- Mixed radices 1, 2 and 3 give exactly six leaves.
#guard scan 3 (fun i => Fin (i.val+1)) (fun _ => inferInstance) (fun _ => (1,-1)) == (6,-6)
#guard axisSign (b := 4) (L := 2) none == 1

end DLog.PairStream
