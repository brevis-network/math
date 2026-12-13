import DLog.PairCombine
import DLog.PairBridge
import DLog.PairWeights
import DLog.BallInterpolation

/-!
# Rational arithmetic for the two common extrapolations

An input table supplies the signs, the rational complex quadrature
coefficients, and the rational complex samples at real nodes. The program
computes both extrapolations, the inverse power of pi and the three levels
of dyadic rounding. All comparisons with functions on the complex plane
occur in the proofs. The table and finite sums specify the arithmetic.
They are not a space bound on Lean's representation of finite index sets.
-/

namespace DLog.PairRational

open Finset
open DLog.BallPhase (Task)
open DLog.CauchyInterpolation (interp grid weight)
open DLog.Exponentials (mul value_mul)
open DLog.RationalInput (value)
open DLog.PairCombine (DampingIndex PhaseIndex TaskData inversePiApprox)
open DLog.PairProducts (GroupIndex QuadIndex lam cutoff)

abbrev Scalar := ℚ × ℚ

variable {ι : Type*} {d m ℓ b L C : ℕ}

def embed (q : ℚ) : Scalar := (q, 0)

theorem value_embed (q : ℚ) : value (embed q) = (q : ℂ) := by
  apply Complex.ext <;> simp [value, embed]

theorem value_sub (x y : Scalar) : value (x - y) = value x - value y := by
  apply Complex.ext <;> simp [value]

theorem value_sum (s : Finset ι) (f : ι → Scalar) :
    value (∑ i ∈ s, f i) = ∑ i ∈ s, value (f i) := by
  apply Complex.ext <;> simp [value, Prod.fst_sum, Prod.snd_sum, Complex.re_sum, Complex.im_sum]

def quantize (t : ℕ) (z : Scalar) : Scalar :=
  (BallInterpolation.dyadic t z.1, BallInterpolation.dyadic t z.2)

theorem value_quantize (t : ℕ) (z : Scalar) :
    value (quantize t z) = Precision.rounded t (value z) := by
  have hf (q : ℚ) :
      (BallInterpolation.dyadic t q : ℝ) = (Precision.numerator t (q : ℝ) : ℝ) / 2 ^ t := by
    unfold Precision.numerator BallInterpolation.dyadic
    rw [← Rat.floor_cast (α := ℝ) (q * 2 ^ t)]
    push_cast
    rfl
  have pair (a b : ℝ) : (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  unfold value
  rw [pair, Precision.rounded, Precision.decode]
  simp only [quantize, hf]

/-- Multiplying on rational pairs avoids any call to complex division. -/
def product (f : ι → Scalar) : List ι → Scalar
  | [] => embed 1
  | i :: is => mul (f i) (product f is)

theorem value_product (f : ι → Scalar) (xs : List ι) :
    value (product f xs) = (xs.map (fun i => value (f i))).prod := by
  induction xs with
  | nil => simp [product, value_embed]
  | cons i is ih => simp only [product, value_mul, ih, List.map_cons, List.prod_cons]

def basis (x : Fin (ℓ+1) → ℚ) (j : Fin (ℓ+1)) (z : Scalar) : Scalar :=
  product (fun i => mul (z - embed (x i)) (embed ((x j - x i)⁻¹))) (PairWeights.others j)

theorem value_basis (x : Fin (ℓ+1) → ℚ) (j : Fin (ℓ+1)) (z : Scalar) :
    value (basis x j z) = weight (fun i => (x i : ℂ)) j (value z) := by
  have hd : (PairWeights.others j).Nodup := (List.nodup_finRange _).filter _
  have he : (PairWeights.others j).toFinset = univ.erase j := by
    ext i
    simp [PairWeights.others]
  rw [basis, value_product, ← List.prod_toFinset _ hd, he,
    CauchyInterpolation.weight_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  simp only [value_mul, value_sub, value_embed, Rat.cast_inv, Rat.cast_sub, div_eq_mul_inv]

def nodes (ℓ : ℕ) (a w : ℚ) (j : Fin (ℓ+1)) : ℚ :=
  a + w / ℓ * j.val

theorem nodes_eq (ℓ : ℕ) (a w : ℚ) :
    (fun j => (nodes ℓ a w j : ℂ)) = grid ℓ (a : ℝ) (w : ℝ) := by
  funext j
  simp [nodes, grid, CauchyInterpolation.realNodes]

def evaluate (a w : ℚ) (z : Scalar) (f : Fin (ℓ+1) → Scalar) : Scalar :=
  ∑ i, mul (basis (nodes ℓ a w) i z) (f i)

theorem value_evaluate (a w : ℚ) (z : Scalar) (f : Fin (ℓ+1) → Scalar) :
    value (evaluate a w z f) =
      interp (grid ℓ (a : ℝ) (w : ℝ)) (fun i => value (f i)) (value z) := by
  rw [evaluate, value_sum, CauchyInterpolation.interp_eq_sum]
  exact sum_congr rfl fun i _ => by rw [value_mul, value_basis, nodes_eq]

def phase (f : PhaseIndex C → Scalar) : Scalar := evaluate 0 (1/4) (0,1) f
def damping (f : DampingIndex L → Scalar) : Scalar := evaluate 2 (1/64) (0,0) f

theorem value_phase (f : PhaseIndex C → Scalar) :
    value (phase f) = PairCombine.extrapolate (fun i => value (f i)) := by
  have hi : value (0,1) = Complex.I := by apply Complex.ext <;> simp [value]
  rw [phase, value_evaluate, hi, PairCombine.extrapolate]
  norm_num

theorem value_damping (f : DampingIndex L → Scalar) :
    value (damping f) = interp (grid (8192*L) 2 (1/64)) (fun j => value (f j)) 0 := by
  have hz : value (0,0) = 0 := by apply Complex.ext <;> simp [value]
  rw [damping, value_evaluate, hz]
  norm_num

abbrev Group (T : Task) := GroupIndex T.b T.L
abbrev Item (T : Task) := QuadIndex T.b T.d
abbrev Outer (T : Task) := DampingIndex (lam T.b T.d)
abbrev Inner (T : Task) := PhaseIndex (cutoff T.b T.d)

/-- The windows and real forms specify the meaning of these numerical
data. The arithmetic uses only signs, weights and real-node samples. -/
structure Table (T : Task) where
  sign : Group T → Scalar
  terms : Group T → Outer T → Finset (Item T)
  coeff : Group T → Outer T → Item T → Scalar
  sample : Group T → Outer T → Item T → Inner T → Scalar

namespace Table

variable {T : Task} (R : Table T)

def factor (T : Task) : Scalar :=
  embed (inversePiApprox (T.d/2) (30 * cutoff T.b T.d))

def node (g : Group T) (j : Outer T) : Scalar :=
  ∑ i ∈ R.terms g j, quantize (30 * cutoff T.b T.d)
    (mul (R.coeff g j i) (mul (factor T) (phase (R.sample g j i))))

def contribution (g : Group T) : Scalar :=
  quantize (100 * lam T.b T.d) (mul (R.sign g) (damping (R.node g)))

def estimate : Scalar :=
  quantize (24 * T.b + 2) (∑ g, R.contribution g)

/-- Agreement is needed only at the indices that are actually used. -/
structure Represents (D : TaskData T) : Prop where
  sign : ∀ g, value (R.sign g) = (D.windows g).sign
  terms : ∀ g j, R.terms g j = (D.rules g j).terms
  coeff : ∀ g j, ∀ i ∈ (D.rules g j).terms, value (R.coeff g j i) = (D.rules g j).weight i
  sample : ∀ g j, ∀ i ∈ (D.rules g j).terms, ∀ k,
    value (R.sample g j i k) = D.samples g j i k


variable {D : TaskData T}

theorem value_node (h : R.Represents D) (g : Group T) (j : Outer T) :
    value (R.node g j) = PairCombine.estimateNode (D.rules g j)
      (value (factor T)) (D.samples g j) := by
  rw [node, value_sum, h.terms, PairCombine.estimateNode, PairCombine.accumulate]
  refine sum_congr rfl fun i hi => ?_
  have hs : (fun k => value (R.sample g j i k)) = D.samples g j i :=
    funext (h.sample g j i hi)
  rw [value_quantize, value_mul, h.coeff g j i hi, value_mul, value_phase, hs]

theorem value_contribution (h : R.Represents D) (g : Group T) :
    value (R.contribution g) = PairCombine.roundedWindow (D.windows g)
      (D.rules g) (value (factor T)) (D.samples g) := by
  rw [contribution, value_quantize, value_mul, h.sign g, value_damping,
    PairCombine.roundedWindow, PairCombine.estimateWindow]
  simp only [R.value_node h]

theorem value_estimate (h : R.Represents D) :
    value R.estimate = D.estimate := by
  rw [estimate, value_quantize, value_sum, PairCombine.TaskData.estimate,
    PairCombine.frequency, PairCombine.combine]
  simp only [R.value_contribution h, factor, value_embed]

theorem close (ht : T.Valid) (h : R.Represents D) (hd : D.Conditions) :
    ‖value R.estimate - T.target‖ ≤ (1 / 2 : ℝ) ^ (20 * T.b) := by
  rw [R.value_estimate h]
  exact D.error ht hd

end Table

/-- A supplier of finite rational data. The storage strategy and the
accuracy of its real-node evaluator are separate from this definition. -/
abbrev Source := (T : Task) → Table T

def positive (R : Source) : BallFourier.Evaluator := fun T => (R T).estimate

def solve {p : ℕ} (g h : (ZMod p)ˣ) (R : Source) : Option ℕ :=
  BallFourier.solvePair g h (positive R)

def Certified (p : ℕ) (R : Source) : Prop :=
  ∀ T : Task, PairBridge.PairedTask p T →
    ∃ D : TaskData T, (R T).Represents D ∧ D.Conditions

theorem positive_bound {p : ℕ} {R : Source} (hR : Certified p R)
    (T : Task) (hT : PairBridge.PairedTask p T) :
    ‖value (positive R T) - T.target‖ ≤ (1 / 2 : ℝ) ^ (20 * T.b) := by
  obtain ⟨D,hr,hd⟩ := hR T hT
  exact (R T).close hT.valid hr hd

open Filter in
theorem correct_and_cost (a c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (R : Source)
      (cost : PairBridge.Event g h (positive R) → ℕ),
      Certified p R → (∀ e, cost e ≤ PairWork.unitCost p a c v) →
      ((match solve g h R with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
        ((∑ e, cost e : ℕ) : ℝ) ≤
          Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p)) := by
  filter_upwards [PairBridge.correct_and_cost_of_paired a c v hε] with p hp
  exact fun prime g h R cost hR hcost =>
    hp prime g h (positive R) cost (positive_bound hR) hcost

-- Small exact comparisons using both target points.
#guard evaluate 0 (1/4) (0,1) (ℓ := 1) (fun j => (j.val, 0)) == (0,4)
#guard evaluate 2 (1/64) (0,0) (ℓ := 1) (fun j => (0, j.val)) == (0,-128)
#guard quantize 3 ((1/3, -1/3) : Scalar) == (1/4, -3/8)

end DLog.PairRational
