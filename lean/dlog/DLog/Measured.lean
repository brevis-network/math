import DLog.SplitCost

/-!
# Prime-field discrete logarithms with internal reduction charges

Instrument every retained Gaussian product with the Kannan recursion,
the confirmation pass, and the final shifted-ball traversal. The signed
sum has the same value as the streamed computation. The instrumentation
is for the analysis only. It does not determine the answer.
-/

namespace DLog.Measured

open Matrix Finset Filter
open DLog.FiniteField (radix)
open DLog.Auxiliary (generator reducedA reducedC bits)
open DLog.DigitPhase (lengths corner)
open DLog.LatticeRecovery (stop)
open DLog.ExactReduction (proposal)
open DLog.RationalGeometry (QMat QV)

variable {p d J : ℕ}

/-- The signed numerator, the preparation work and the shifted-ball tree. -/
def product (b : ℕ) (z : Fin (d+d) → ℤ) (L : Fin (d+d) → ℕ)
    (A : QMat d) (c : QV d) (i : Box.ProductIndex (d+d) J) : (ℤ × ℤ) × ℕ :=
  let H := changes d A (RationalProducts.width L i)
  let P := (RationalFrameSum.input b z L A c i H.1).toProduct
  let v := ProgramWork.measuredProduct P (Precision.bits b (d+d))
  (v.1, 1 + H.2 + v.2)

theorem product_spec (b : ℕ) (z : Fin (d+d) → ℤ) (L : Fin (d+d) → ℕ)
    (A : QMat d) (c : QV d) (i : Box.ProductIndex (d+d) J) :
    (product b z L A c i).1 = Stream.productValue b z L A c i ∧
    (product b z L A c i).2 ≤ ProgramWork.productCharge proposal b 64 z L A c i := by
  simp only [product, changes_eq, Stream.productValue, Direct.changes_eq, BallStream.accumulate_eq,
    ProgramWork.measuredProduct_eq, ProgramWork.productCharge]
  exact ⟨trivial, Nat.add_le_add_right (Nat.add_le_add_left (changes_le _ _) _) _⟩

/-- This counter uses ordinary finite sums. The evaluator uses ProductStream. -/
def window (b J : ℕ) (z : Fin (d+d) → ℤ) (L : Fin (d+d) → ℕ)
    (A : QMat d) (c : QV d) : (ℚ × ℚ) × ℕ :=
  let v := ∑ i ∈ RationalProducts.products b J L, product b z L A c i
  let denom := (2 : ℚ) ^ (110 * Precision.bits b (d+d))
  ((v.1.1 / denom, v.1.2 / denom), 1 + v.2)

theorem window_spec (b J : ℕ) (z : Fin (d+d) → ℤ) (L : Fin (d+d) → ℕ)
    (A : QMat d) (c : QV d) :
    (window b J z L A c).1 = Stream.window b J z L A c ∧
    (window b J z L A c).2 ≤ 1 + ∑ i ∈ RationalProducts.products b J L,
      ProgramWork.productCharge proposal b 64 z L A c i := by
  have he (i : Box.ProductIndex (d+d) J) :
      (product b z L A c i).1 = Stream.productValue b z L A c i :=
    (product_spec b z L A c i).1
  constructor
  · simp only [window, Stream.window, ProductStream.sum_eq, Prod.fst_sum, he]
  · simp only [window, Prod.snd_sum]
    exact Nat.add_le_add_left (sum_le_sum fun i _ => (product_spec _ _ _ _ _ i).2) _

def frequency (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t : ℕ) : (ℚ × ℚ) × ℕ :=
  let B := radix p d
  let b := bits p r
  let L := lengths B U (p-1) k
  if ∀ i, 0 < L i then
    let w := generator r
    window b (stop b) (corner B U (p-1) k) L (reducedA g d B w t) (reducedC h d B w t)
  else ((0,0),0)

theorem frequency_spec (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t : ℕ) :
    (frequency g h U r k t).1 = Stream.frequency (AuxStream.prepare g h d r) p U k t ∧
    (frequency g h U r k t).2 ≤ ProgramWork.frequencyCharge proposal g h U r k t 64 := by
  simp only [frequency, Stream.frequency, AuxStream.matrix_eq, AuxStream.vector_eq,
    ProgramWork.frequencyCharge]
  split
  · exact window_spec _ _ _ _ _ _
  · exact ⟨rfl, le_rfl⟩

def boxCharge (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) : ℕ :=
  (r-1)^2 + ∑ t ∈ range (r-1), (frequency g h U r k t).2

def primeCharge (g h : (ZMod p)ˣ) (d U r : ℕ) : ℕ :=
  Budget.scanLimit (Nat.clog 2 p) d ^ 2 + r^2 +
    ∑ k ∈ Recover.indices p d U, boxCharge g h U r k

def prefixCharge (g h : (ZMod p)ˣ) (d U : ℕ) : ℕ :=
  1 + Budget.scanLimit (Nat.clog 2 p) d ^ 2 +
    ((PrimeTable.table g h d).map fun r => primeCharge g h d U r).sum

/-- Record the bisection queries using the streamed prime and residue functions. -/
def queries (g h : (ZMod p)ˣ) (d : ℕ) : List ℕ × Option ℕ :=
  Budget.solveLog p (PrimeStream.count g h d (Stream.residue g h d))

theorem queries_eq (g h : (ZMod p)ˣ) (d : ℕ) :
    queries g h d = ProgramWork.logSearch proposal g h d := by
  unfold queries ProgramWork.logSearch
  congr 1
  funext U
  rw [PrimeStream.count_eq, Stream.residue_eq, Direct.changes_eq]

theorem queries_answer (g h : (ZMod p)ˣ) (hp : p ≠ 2) :
    (queries g h (Cost.dimension (Nat.clog 2 p) 5)).2 = Stream.solve g h := by
  rw [Stream.solve, if_neg hp, queries]
  exact (Budget.solveLog_spec _ _).2

def operations (g h : (ZMod p)ˣ) (a : ℕ) : ℕ :=
  let d := Cost.dimension (Nat.clog 2 p) 5
  if p = 2 then 1 else
    ((queries g h d).1.map (prefixCharge g h d)).sum * (Nat.clog 2 p)^a

private theorem map_le {f g : ℕ → ℕ} (L : List ℕ) (h : ∀ j, f j ≤ g j) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact le_rfl
  | cons j L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h j) ih

theorem operations_le (g h : (ZMod p)ˣ) (a : ℕ) :
    operations g h a ≤ Direct.operations g h a 64 := by
  simp only [operations, queries_eq, Direct.operations, ProgramWork.operations, ProgramWork.charge]
  split
  · exact le_rfl
  apply Nat.mul_le_mul_right
  refine map_le _ fun U => ?_
  unfold prefixCharge ProgramWork.prefixCharge
  refine Nat.add_le_add_left (map_le _ fun r => ?_) _
  unfold primeCharge ProgramWork.primeCharge
  refine Nat.add_le_add_left (sum_le_sum fun k _ => ?_) _
  unfold boxCharge ProgramWork.boxCharge
  exact Nat.add_le_add_left (sum_le_sum fun t _ => (frequency_spec _ _ _ _ _ _).2) _

/-- The reduction nodes are counted internally. Only the common
polynomial weight remains a free parameter. -/
theorem main (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g h : (ZMod p)ˣ,
      ((match Stream.solve g h with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
        (operations g h a : ℝ) ≤
        Real.exp ((2 * Real.sqrt 10 + ε) * Cost.naturalScale p)) := by
  filter_upwards [Stream.main a 64 hε] with p hp
  intro hprime g h
  obtain ⟨hsol, hcount⟩ := hp hprime g h
  exact ⟨hsol, (Nat.cast_le.mpr (operations_le g h a)).trans hcount⟩

end DLog.Measured
