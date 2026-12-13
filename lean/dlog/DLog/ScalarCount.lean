import DLog.Result

/-!
# Scalar terms covered by the weighted count

For each prefix, prime and nonempty box, count the pairs in the negative
transform and the actual finite index sets of the positive rational
lattice sums. `ExactBall.card_ball_le_visits` identifies the sphere search
that pays for each retained index. Summing along the solver's bisection
queries bounds this count by `Result.operations` at fixed weights.

This gives an asymptotic bound on the number of mathematical terms.
The bit lengths and the cost of computing each term are separate issues.
-/

namespace DLog.Work

open Finset DLog.FiniteField DLog.PrimeTable DLog.DigitBoxes DLog.DigitPhase
open DLog.LatticeRecovery DLog.Budget

noncomputable section

variable {p n d r U : ℕ}

/-- Every retained point has a leaf in the search charged to this product. -/
theorem product_points_le_charge {A : Matrix (Fin d) (Fin d) ℝ} {W : Fin (d+d) → ℝ}
    (n r C : ℕ) (H : Precision.Frame A W) (c : Fin d → ℝ) (a : Fin (d+d) → ℝ)
    (f : ℂ → ℂ) :
    ((H.data c a f).points (Precision.radius (bitSize n r) (d+d))).card ≤
       productCharge n r C H c a := by
  rw [← radius_eq]
  exact (ExactBall.card_ball_le_visits (H.center c a) H.run.order.2
    (Budget.radius n d r)).trans (Nat.le_add_left ..)

/-- Bound exactly the indices of the expansion used by `Solver.frequency`. -/
theorem actual_indices_le_charge (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t C : ℕ)
    (hL : ∀ i, 0 < lengths (radix p d) U (p-1) k i) :
    let L := lengths (radix p d) U (p-1) k
    let z := corner (radix p d) U (p-1) k
    let b := Auxiliary.bits p r
    let frames := Precision.oracleFrames HKZ.exists_reduction b (stop b) L hL (realA g d r t)
    (RationalFrame.expansion b (stop b) z L
      (Auxiliary.reducedA g d (radix p d) (Auxiliary.generator r) t)
      (Auxiliary.reducedC h d (radix p d) (Auxiliary.generator r) t) frames).indices.card ≤
      frequencyCharge g h U r k t C := by
  intro L z b frames
  simp only [frequencyCharge, dif_pos hL, Precision.Expansion.indices, card_sigma]
  exact (sum_le_sum (fun i _ => product_points_le_charge (Nat.clog 2 p) r C (frames i)
      (realC h d r t) (Box.center b z L i.val) id)).trans
      (Nat.le_add_left ..)

/-- The number of indices in the actual dyadic output sum, excluding setup and search. -/
def frequencyScalars (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t : ℕ) :=
  let L := lengths (radix p d) U (p-1) k
  let z := corner (radix p d) U (p-1) k
  let b := Auxiliary.bits p r
  if hL : ∀ i, 0 < L i then
    let frames := Precision.oracleFrames HKZ.exists_reduction b (stop b) L hL (realA g d r t)
    (RationalFrame.expansion b (stop b) z L
      (Auxiliary.reducedA g d (radix p d) (Auxiliary.generator r) t)
      (Auxiliary.reducedC h d (radix p d) (Auxiliary.generator r) t) frames).indices.card
  else 0

theorem frequencyScalars_le (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t C : ℕ) :
    frequencyScalars g h U r k t ≤ frequencyCharge g h U r k t C := by
  unfold frequencyScalars
  dsimp only
  split
  · next hL => exact actual_indices_le_charge g h U r k t C hL
  · exact Nat.zero_le _

/-- The negative transform visits all pairs of indices once.
The positive transform visits each retained lattice-term index once. -/
def boxScalars (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) :=
  (r-1)^2 + ∑ t ∈ range (r-1), frequencyScalars g h U r k t

def prefixScalars (g h : (ZMod p)ˣ) (d U : ℕ) :=
  ((table g h d).map fun r => ∑ k ∈ Recover.indices p d U, boxScalars g h U r k).sum

theorem prefixScalars_le (g h : (ZMod p)ˣ) (d U C : ℕ) :
    prefixScalars g h d U ≤ prefixCharge g h d C U := by
  refine le_trans ?_ (Nat.le_add_left ..)
  apply List.sum_le_sum
  intro r _
  refine le_trans ?_ (Nat.le_add_left ..)
  exact sum_le_sum (fun k _ =>
    Nat.add_le_add_left (sum_le_sum (fun t _ => frequencyScalars_le g h U r k t C)) _)

/-- Sum over the full-prefix test and the actual sequence of midpoint queries. -/
def scalarTerms (g h : (ZMod p)ˣ) :=
  let d := Cost.dimension (Nat.clog 2 p) 5
  if p = 2 then 0 else ((logSearch g h d).1.map (prefixScalars g h d)).sum

theorem scalarTerms_le (g h : (ZMod p)ˣ) :
    scalarTerms g h ≤ Result.operations g h 0 1 := by
  unfold scalarTerms Result.operations
  dsimp only
  split
  · exact Nat.zero_le _
  · rw [charge, pow_zero, mul_one]
    exact List.sum_le_sum (fun U _ => prefixScalars_le g h _ U 1)

open Filter

/-- Uniform upper bound on finite scalar summands for sufficiently large primes. -/
theorem scalarTerms_rate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g h : (ZMod p)ˣ,
      (scalarTerms g h : ℝ) ≤ Real.exp ((2 * Real.sqrt 10 + ε) * Cost.naturalScale p) := by
  filter_upwards [Result.main 0 1 hε] with p hp
  exact fun hprime g h =>
    (Nat.cast_le.mpr (scalarTerms_le g h)).trans (hp hprime g h).2

end
end DLog.Work
