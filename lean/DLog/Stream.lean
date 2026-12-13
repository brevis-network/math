import DLog.Direct
import DLog.PrimeStream
import DLog.ProductStream
import DLog.BallStream
import DLog.AuxStream

/-!
# The rational solver with streamed loops

No complete prime table, list of group powers, set of multidimensional
products or set of lattice points is passed to the executable algorithm.
The equalities below compare every stage with its finite-sum specification.
The separate bit and space arguments concern the implementation model
described in the manuscript.
-/

namespace DLog.Stream

open Matrix Finset Filter
open DLog.FiniteField (radix)
open DLog.DigitPhase (lengths corner)
open DLog.Auxiliary (bits)
open DLog.LatticeRecovery (stop)
open DLog.RationalGeometry (QMat QV)
open DLog.RationalInput (realProduct)

variable {n p d r : ℕ}

/-- One Gaussian product. All its leaves share the same chosen basis. -/
@[noinline] def productValue (b : ℕ) (z : Fin (d+d) → ℤ) (L : Fin (d+d) → ℕ)
    (A : QMat d) (c : QV d) {J : ℕ} (i : Box.ProductIndex (d+d) J) : ℤ × ℤ :=
  let C := Direct.changes d A (RationalProducts.width L i)
  let inp := RationalFrameSum.input b z L A c i C
  BallStream.accumulate inp.toProduct (Precision.bits b (d+d))

/-- Generate the multi-indices and product components depth first. -/
def window (b J : ℕ) (z : Fin (d+d) → ℤ) (L : Fin (d+d) → ℕ)
    (A : QMat d) (c : QV d) : ℚ × ℚ :=
  let v := ProductStream.sum b J L (productValue b z L A c)
  let denom := (2 : ℚ) ^ (110 * Precision.bits b (d+d))
  (v.1 / denom, v.2 / denom)

theorem window_eq (b J : ℕ) (z : Fin (d+d) → ℤ) (L : Fin (d+d) → ℕ)
    (A : QMat d) (c : QV d) :
    window b J z L A c = RationalFrameSum.evaluate b J z L A c
      (fun i => Direct.changes d A (RationalProducts.width L i)) := by
  simp only [window, ProductStream.sum_eq, productValue, BallStream.accumulate_eq,
    RationalFrameSum.evaluate, RationalSum.traverse, RationalSum.accumulate]

def frequency (x : AuxStream.Data r d) (p U : ℕ) (k : Fin d × Fin d) (t : ℕ) : ℚ × ℚ :=
  let B := radix p d
  let L := lengths B U (p-1) k
  let b := bits p r
  if ∀ i, 0 < L i then
    window b (stop b) (corner B U (p-1) k) L (x.matrix t) (x.vector t)
  else (0, 0)

theorem frequency_eq (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t : ℕ) :
    frequency (AuxStream.prepare g h d r) p U k t =
    Executable.frequency Direct.changes g h U r k t := by
  simp only [frequency, AuxStream.matrix_eq, AuxStream.vector_eq,
    Executable.frequency, window_eq]

/-- Scan frequencies once. The orthogonality relation is applied by
rounding the average after the last summand. -/
def rounded (x : AuxStream.Data r d) (p U : ℕ) (k : Fin d × Fin d) : ℤ :=
  let v := AuxStream.sum (r-1) fun t =>
    realProduct (AuxStream.negative p r t x.w) (frequency x p U k t)
  round (v / ((r-1 : ℕ) : ℚ))

theorem rounded_eq (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) :
    rounded (AuxStream.prepare g h d r) p U k =
    RationalInput.rounded (r-1) (RationalInput.transform (Exponentials.negativeRoot p) r)
      (Executable.frequency Direct.changes g h U r k) := by
  simp only [rounded, AuxStream.sum_eq, AuxStream.negative_eq, frequency_eq, RationalInput.rounded]

/-- Cache the logarithms of just the specified digit bases for each prime. -/
def residue (g h : (ZMod p)ˣ) (d U r : ℕ) : ℕ :=
  let x := AuxStream.prepare g h d r
  (∑ k ∈ Recover.indices p d U, (rounded x p U k : ZMod r)).val

theorem residue_eq (g h : (ZMod p)ˣ) (d : ℕ) :
    residue g h d = RationalInput.residues p
      (RationalInput.transform (Exponentials.negativeRoot p))
      (Executable.frequency Direct.changes g h (d := d)) := by
  funext U r
  simp only [residue, rounded_eq, RationalInput.residues]

/-- The digit count is chosen by integer arithmetic. All large loops are
streamed. The prime-field elements, including the modulus in their type,
are the only inputs. -/
def solve (g h : (ZMod p)ˣ) : Option ℕ :=
  let d := Cost.dimension (Nat.clog 2 p) 5
  if p = 2 then some 0 else PrimeStream.solve g h d (residue g h d)

theorem solve_eq (g h : (ZMod p)ˣ) :
    solve g h = Direct.solve g h := by
  simp only [solve, Direct.solve, Executable.solve, Executable.search,
    PrimeStream.solve_eq, residue_eq, RationalInput.solve]

theorem solve_correct [Fact p.Prime] (g h : (ZMod p)ˣ) :
    match solve g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  rw [solve_eq]
  exact Direct.solve_correct g h

/-- The same summands, frames, and search queries as in the weighted count.
No low-level cost bound is asserted for Lean or its runtime. -/
theorem main (a C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g h : (ZMod p)ˣ,
      ((match solve g h with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
        (Direct.operations g h a C : ℝ) ≤
        Real.exp ((2 * Real.sqrt 10 + ε) * Cost.naturalScale p)) := by
  filter_upwards [Direct.main a C hε] with p hp
  intro hprime g h
  rw [solve_eq]
  exact hp hprime g h

end DLog.Stream
