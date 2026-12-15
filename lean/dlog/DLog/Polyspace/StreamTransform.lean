import DLog.Polyspace.FiniteTransform
import DLog.Polyspace.LeafProgram

/-!
# An executable rational positive transform

The integer coordinates, cell indices, changes of basis, phase matrices,
quadratic coefficients, modular integration and rounded dyadic output in
this file use finite arithmetic. Neither an orthogonal frame nor an integral
is an input to the program. The proof compares it with the finite sum over
the mathematical reference ball.
-/

namespace DLog.StreamTransform

open PrefixBlocks (Task FieldInput)
open MovingPoisson (Family widths directFrame)
open FiniteTransform (prec startAt sideLengths)
open IntegralError (rationals roundPair)
open DLog.DigitPhase (corner lengths)

variable {p d m : ℕ}

/-- The same basis change is used throughout a window family. -/
def termWith (T : Task d) (g : Family T.b (sideLengths T)) (C : RationalFrameSum.Change d d)
    (xs : List ℤ) (j : CellIntegral.Index (d+d)) : ℤ × ℤ :=
  (LeafProgram.leafWith T.A T.c (startAt T) g C xs j).output (prec T)

def term (T : Task d) (g : Family T.b (sideLengths T)) :=
  termWith T g (Direct.changes d T.A (widths g))

def total (T : Task d) : ℤ × ℤ :=
  LeafCount.familyScanWith T.A T.c (startAt T) (termWith T)

/-- The outer arithmetic receives a pair of dyadic rationals. -/
def transform (T : Task d) : ℚ × ℚ :=
  if ∀ i, 0 < sideLengths T i then
    roundPair (110 * prec T) (rationals (128 * prec T) (total T))
  else (0,0)

theorem term_eq (T : Task d) (hl : ∀ i, 0 < sideLengths T i)
    (i : FiniteTransform.Points T hl) :
    term T i.1 (ExactBall.coordinates _ i.2.1.val) i.2.2.val =
      (FiniteTransform.leaf T hl i).output (prec T) :=
  congrArg (fun L : IntegralError.Leaf => L.output (prec T))
    (LeafProgram.leaf_eq T.A T.c (startAt T) _ hl _ _)

theorem total_eq {T : Task d} (hT : T.Valid) (hl : ∀ i, 0 < sideLengths T i) :
    total T = IntegralError.total (prec T) Finset.univ (FiniteTransform.leaf T hl) := by
  rw [total, LeafCount.familyScanWith_eq]
  change LeafCount.familyScan T.A T.c (startAt T) (term T) = _
  rw [LeafCount.familyScan_eq T.A T.c (startAt T) hl hT.dimension.1
    (hT.dimension.1.trans hT.dimension.2)]
  exact Finset.sum_congr rfl fun i _ => term_eq T hl i

theorem transform_eq {T : Task d} (hT : T.Valid) :
    transform T = FiniteTransform.answer T := by
  have hl := FiniteTransform.lengths_pos hT
  rw [transform, if_pos hl, FiniteTransform.answer, dif_pos hl, total_eq hT hl]
  rfl

theorem refines : ContinuousSolver.Refines (transform (d := d)) := by
  intro T hT
  rw [transform_eq hT]
  exact FiniteTransform.refines T hT

theorem close {T : Task d} (hT : T.Valid) : T.Close (transform T) :=
  ContinuousSolver.refines_close refines T hT

section Arithmetic

open DLog.Auxiliary (bits)
open DLog.FiniteField (radix)
open RationalInput (realProduct)

variable {r : ℕ}

/-- Pack the actual arithmetic input of the transform using cached
auxiliary generator logarithms. -/
def packed (x : AuxStream.Data r d) (p U : ℕ) (k : Fin d × Fin d) (t : ℕ) : Task d :=
  ⟨bits p r, radix p d, U, p-1, k, x.matrix t, x.vector t⟩

theorem packed_eq (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t : ℕ) :
    packed (AuxStream.prepare g h d r) p U k t =
      ContinuousSolver.request g h U r k t := by
  simp only [packed, ContinuousSolver.request, AuxStream.matrix_eq, AuxStream.vector_eq]

/-- Share the generator and logarithm scan across positive transform rules. -/
def roundedWith (f : Task d → ℚ × ℚ) (x : AuxStream.Data r d)
    (p U : ℕ) (k : Fin d × Fin d) : ℤ :=
  let v := AuxStream.sum (r - 1) fun t =>
    realProduct (AuxStream.negative p r t x.w) (f (packed x p U k t))
  round (v / ((r-1 : ℕ) : ℚ))

theorem roundedWith_eq (f : Task d → ℚ × ℚ) (g h : (ZMod p)ˣ) (U r : ℕ)
    (k : Fin d × Fin d) :
    roundedWith f (AuxStream.prepare g h d r) p U k =
      RationalInput.rounded (r-1) (RationalInput.transform (Exponentials.negativeRoot p) r)
        (fun t => f (ContinuousSolver.request g h U r k t)) := by
  simp only [roundedWith, AuxStream.sum_eq, AuxStream.negative_eq, packed_eq, RationalInput.rounded]

def residueWith (f : Task d → ℚ × ℚ) (g h : (ZMod p)ˣ) (U r : ℕ) : ℕ :=
  let x := AuxStream.prepare g h d r
  (∑ k ∈ Recover.indices p d U, (roundedWith f x p U k : ZMod r)).val

theorem residueWith_eq (f : Task d → ℚ × ℚ) (g h : (ZMod p)ˣ) :
    residueWith f g h = RationalInput.residues p (d := d)
      (RationalInput.transform (Exponentials.negativeRoot p))
      (fun U r k t => f (ContinuousSolver.request g h U r k t)) := by
  funext U r
  simp only [residueWith, roundedWith_eq, RationalInput.residues]

/-- The original uniform-degree specialization. -/
def rounded (x : AuxStream.Data r d) (p U : ℕ) (k : Fin d × Fin d) : ℤ :=
  roundedWith transform x p U k

theorem rounded_eq (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) :
    rounded (AuxStream.prepare g h d r) p U k =
      RationalInput.rounded (r-1) (RationalInput.transform (Exponentials.negativeRoot p) r)
        (fun t => transform (ContinuousSolver.request g h U r k t)) :=
  roundedWith_eq transform g h U r k

def residue (g h : (ZMod p)ˣ) (d : ℕ) : ℕ → ℕ → ℕ :=
  residueWith (d := d) transform g h

theorem residue_eq (g h : (ZMod p)ˣ) (d : ℕ) :
    residue g h d = RationalInput.residues p (d := d)
      (RationalInput.transform (Exponentials.negativeRoot p))
      (fun U r k t => transform (ContinuousSolver.request g h U r k t)) :=
  residueWith_eq transform g h

/-- The general branch always uses the finite continuous transform,
even for small inputs. Its conservative numerical constants are large. -/
def solve (g h : (ZMod p)ˣ) : Option ℕ :=
  let k := PolynomialSpace.dim p
  if p = 2 then some 0 else PrimeStream.solve g h k (residue g h k)

theorem solve_eq (g h : (ZMod p)ˣ) (hp : p ≠ 2) :
    solve g h = ContinuousSolver.search g h (PolynomialSpace.dim p) transform := by
  simp only [solve, if_neg hp, residue_eq, ContinuousSolver.search]

theorem solve_correct [Fact p.Prime] (g h : (ZMod p)ˣ) :
    match solve g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  by_cases hp : p = 2
  · have he : solve g h = Solver.solve g h := by
      rw [solve, Solver.solve]
      simp only [if_pos hp]
    rw [he]
    exact Solver.solve_correct g h
  · have hp' : 3 ≤ p := by
      have := (Fact.out : Nat.Prime p).two_le
      omega
    rw [solve_eq g h hp]
    obtain ⟨hd, hu⟩ := Cost.dimension_bounds (LatticeRecovery.big_enough hp') 3
    exact ContinuousSolver.search_correct g h hd hu refines

theorem count_eq (g h : (ZMod p)ˣ) :
    PrimeStream.count g h (PolynomialSpace.dim p) (residue g h (PolynomialSpace.dim p)) =
      PolynomialSpace.prefixCount g h transform := by
  rw [residue_eq]
  rfl

noncomputable def operations (g h : (ZMod p)ˣ) (A a : ℕ) : ℕ :=
  PolynomialSpace.primeWork g h A a transform

theorem prime_main (A a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∀ g h : (ZMod p)ˣ,
      (match solve g h with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
      (operations g h A a : ℝ) ≤
        Real.exp ((2 * Real.sqrt 6 + ε) * Cost.naturalScale p) := by
  filter_upwards [PolynomialSpace.prime_refinement A a hε] with p hp
  intro hprime g h
  let _ : Fact p.Prime := ⟨hprime⟩
  exact ⟨solve_correct g h, (hp hprime g h transform refines).2.2⟩

end Arithmetic

end DLog.StreamTransform
