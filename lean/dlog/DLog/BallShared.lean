import DLog.BallTrace

/-!
# One common negative transform per auxiliary frequency

The scan over frequencies is outside the loop over filter pivots. A short
vector of rational accumulators keeps the numerators of the real parts.
Each nonempty pivot is still rounded independently at the end.
-/

namespace DLog.BallShared

open Finset DLog.BallPhase
open DLog.BallCRT (Query)
open DLog.BallFourier (Evaluator interpret)
open DLog.FiniteField (digit radix)

variable {p r d k : ℕ} {g h : (ZMod p)ˣ} {S : Evaluator}

/-- Compute the common factor before visiting the live filter boxes. -/
@[noinline] def step (S : Evaluator) (D : Data k d r) (p W N t : ℕ)
    (s : Vector ℚ d) : Vector ℚ d :=
  let F := AuxStream.negative p r t D.w
  Vector.ofFn fun j =>
    if digit (radix p d) (p - 1) j.val = 0 then 0 else
      s.get j + RationalInput.realProduct F (S (D.task p W N j t))

def numerators (S : Evaluator) (D : Data k d r) (p W N q : ℕ) : Vector ℚ d :=
  q.fold (fun t _ s => step S D p W N t s) (Vector.replicate d 0)

theorem get_numerators (S : Evaluator) (D : Data k d r) (W N q : ℕ)
    {j : Fin d} (hj : j ∈ active p d) :
    (numerators S D p W N q).get j =
      ∑ t ∈ range q, RationalInput.realProduct (AuxStream.negative p r t D.w)
        (S (D.task p W N j t)) := by
  have h := (mem_filter.mp hj).2
  induction q with
  | zero => simp [numerators]
  | succ q ih =>
    rw [sum_range_succ, ← ih, numerators, Nat.fold_succ]
    simp [step, h, numerators]

def residue (S : Evaluator) (Q : Query p) (r : ℕ) : ℕ :=
  let D := prepare Q r
  let q := r - 1
  let s := numerators S D p Q.W Q.N q
  (∑ j ∈ active p Q.d, (round (s.get j / (q : ℚ)) : ZMod r)).val

theorem residue_eq (S : Evaluator) : residue (p := p) S = BallFourier.residue S := by
  funext Q r
  simp only [residue, BallFourier.residue]
  apply congrArg ZMod.val
  refine sum_congr rfl fun j hj => ?_
  simp only [get_numerators _ _ _ _ _ hj, BallFourier.rounded, AuxStream.sum_eq]

def counter (g : (ZMod p)ˣ) (d : ℕ) (S : Evaluator) : BallSearch.ModCounter p :=
  BallCRT.counter g d (residue S)

def run (g h : (ZMod p)ˣ) (d : ℕ) (S : Evaluator) : ℕ × Option ℕ :=
  BallSearch.run g h (counter g d S)

def solve (g h : (ZMod p)ˣ) (d : ℕ) (S : Evaluator) : Option ℕ :=
  (run g h d S).2

theorem counter_eq (g : (ZMod p)ˣ) (d : ℕ) (S : Evaluator) :
    counter g d S = BallTrace.counter g d S := by
  rw [counter, residue_eq, BallTrace.counter]

theorem run_eq (g h : (ZMod p)ˣ) (d : ℕ) (S : Evaluator) :
    run g h d S = BallFourier.run g h d S := by
  rw [run, counter_eq]
  rfl

theorem solve_eq (g h : (ZMod p)ˣ) (d : ℕ) (S : Evaluator) :
    solve g h d S = BallFourier.solve g h d S :=
  congrArg Prod.snd (run_eq g h d S)

theorem solve_correct [Fact p.Prime] (hd : 0 < d)
    (hs : BallTrace.AccurateOn g h d (counter g d S) (interpret S)) :
    match solve g h d S with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  rw [solve_eq]
  rw [counter_eq] at hs
  exact BallTrace.solve_correct hd hs

end DLog.BallShared
