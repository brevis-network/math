import DLog.SquarePower

/-!
# The adaptive square parameters at a paired query

The scale in this module is the original size charged to this very
query, including the rational payload and the numerical precision.
-/

namespace DLog.SquareRequest

open Matrix
open BallPhase (Task)
open BallWindow (Requested)
open PairPrimes (dim)
open PairSparse (Pairing)
open PairRational (Group Outer Item Inner)
open PairGramInput (output)
open PairShellNode (basis shift modulation bits)
open PairPayload (units payload)

variable {p : ℕ} {g h : (ZMod p)ˣ} {T : Task}

theorem units_bounds (p : ℕ) (T : Task) (D : PairGram.Output T.d)
    (l : BallInterpolation.Index T.N) :
    let x := units p T D l
    Nat.clog 2 p ≤ x ∧ T.k + T.d ≤ x ∧
    payload (basis T D l) (shift T D) (modulation T D) ≤ x ∧ bits T ≤ x := by
  unfold units
  dsimp only
  omega

/-- Uniform fixed powers of precisely the size used by the trace charges. -/
theorem uniform [Fact p.Prime] (hr : Requested g h (dim p) T)
    (P : Pairing T.d) (a : Group T) (j : Outer T) (q : Item T) (k : Inner T)
    (l : BallInterpolation.Index T.N) :
    let D := output T P a j q k
    SquarePower.Uniform (PairRows.columns T D l) (shift T D) (modulation T D)
      (bits T) (units p T D l) := by
  intro D
  obtain ⟨hn, hd, hp, ht⟩ := units_bounds p T D l
  have hv := hr.good (BallFourier.pair_digits_pos p) (BallWindow.pair_digits_le p)
  exact SquarePower.block_uniform (PairShellNode.basis_injective T P a j q k hv.toValid l)
    (shift T D) (modulation T D) (bits T) (hr.bits_lower.trans hn) hd hp ht

/-- Apply the same statement to the index of one event, without decoding
its quadrature labels at the call site. -/
theorem event [Fact p.Prime] (hr : Requested g h (dim p) T)
    (he : Even T.d) (i : PairBridge.TaskIndex T) :
    let D := PairShellTrace.entry T he i
    let l := i.2.2.2
    SquarePower.Uniform (PairRows.columns T D l) (shift T D) (modulation T D)
      (bits T) (units p T D l) :=
  uniform hr (PairResult.pairing he) i.1.1 i.2.1 i.1.2 i.2.2.1 i.2.2.2

end DLog.SquareRequest
