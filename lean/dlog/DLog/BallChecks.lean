import DLog.BallShort
import DLog.BallPair

/-! Small independent tests of signed phases, weighted rounding, prime
selection and both passes of the streaming CRT. -/

namespace DLog.BallChecks

open DLog.BallFourier DLog.BallReference DLog.BallPhase

private def u7 (a : ℕ) (ha : a.Coprime 7) := ZMod.unitOfCoprime a ha

/-- The ball includes -1, 0 and 1. Both pivots of the base-4 filter are live. -/
private abbrev q : BallCRT.Query 7 :=
  ⟨u7 2 (by decide), u7 4 (by decide), 1, 3, 2, -1, 1, 1⟩

#guard (q.height, q.lift, q.exclusion) == (175, 5403, 4)
#guard (q.primes.take 5, q.primes.length) == ([3, 5, 11, 13, 17], 177)
#guard ((input q 3 0 1).A 0 0, (input q 3 0 1).c 0) == (1 / 2, 1 / 2)
#guard residue direct q 3 == 0
#guard residue direct q 5 == 3
-- Compute the first two Fourier residues inside the CRT fold.
-- The remaining primes use the independently computed exact lift.
#guard q.recover (fun r => if r ≤ 5 then BallShared.residue direct q r else 5403 % r) == 6
#guard (q.count (fun r => 5403 % r)).val == 1

/-- Here both 3 and 5 are excluded by the lifted bases. -/
private abbrev q' : BallCRT.Query 7 :=
  ⟨u7 3 (by decide), u7 2 (by decide), 1, 3, 2, -2, 1, 1⟩

#guard q'.primes.take 3 == [11, 13, 17]
#guard solveBall (u7 2 (by decide)) (u7 4 (by decide)) direct == some 2
#guard BallPair.solve (u7 2 (by decide)) (u7 3 (by decide)) direct == none

-- In this test all three residues come from the shared transform.
-- The exact gap is 4 * 48 < 3 * 7 * 11.
#guard BallShort.signedQuery.primes.take 3 == [3, 7, 11]
#guard (BallShort.count BallShort.signedQuery [3, 7, 11]).val == 2

end DLog.BallChecks
