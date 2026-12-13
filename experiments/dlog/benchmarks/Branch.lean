import PairedPrimeField

/-! The radix threshold used by the version 1 paired solver. These are equations
about the actual Lean entry, independent of the Python experiments. -/

namespace BenchBranch

open DLog

theorem small (n : ℕ) (hn : n < 58) : BallSearch.ballBase n = 1 := by
  have hp := BallSearch.axes_pos n
  have hlt : n-2 < 7 * BallSearch.axes n := by
    by_cases h : BallSearch.axes n ≤ 7
    · have hsq := BallSearch.axes_lower n
      rw [sq] at hsq
      have hm := Nat.mul_le_mul_right (BallSearch.axes n) h
      omega
    · omega
  have hdiv := (Nat.div_lt_iff_lt_mul hp).mpr hlt
  have hzero : BallSearch.baseBits n = 0 := by unfold BallSearch.baseBits; omega
  rw [BallSearch.ballBase, hzero, pow_zero]

theorem threshold (n : ℕ) : 2 ≤ BallSearch.ballBase n ↔ 58 ≤ n := by
  constructor
  · intro h
    by_contra! hn
    rw [small n hn] at h
    omega
  · exact BallSearch.ballBase_ge_two

theorem direct {p : ℕ} (g h : (ZMod p)ˣ) (hn : Nat.clog 2 p < 58) :
    FastPair.solve g h = FiniteField.solve p (FiniteField.prefixCount g h) := by
  rw [← FastPair.run_answer, FastPair.run, BallFourier.run, BallCRT.run]
  simp [BallSearch.run, small _ hn]

theorem natural_input {p g h : ℕ} (hg : g.Coprime p) (hh : h.Coprime p)
    (hn : Nat.clog 2 p < 58) :
    PairedPrimeFieldAnswer.solve p g h = FiniteField.solve p (FiniteField.prefixCount
      (ZMod.unitOfCoprime g hg) (ZMod.unitOfCoprime h hh)) := by
  rw [PairedPrimeFieldAnswer.solve, dif_pos hg, dif_pos hh]
  exact direct _ _ hn

end BenchBranch

#print axioms BenchBranch.threshold
#print axioms BenchBranch.direct
#print axioms BenchBranch.natural_input
