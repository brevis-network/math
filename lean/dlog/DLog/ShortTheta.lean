import DLog.ShortThetaAccuracy
import DLog.ShortThetaCache
import DLog.AdaptiveTheta

/-!
# A small adaptive-theta, weighted Fourier and CRT computation

The true lattice evaluator computes the positive-frequency factors on a
rank-one ball of squared radius one. The four inner filter points are
enumerated explicitly. This short branch tests the lattice computation,
normalization, separate pivot rounding and streamed CRT without the full
conservative Gaussian filter expansion.
-/

namespace DLog.ShortTheta

open DLog.BallShort (signedQuery)
open DLog.BallTheta (Oracle Correct)

variable {O : Oracle}

theorem fits : signedQuery.Fits := ⟨by decide, by decide, by decide⟩

theorem prime_spec : ∀ r ∈ [3, 7, 11], r.Prime ∧ signedQuery.Valid r := by
  intro r hr
  simp [List.mem_cons] at hr
  rcases hr with rfl | rfl | rfl <;> unfold BallCRT.Query.Valid <;> decide

theorem signed_residues (ho : Correct O) :
    [3, 7, 11].map (cachedResidue O signedQuery) = [0, 6, 4] := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he (r : ℕ) (hr : r ∈ [3, 7, 11]) : cachedResidue O signedQuery r = 48 % r := by
    let _ : Fact r.Prime := ⟨(prime_spec r hr).1⟩
    rw [cachedResidue_eq, residue_eq_mod ho signedQuery fits rfl rfl (prime_spec r hr).2,
      BallShort.signed_lift]
  exact (List.map_congr_left he).trans (by decide)

/-- The three moduli have product 231, strictly above four times the
certified lift of 48. The two computations agree by exact recovery. -/
theorem signed_check (ho : Correct O) :
    signedCount O = BallShort.count signedQuery [3, 7, 11] := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [signedCount, BallShort.signed_check]
  exact count_eq ho signedQuery fits rfl rfl (by decide) prime_spec (by decide)

theorem signed_count (ho : Correct O) :
    cachedCount O signedQuery [3, 7, 11] = 2 := by
  rw [cachedCount_eq]
  exact (signed_check ho).trans BallShort.signed_count

/-- No direct count, lifted integer or supplied numerical values occur
in the executable computation. -/
def run : ZMod 5 := cachedCount AdaptiveTheta.theta signedQuery [3, 7, 11]

theorem run_eq : run = 2 := signed_count AdaptiveTheta.theta_correct

/- One nonempty filter box and four filter vectors per frequency give
72 visits. The repeated slopes reduce these to nine lattice evaluations. -/
#guard [3, 7, 11].map (fun r =>
  let b := Auxiliary.bits 5 r
  (visits signedQuery r, (keys signedQuery r).card, step b, work b)) ==
  [(8, 1, 7, 510), (24, 3, 7, 532), (40, 5, 8, 674)]
#guard run == 2

end DLog.ShortTheta
