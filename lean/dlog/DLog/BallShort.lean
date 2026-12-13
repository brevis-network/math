import DLog.BallReference
import DLog.BallShared

/-!
# Short, independently certified CRT examples

For a small regression test the exact lift can certify the gap with far
fewer primes than the uniform height quota. Every selected residue is still
computed by signed rational phases and the shared weighted inversion.
-/

namespace DLog.BallShort

open Finset DLog.BallCRT

variable {p : ℕ}

/-- An explicit, independently certified modulus list for a small test. -/
def count (Q : Query p) (rs : List ℕ) : ZMod p :=
  ((p - 1 : ℕ) : ZMod p)⁻¹ *
    (CRT.stream rs id (BallShared.residue BallReference.direct Q)
      (Recover.scale rs.length) p : ZMod p)

theorem count_eq [Fact p.Prime] (Q : Query p) (hf : Q.Fits) {rs : List ℕ}
    (hn : rs.Nodup) (hv : ∀ r ∈ rs, r.Prime ∧ Q.Valid r)
    (hgap : 4 * Q.lift < ∏ r ∈ rs.toFinset, r) :
    count Q rs = (BallSearch.count Q.g Q.B Q.C Q.k Q.N Q.h : ZMod p) := by
  have hc : Set.Pairwise (↑rs.toFinset : Set ℕ) Nat.Coprime :=
    fun _ hi _ hj hne => (Nat.coprime_primes
      (hv _ (List.mem_toFinset.mp hi)).1 (hv _ (List.mem_toFinset.mp hj)).1).mpr hne
  have hb (r : ℕ) (hr : r ∈ rs) :
      BallShared.residue BallReference.direct Q r ≡ Q.lift [MOD r] := by
    have : Fact r.Prime := ⟨(hv r hr).1⟩
    rw [BallShared.residue_eq]
    exact BallFourier.residue_modEq Q hf (hv r hr).2 (BallReference.direct_local Q hf)
  have hp : 0 < Recover.scale rs.length := by unfold Recover.scale; positivity
  have hprec : 8 * rs.length ≤ Recover.scale rs.length := Nat.le_pow_clog (by decide) _
  rw [count, CRT.stream_eq_mod (r := id) p hn hc hgap hb hp hprec, ZMod.natCast_mod, Query.lift]
  exact BallLift.lift_normalized Q.g Q.h Q.C hf.digits hf.radius

/-- At the three points -1, 0 and 1 the lifted exponents are 0, 1 and 2.
The order-two base therefore has two matching points. -/
abbrev signedQuery : Query 5 :=
  ⟨ZMod.unitOfCoprime 4 (by decide), 1, 1, 1, 3, 1, 1, 1⟩

theorem signed_check :
    count signedQuery [3, 7, 11] =
      (BallSearch.count signedQuery.g signedQuery.B signedQuery.C 1 1 signedQuery.h : ZMod 5) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine count_eq signedQuery ⟨by decide, by decide, ?_⟩ (by decide) ?_ ?_
  · decide
  · intro r hr
    simp [List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl <;> unfold Query.Valid <;> decide
  · decide

theorem signed_lift : signedQuery.lift = 48 := by decide

/-- The kernel proves the answer by replaying the reduction and checking
only the tiny integer ball on the right of `signed_check`. -/
theorem signed_count : count signedQuery [3, 7, 11] = 2 := by
  rw [signed_check]
  decide

end DLog.BallShort
