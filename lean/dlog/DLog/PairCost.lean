import DLog.TableCost

/-!
# Accumulated charges for the paired algorithm

Include the preprocessing, nearest-point scans and duplication pairs, with
sizes derived from the actual rational arrays and working precision.
-/

namespace DLog.PairCost

open Matrix Finset
open BallWindow (Requested)
open PairPrimes (dim)
open PairBridge (Event QueryIndex PrimeIndex TaskIndex selected toQuery)
open PairShellTrace (entry basic)
open BallCRT (Query)

variable {p r : ℕ} {g h : (ZMod p)ˣ} {Q : Query p}

def primePrice (A c v : ℕ) (Q : Query p) (r : ℕ) : PrimeIndex Q r → ℕ
  | .inl _ => basic p c
  | .inr ⟨_, _, .inl _⟩ => basic p c
  | .inr ⟨j, t, .inr i⟩ => TableCost.price p A c v (BallFourier.input Q r j.val t.val) i

def queryPrice (A c v : ℕ) (Q : Query p) : QueryIndex Q → ℕ
  | .inl _ => basic p c
  | .inr (_, .inl _) => basic p c
  | .inr (_, .inr ⟨i, e⟩) => primePrice A c v Q (Q.primes.get i) e

def price (g h : (ZMod p)ˣ) (S : BallFourier.Evaluator) (A c v : ℕ) : Event g h S → ℕ
  | .inl _ => basic p c
  | .inr ⟨i, e⟩ => queryPrice A c v (toQuery g ((selected g h S).get i)) e

theorem primePrice_le [Fact p.Prime] (hQ : BallCRT.Needed g h (dim p) Q)
    (hr : r ∈ Q.primes) (A c v : ℕ) (e : PrimeIndex Q r) :
    primePrice A c v Q r e ≤ PairPayload.primePrice (6 + A) c (62 + 94 * v) Q r e := by
  rcases e with _ | ⟨j, t, _ | i⟩
  · exact le_rfl
  · exact le_rfl
  · have ht : Requested g h (dim p) (BallFourier.input Q r j.val t.val) :=
      ⟨Q, hQ, r, hr, j.val, j.property, t.val, mem_range.mpr t.isLt, rfl⟩
    exact TableCost.price_le ht A c v i

theorem queryPrice_le [Fact p.Prime] {S : BallFourier.Evaluator} {z : PairTrace.Request (ZMod p)ˣ}
    (hz : z ∈ selected g h S) (A c v : ℕ) (e : QueryIndex (toQuery g z)) :
    queryPrice A c v (toQuery g z) e ≤ PairPayload.queryPrice (6 + A) c (62 + 94 * v) (toQuery g z) e := by
  rcases e with _ | ⟨hl, _ | ⟨i, e⟩⟩
  · exact le_rfl
  · exact le_rfl
  · exact primePrice_le (PairShellTrace.needed hz hl) ((toQuery g z).primes.get_mem i) A c v e

theorem price_le [Fact p.Prime] (g h : (ZMod p)ˣ) (S : BallFourier.Evaluator)
    (A c v : ℕ) (e : Event g h S) :
    price g h S A c v e ≤ PairPayload.price g h S (6 + A) c (62 + 94 * v) e := by
  rcases e with _ | ⟨i, e⟩
  · exact le_rfl
  · exact queryPrice_le ((selected g h S).get_mem i) A c v e

open Filter in
/-- The sum of the concrete size-dependent event prices has the paired
asymptotic bound, independently of numerical accuracy. -/
theorem price_eventually (A c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (S : BallFourier.Evaluator),
      ((∑ i, price g h S A c v i : ℕ) : ℝ) ≤
        Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p) := by
  filter_upwards [PairPayload.price_eventually (6 + A) c (62 + 94 * v) hε] with p hp
  intro hprime g h S
  let _ : Fact p.Prime := ⟨hprime⟩
  exact (Nat.cast_le.mpr (sum_le_sum (fun i _ => price_le g h S A c v i))).trans
    (hp hprime g h S)


end DLog.PairCost
