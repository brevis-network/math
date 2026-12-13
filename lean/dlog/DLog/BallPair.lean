import DLog.BallShared
import DLog.PairWork

/-!
# The shared-frequency solver and paired sample accounting

An actual subproblem uses its own lift height. The resulting prime stream
is an initial segment of the uniform table used for the paired budget.
Both schedules use the same active boxes, lengths, precision and radius.
-/

namespace DLog.BallPair

open Finset
open DLog.PairTrace (Request requests)
open DLog.PairPrimes (dim axes baseX baseY limit table)
open DLog.BallFourier (Evaluator interpret Close input)
open DLog.BallCRT (Query)

variable {p r : ℕ} {g h : (ZMod p)ˣ} {S : Evaluator}

abbrev query (g : (ZMod p)ˣ) (z : Request (ZMod p)ˣ) : Query p :=
  BallTrace.query g (dim p) z

theorem active_eq (p : ℕ) : BallPhase.active p (dim p) = PairWork.active p := by
  ext i
  exact (BallPhase.mem_active p i).trans (PairWork.active_iff i).symm

theorem exclusion_eq (g : (ZMod p)ˣ) (z : Request (ZMod p)ˣ) :
    (query g z).exclusion = PairPrimes.baseProduct g z.target z.center z.rank := by
  simp only [Query.exclusion, Query.u, Query.v, Query.W, Query.Y, query, BallTrace.query,
    PairPrimes.baseProduct, ← Fin.prod_univ_eq_prod_range]
  rfl

theorem height_le (g : (ZMod p)ˣ) {z : Request (ZMod p)ˣ} (hk : z.rank ≤ axes p) :
    (query g z).height ≤ PairLimit.height p :=
  BallLift.height_mono hk (Nat.clog 2 p) (dim p) (axes p * baseX p) (baseY p)

theorem bound_le (g : (ZMod p)ˣ) {z : Request (ZMod p)ˣ} (hk : z.rank ≤ axes p) :
    (query g z).source.bound ≤ limit p := by
  have he : (query g z).excludedBound ≤ Nat.clog 2 p * (axes p * dim p + dim p) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _)
  have hb : (query g z).budget + 1 ≤ PairPrimes.candidates p + 1 :=
    Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_right (height_le g hk) _) he) _) _
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.clog_mono_right 2 hb) _)) hb

theorem candidates_prefix (g : (ZMod p)ˣ) {z : Request (ZMod p)ˣ} (hk : z.rank ≤ axes p) :
    (query g z).candidates <+: (PairPrimes.eligible g z.target z.center z.rank).sort (· ≤ ·) := by
  let Q := query g z
  let xs := (List.range (limit p + 1)).filter Q.source.accept
  have hn : xs.Nodup := List.nodup_range.filter _
  have hs : xs.Pairwise (· ≤ ·) :=
    (List.pairwise_lt_range.filter _).imp (fun hlt => hlt.le)
  have he : xs.toFinset = PairPrimes.eligible g z.target z.center z.rank := by
    ext r
    simp only [xs, Q, List.mem_toFinset, List.mem_filter, List.mem_range, Nat.lt_succ_iff,
      PrimeStream.Source.accept, Query.source, decide_eq_true_eq, exclusion_eq,
      PairPrimes.eligible, mem_filter, Nat.mem_primesLE, Nat.prime_def_minFac, and_assoc]
  rw [← he, (List.toFinset_sort _ hn).mpr hs]
  have hp : List.range (Q.source.bound + 1) <+: List.range (limit p + 1) := by
    rw [List.prefix_iff_eq_take, List.length_range, List.take_range,
      min_eq_left (Nat.add_le_add_right (bound_le g hk) 1)]
  exact hp.filter _

/-- Varying the scanned bound and the quota cannot introduce extra moduli. -/
theorem primes_prefix (g : (ZMod p)ˣ) {z : Request (ZMod p)ˣ} (hk : z.rank ≤ axes p) :
    (query g z).primes <+: table g z.target z.center z.rank := by
  refine ((candidates_prefix g hk).take (query g z).source.quota).trans ?_
  have hm : (query g z).source.quota ≤ PairLimit.height p + 2 :=
    Nat.add_le_add_right (height_le g hk) _
  have hh := List.take_prefix (query g z).source.quota (table g z.target z.center z.rank)
  rw [PairPrimes.table, List.take_take, min_eq_left hm] at hh
  exact hh

/-! ## Shared-frequency solver at the paired dimension -/

def counter (g : (ZMod p)ˣ) (S : Evaluator) : BallSearch.ModCounter p :=
  BallShared.counter g (dim p) S

def solve (g h : (ZMod p)ˣ) (S : Evaluator) : Option ℕ := (BallSearch.run g h (counter g S)).2

theorem solve_eq (g h : (ZMod p)ˣ) (S : Evaluator) :
    solve g h S = BallFourier.solvePair g h S :=
  BallShared.solve_eq g h (dim p) S

/-- Only the nonempty pivots and the moduli reached by the shorter scan. -/
def Accurate (g h : (ZMod p)ˣ) (S : Evaluator) : Prop :=
  ∀ z ∈ requests g h (counter g S), 0 < z.rank → 0 < z.radius →
    ∀ r ∈ (query g z).primes, ∀ j ∈ PairWork.active p, ∀ t ∈ range (r - 1),
      Close (interpret S) (input (query g z) r j t)

theorem accurateOn (hs : Accurate g h S) :
    BallTrace.AccurateOn g h (dim p) (counter g S) (interpret S) := by
  intro Q hQ r hr j hj t ht
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hQ
  obtain ⟨hreq, hpos⟩ := List.mem_filter.mp hz
  obtain ⟨hk, hN⟩ := of_decide_eq_true hpos
  exact hs z hreq hk hN r hr j (by rw [← active_eq]; exact hj) t ht

theorem solve_correct [Fact p.Prime] (hs : Accurate g h S) :
    match solve g h S with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallShared.solve_correct (BallFourier.pair_digits_pos p) (accurateOn hs)

/-- The same precision and term bound as in the uniform cost model now
hold at each individual input seen by the shorter scan. -/
theorem input_bounds [Fact p.Prime] (hn : 1024 ≤ Nat.clog 2 p)
    {z : Request (ZMod p)ˣ} (hz : z ∈ requests g h (counter g S))
    (hr : r ∈ (query g z).primes) {j : Fin (dim p)} (hj : j ∈ PairWork.active p) (t : ℕ) :
    let T := input (query g z) r j t
    T.b ≤ 2 * Nat.clog 2 p ∧ Fintype.card (PairProducts.Term T.b T.L) ≤ PairWork.core p := by
  obtain ⟨hb, _, _, _, ha⟩ := PairWork.request_spec hn g h (counter g S) hz
  have hp := ha r ((primes_prefix g hb.2.1.le).subset hr)
  exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2 j hj⟩

/-! ## Number of paired sample indices on the shorter scan -/

/-- Charge every pivot's paired terms and all three interpolation indices.
The executable shortcut requires no samples when the ball is a singleton. -/
def samples (g : (ZMod p)ˣ) (z : Request (ZMod p)ˣ) : ℕ :=
  if z.rank = 0 ∨ z.radius = 0 then 0 else
    ((query g z).primes.map fun r =>
      ∑ _ ∈ range (r - 1), Fintype.card (PairWork.Sample p r z.radius)).sum

theorem samples_le (g : (ZMod p)ˣ) {z : Request (ZMod p)ˣ} (hk : z.rank ≤ axes p) :
    samples g z ≤ PairWork.query g z := by
  rw [samples]
  split
  · exact Nat.zero_le _
  · rw [PairWork.query]
    refine le_trans ?_ (Nat.le_add_left _ _)
    refine le_trans ?_ (((primes_prefix g hk).sublist.map
      (fun r => PairWork.perPrime p r z.radius)).sum_le_sum (fun _ _ => Nat.zero_le _))
    apply List.sum_le_sum
    intro r _
    rw [PairWork.perPrime]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact sum_le_sum fun _ _ => (PairWork.sample_card p r z.radius).le.trans (Nat.le_add_left _ _)

def total (g h : (ZMod p)ˣ) (S : Evaluator) : ℕ :=
  ((requests g h (counter g S)).map (samples g)).sum

theorem total_le [Fact p.Prime] (g h : (ZMod p)ˣ) (S : Evaluator) :
    total g h S ≤ PairWork.units g h (counter g S) := by
  have hn := Nat.clog_pos (by decide : 1 < 2) (Fact.out : p.Prime).one_lt
  rw [total, PairWork.units]
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact List.sum_le_sum fun z hz =>
    samples_le g ((PairTrace.requests_spec g h (counter g S) hn).2 z hz).2.1.le

/-- This bound counts scheduled sample indices. A bit-cost conclusion
for a concrete implementation still needs costs for evaluating them. -/
theorem total_bound [Fact p.Prime] (hn : 9 ≤ Nat.clog 2 p)
    (g h : (ZMod p)ˣ) (S : Evaluator) :
    total g h S ≤ (1 + 4 * axes p * baseX p + (BallShared.run g h (dim p) S).1) *
      PairWork.allowance p :=
  (total_le g h S).trans (PairWork.units_le hn g h (counter g S))

end DLog.BallPair
