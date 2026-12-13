import DLog.BallFourier
import DLog.PairWork

/-!
# The paired search with the actual rank-dependent CRT source

A smaller ball rank decreases the prime quota and the scan limit. The
shifted exclusion product stays exactly the one for that request. The
actual prime list is therefore a prefix of the table used in the count.

The charge below allows for scanning the endpoint inclusively and for a
fresh Fourier coefficient pass at each active box. A single extra factor
of the bit length suffices for these differences in the loop counts.
-/

namespace DLog.PairBridge

open Finset Filter
open DLog.BallCRT (Query)
open DLog.PairPrimes (axes baseX baseY dim table limit)
open DLog.BallFourier (Evaluator)
open DLog.BallPhase (Task)
open DLog.PairTrace (Request)

variable {p r : ℕ} {Q : Query p}

/-- The search parameters are fixed while the rank may fall during descent. -/
structure Paired (Q : Query p) : Prop where
  axes_eq : Q.a = axes p
  base_eq : Q.B = baseX p
  digits_eq : Q.d = dim p
  rank_le : Q.k ≤ axes p

theorem paired_of_needed {g h : (ZMod p)ˣ} (ht : BallCRT.Needed g h (dim p) Q) :
    Paired Q :=
  ⟨ht.axes_eq, ht.radix_eq, ht.digits_eq, ht.dim_lt.le.trans_eq ht.axes_eq⟩

/-- The call issued by the residue counter at a particular trace position. -/
def toQuery (g : (ZMod p)ˣ) (z : Request (ZMod p)ˣ) : Query p :=
  ⟨g, z.target, axes p, baseX p, dim p, z.center, z.rank, z.radius⟩

theorem paired_toQuery (g : (ZMod p)ˣ) {z : Request (ZMod p)ˣ} (hk : z.rank ≤ axes p) :
    Paired (toQuery g z) := ⟨rfl, rfl, rfl, hk⟩

theorem height_le (hs : Paired Q) : Q.height ≤ PairLimit.height p := by
  rw [Query.height, Query.W, Query.Y, hs.axes_eq, hs.base_eq, hs.digits_eq]
  exact BallLift.height_mono hs.rank_le _ _ _ _

theorem budget_le (hs : Paired Q) : Q.budget ≤ PairPrimes.candidates p := by
  have hh := height_le hs
  rw [Query.budget, Query.excludedBound, hs.digits_eq, PairPrimes.candidates]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hh _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs.rank_le) _))) _

theorem source_le (hs : Paired Q) : Q.source.bound ≤ limit p := by
  have hb := Nat.add_le_add_right (budget_le hs) 1
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.clog_mono_right 2 hb) 1)) hb

theorem quota_le (hs : Paired Q) : Q.source.quota ≤ PairLimit.height p + 2 :=
  Nat.add_le_add_right (height_le hs) _

theorem exclusion_eq (hs : Paired Q) :
    Q.exclusion = PairPrimes.baseProduct Q.g Q.h Q.C Q.k := by
  rcases Q with ⟨g,h,a,B,d,C,k,N⟩
  rcases hs with ⟨ha,hB,hd,_⟩
  dsimp only at ha hB hd
  subst a B d
  unfold Query.exclusion PairPrimes.baseProduct
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun i _ => ?_
    rw [← Fin.prod_univ_eq_prod_range]
    rfl
  · rw [← Fin.prod_univ_eq_prod_range]
    rfl

private theorem sorted_scan (hs : Paired Q) :
    (List.range (limit p + 1)).filter Q.source.accept =
      (PairPrimes.eligible Q.g Q.h Q.C Q.k).sort (· ≤ ·) := by
  let xs := (List.range (limit p + 1)).filter Q.source.accept
  have hn : xs.Nodup := List.nodup_range.filter _
  have hsorted : xs.Pairwise (· ≤ ·) :=
    (List.pairwise_lt_range.filter _).imp (fun hlt => hlt.le)
  have he : Q.source.exclusion = PairPrimes.baseProduct Q.g Q.h Q.C Q.k :=
    exclusion_eq hs
  have hx : xs.toFinset = PairPrimes.eligible Q.g Q.h Q.C Q.k := by
    ext r
    simp only [xs, List.mem_toFinset, List.mem_filter, List.mem_range, Nat.lt_succ_iff,
      PrimeStream.Source.accept, he, decide_eq_true_eq, PairPrimes.eligible,
      mem_filter, Nat.mem_primesLE, Nat.prime_def_minFac, and_assoc]
  rw [← hx]
  exact ((List.toFinset_sort _ hn).mpr hsorted).symm

/-- The rank-dependent source generates an initial segment of exactly
the same ordered candidate list, before applying either prime quota. -/
theorem candidates_prefix (hs : Paired Q) :
    List.IsPrefix Q.candidates ((PairPrimes.eligible Q.g Q.h Q.C Q.k).sort (· ≤ ·)) := by
  rw [← sorted_scan hs]
  apply List.IsPrefix.filter
  have h := List.take_prefix (Q.source.bound + 1) (List.range (limit p + 1))
  rwa [List.take_range, min_eq_left (Nat.add_le_add_right (source_le hs) 1)] at h

theorem primes_prefix (hs : Paired Q) :
    List.IsPrefix Q.primes (table Q.g Q.h Q.C Q.k) :=
  ((candidates_prefix hs).take Q.source.quota).trans
    (List.take_prefix_take_left (quota_le hs))

theorem mem_table (hs : Paired Q) (hr : r ∈ Q.primes) :
    r ∈ table Q.g Q.h Q.C Q.k :=
  (primes_prefix hs).subset hr

theorem source_bitSize (hn : 1024 ≤ Nat.clog 2 p) (hs : Paired Q)
    (hr : r ≤ Q.source.bound) : Auxiliary.bits p r ≤ 2 * Nat.clog 2 p :=
  PairPrimes.bitSize_le_double hn (hr.trans (source_le hs))

/-! ## The tasks seen by the rational Fourier evaluator -/

def request (Q : Query p) : Request (ZMod p)ˣ := ⟨Q.C, Q.k, Q.N, Q.h⟩

theorem request_toQuery (g : (ZMod p)ˣ) (z : Request (ZMod p)ˣ) :
    request (toQuery g z) = z := rfl

theorem active_eq (p : ℕ) : BallPhase.active p (dim p) = PairWork.active p := by
  ext i
  rw [BallPhase.mem_active, PairWork.active_iff]
  rfl

/-- One evaluation at every product, damping node, phase node and shell node
of the particular task supplied to the rational evaluator. -/
def taskUnits (T : Task) : ℕ :=
  PairProducts.count T.b T.L * PairWork.repeats T.b T.d T.N

theorem taskUnits_input (Q : Query p) (r t : ℕ) (i : Fin Q.d) :
    taskUnits (BallFourier.input Q r i t) =
      PairProducts.count (PairProducts.bitSize (Nat.clog 2 p) r)
        (DigitPhase.sideLength Q.Y (p - 1) i) *
      PairWork.repeats (PairProducts.bitSize (Nat.clog 2 p) r) Q.d Q.N := rfl

theorem frequency_eq (hs : Paired Q) (r t : ℕ) :
    ∑ i ∈ BallPhase.active p Q.d, taskUnits (BallFourier.input Q r i t) =
      PairWork.frequency p r Q.N := by
  rcases Q with ⟨g,h,a,B,d,C,k,N⟩
  have hd := hs.digits_eq
  dsimp only at hd
  subst d
  change (∑ i ∈ BallPhase.active p (dim p),
    PairProducts.count (PairProducts.bitSize (Nat.clog 2 p) r) (PairWork.lengths p i) *
    PairWork.repeats (PairProducts.bitSize (Nat.clog 2 p) r) (dim p) N) = _
  rw [active_eq]
  rfl

/-- Use the rank-dependent search bound even on the cofactor rescans. -/
def scheduledPrime (Q : Query p) (r : ℕ) : ℕ :=
  1 + Q.source.bound ^ 2 + r ^ 2 +
    ∑ t ∈ range (r - 1),
      (1 + r + ∑ i ∈ BallPhase.active p Q.d, taskUnits (BallFourier.input Q r i t))

def scheduled (Q : Query p) : ℕ :=
  1 + Q.source.bound ^ 2 + (Q.primes.map (scheduledPrime Q)).sum

theorem scheduledPrime_le (hs : Paired Q) (r : ℕ) :
    scheduledPrime Q r ≤ PairWork.perPrime p r Q.N := by
  unfold scheduledPrime PairWork.perPrime
  simp_rw [frequency_eq hs]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.pow_le_pow_left (source_le hs) 2) _) _) _

theorem scheduled_le (hs : Paired Q) :
    scheduled Q ≤ PairWork.query Q.g (request Q) := by
  unfold scheduled PairWork.query
  refine Nat.add_le_add (Nat.add_le_add_left (Nat.pow_le_pow_left (source_le hs) 2) _) ?_
  let f := fun r => PairWork.perPrime p r Q.N
  have h₁ : (Q.primes.map (scheduledPrime Q)).sum ≤ (Q.primes.map f).sum :=
    List.sum_le_sum (fun r _ => scheduledPrime_le hs r)
  exact h₁.trans (((primes_prefix hs).map f).sublist.sum_le_sum (fun _ _ => Nat.zero_le _))

/-! ## Inclusive scans and the actual box-outer loop order -/

/-- A scan over candidates `0,…,bound`, allowing a full trial-divisor
pass for each candidate. The factor is uniform over the search rank. -/
def scan (Q : Query p) : ℕ := (Q.source.bound + 1) ^ 2

/-- In `BallFourier.residue` the active box is outside the frequency loop.
Charge a full negative transform pass for each box and frequency. -/
def perPrime (Q : Query p) (r : ℕ) : ℕ :=
  scan Q + r ^ 2 + ∑ i ∈ BallPhase.active p Q.d, ∑ t ∈ range (r - 1),
    (1 + r + taskUnits (BallFourier.input Q r i t))

/-- Singleton queries need just the group test. Otherwise the index set
uses the prime list of this particular CRT source. -/
def query (Q : Query p) : ℕ :=
  1 + if Q.k = 0 ∨ Q.N = 0 then 0 else scan Q + (Q.primes.map (perPrime Q)).sum

theorem scan_le (hn : 9 ≤ Nat.clog 2 p) (Q : Query p) :
    1 + scan Q ≤ Nat.clog 2 p * (1 + Q.source.bound ^ 2) := by
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) Q.source.bound
  refine le_trans ?_ (Nat.mul_le_mul_right _ hn)
  unfold scan
  nlinarith

theorem perPrime_le (hn : 9 ≤ Nat.clog 2 p) (hs : Paired Q) (r : ℕ) :
    perPrime Q r ≤ Nat.clog 2 p * scheduledPrime Q r := by
  let n := Nat.clog 2 p
  have hn' : 0 < n := by unfold n; omega
  have ha : (BallPhase.active p Q.d).card ≤ n :=
    (BallPhase.card_active p Q.d).trans (hs.digits_eq.le.trans (PairLimit.digits_bounds hn).2)
  have hscan : scan Q ≤ n * (1 + Q.source.bound ^ 2) :=
    (Nat.le_add_left _ _).trans (scan_le hn Q)
  unfold perPrime scheduledPrime
  rw [sum_comm, mul_add, mul_add (Nat.clog 2 p) (1 + Q.source.bound ^ 2), mul_sum]
  refine Nat.add_le_add (Nat.add_le_add hscan (Nat.le_mul_of_pos_left _ hn')) ?_
  refine sum_le_sum fun t _ => ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_add (Nat.clog 2 p) (1 + r)]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.le_mul_of_pos_left _ hn')

theorem query_le_scheduled (hn : 9 ≤ Nat.clog 2 p) (hs : Paired Q) :
    query Q ≤ Nat.clog 2 p * scheduled Q := by
  have hsum : (Q.primes.map (perPrime Q)).sum ≤
      Nat.clog 2 p * (Q.primes.map (scheduledPrime Q)).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun r _ => perPrime_le hn hs r
  rw [scheduled, mul_add, query]
  split
  · exact Nat.add_le_add ((Nat.le_add_right _ _).trans (scan_le hn Q)) (Nat.zero_le _)
  · rw [← add_assoc]
    exact Nat.add_le_add (scan_le hn Q) hsum

theorem query_le (hn : 9 ≤ Nat.clog 2 p) (hs : Paired Q) :
    query Q ≤ Nat.clog 2 p * PairWork.query Q.g (request Q) :=
  (query_le_scheduled hn hs).trans (Nat.mul_le_mul_left _ (scheduled_le hs))

/-! ## Sum charges along the selected search path -/

/-- This is the exact modular counter used by `BallFourier.solvePair`. -/
def counter (g : (ZMod p)ˣ) (S : Evaluator) : BallSearch.ModCounter p :=
  BallCRT.counter g (dim p) (BallFourier.residue S)

theorem counter_apply (g : (ZMod p)ˣ) (S : Evaluator) (z : Request (ZMod p)ˣ) :
    counter g S z.center z.rank z.radius z.target = BallFourier.count S (toQuery g z) := rfl

theorem run_eq (g h : (ZMod p)ˣ) (S : Evaluator) :
    BallFourier.run g h (dim p) S = BallSearch.run g h (counter g S) := rfl

def selected (g h : (ZMod p)ˣ) (S : Evaluator) : List (Request (ZMod p)ˣ) :=
  PairTrace.requests g h (counter g S)

theorem selected_spec (hn : 0 < Nat.clog 2 p) (g h : (ZMod p)ˣ) (S : Evaluator) :
    (selected g h S).length = (BallFourier.run g h (dim p) S).1 ∧
      ∀ z ∈ selected g h S, PairTrace.Bounded (Nat.clog 2 p) z :=
  PairTrace.requests_spec g h (counter g S) hn

theorem selected_prefix (hn : 0 < Nat.clog 2 p) (g h : (ZMod p)ˣ) (S : Evaluator)
    {z : Request (ZMod p)ˣ} (hz : z ∈ selected g h S) :
    List.IsPrefix (toQuery g z).primes (table g z.target z.center z.rank) :=
  primes_prefix (paired_toQuery g ((selected_spec hn g h S).2 z hz).2.1.le)

def units (g h : (ZMod p)ˣ) (S : Evaluator) : ℕ :=
  PairWork.overhead p + ((selected g h S).map fun z => query (toQuery g z)).sum

theorem units_le (hn : 9 ≤ Nat.clog 2 p) (g h : (ZMod p)ˣ) (S : Evaluator) :
    units g h S ≤ Nat.clog 2 p * PairWork.units g h (counter g S) := by
  have hp : 0 < Nat.clog 2 p := by omega
  rw [units, PairWork.units, mul_add]
  refine Nat.add_le_add (Nat.le_mul_of_pos_left _ hp) ?_
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum ?_
  intro z hz
  exact query_le hn (paired_toQuery g ((selected_spec hp g h S).2 z hz).2.1.le)

def work (g h : (ZMod p)ˣ) (S : Evaluator) (C c v : ℕ) : ℕ :=
  units g h S * PairWork.unitCost p C c v

/-- The extra polynomial factor for the coefficient passes is absorbed
in `c+1`. No bound on the signed lift other than the proved one is used. -/
theorem work_le (hn : 9 ≤ Nat.clog 2 p) (g h : (ZMod p)ˣ) (S : Evaluator) (C c v : ℕ) :
    work g h S C c v ≤ PairWork.work g h (counter g S) C (c + 1) v := by
  refine (Nat.mul_le_mul_right (PairWork.unitCost p C c v) (units_le hn g h S)).trans_eq ?_
  rw [PairWork.work, PairWork.unitCost, PairWork.unitCost, pow_succ (Nat.clog 2 p) c]
  ac_rfl

theorem work_eventually (C c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ (g h : (ZMod p)ˣ) (S : Evaluator),
      (work g h S C c v : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p) := by
  filter_upwards [Cost.bit_length_tendsto.eventually_ge_atTop 9,
    PairWork.work_eventually C (c + 1) v hε] with p hn hp
  exact fun g h S => (Nat.cast_le.mpr (work_le hn g h S C c v)).trans (hp g h (counter g S))

/-! ## Individual charge indices for the actual residue source -/

abbrev TaskIndex (T : Task) :=
  PairProducts.Term T.b T.L × Fin (PairWork.damping T.b T.d) ×
    Fin (PairWork.phase T.b T.d) × Fin (T.N + 1)

abbrev ScanIndex (Q : Query p) := Fin (Q.source.bound + 1) × Fin (Q.source.bound + 1)

abbrev PrimeIndex (Q : Query p) (r : ℕ) :=
  (ScanIndex Q ⊕ (Fin r × Fin r)) ⊕
    ((i : ↥(BallPhase.active p Q.d)) ×
      ((t : Fin (r - 1)) × ((Unit ⊕ Fin r) ⊕ TaskIndex (BallFourier.input Q r i t))))

abbrev Live (Q : Query p) := { _z : Unit // ¬ (Q.k = 0 ∨ Q.N = 0) }

abbrev QueryIndex (Q : Query p) :=
  Unit ⊕ (Live Q × (ScanIndex Q ⊕ ((i : Fin Q.primes.length) × PrimeIndex Q (Q.primes.get i))))

abbrev Event (g h : (ZMod p)ˣ) (S : Evaluator) :=
  Fin (PairWork.overhead p) ⊕ ((i : Fin (selected g h S).length) ×
    QueryIndex (toQuery g ((selected g h S).get i)))

theorem taskIndex_card (T : Task) : Fintype.card (TaskIndex T) = taskUnits T := by
  rw [Fintype.card_prod, PairProducts.card_term,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, taskUnits, PairWork.repeats, mul_assoc (PairWork.damping _ _)]

theorem scanIndex_card (Q : Query p) : Fintype.card (ScanIndex Q) = scan Q := by
  rw [Fintype.card_prod, Fintype.card_fin, scan, sq]

theorem primeIndex_card (Q : Query p) (r : ℕ) :
    Fintype.card (PrimeIndex Q r) = perPrime Q r := by
  rw [Fintype.card_sum, Fintype.card_sum, scanIndex_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_sigma, perPrime, sq,
    sum_subtype _ (p := fun i => i ∈ BallPhase.active p Q.d) (fun _ => Iff.rfl)]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
    taskIndex_card]

theorem live_card (Q : Query p) :
    Fintype.card (Live Q) = if Q.k = 0 ∨ Q.N = 0 then 0 else 1 := by
  rw [Fintype.card_subtype]
  split <;> rename_i he <;> simp [he]

private theorem sum_get {α : Type*} (xs : List α) (f : α → ℕ) :
    (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
  rw [← List.sum_ofFn, ← List.ofFn_getElem_eq_map]
  rfl

theorem queryIndex_card (Q : Query p) : Fintype.card (QueryIndex Q) = query Q := by
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, live_card, Fintype.card_sum,
    scanIndex_card, Fintype.card_sigma, query, ← sum_get]
  simp_rw [primeIndex_card]
  split <;> simp

theorem event_card (g h : (ZMod p)ˣ) (S : Evaluator) :
    Fintype.card (Event g h S) = units g h S := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, units, ← sum_get]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => queryIndex_card _)

theorem sum_le_work (g h : (ZMod p)ˣ) (S : Evaluator) (C c v : ℕ)
    (cost : Event g h S → ℕ) (hc : ∀ e, cost e ≤ PairWork.unitCost p C c v) :
    ∑ e, cost e ≤ work g h S C c v := by
  refine (sum_le_card_nsmul _ _ _ (fun e _ => hc e)).trans_eq ?_
  rw [card_univ, event_card, smul_eq_mul, work]

/-! ## Correctness and local bit costs -/

def Solves (g h : (ZMod p)ˣ) (S : Evaluator) : Prop :=
  match BallFourier.solvePair g h S with
  | none => h ∉ Subgroup.zpowers g
  | some i => IsLeast {j : ℕ | g ^ j = h} i

/-- The accuracy premise asks for the absolute error `2^(-20b)` only
on the selected primes of the bounded membership and order queries. -/
theorem correct_and_cost (C c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (S : Evaluator)
      (cost : Event g h S → ℕ),
      BallFourier.Accurate g h (dim p) (BallFourier.interpret S) →
      (∀ e, cost e ≤ PairWork.unitCost p C c v) →
      Solves g h S ∧
        ((∑ e, cost e : ℕ) : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p) := by
  filter_upwards [work_eventually C c v hε] with p hp
  intro hprime g h S cost hs hc
  let _ : Fact p.Prime := ⟨hprime⟩
  exact ⟨BallFourier.solvePair_correct hs,
    (Nat.cast_le.mpr (sum_le_work g h S C c v cost hc)).trans (hp g h S)⟩

theorem correct_and_cost_of_valid (C c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (S : Evaluator)
      (cost : Event g h S → ℕ),
      (∀ T : Task, T.Valid →
        ‖RationalInput.value (S T) - T.target‖ ≤ (1 / 2 : ℝ) ^ (20 * T.b)) →
      (∀ e, cost e ≤ PairWork.unitCost p C c v) →
      Solves g h S ∧
        ((∑ e, cost e : ℕ) : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p) := by
  filter_upwards [correct_and_cost C c v hε] with p hp
  intro hprime g h S cost hs hc
  let _ : Fact p.Prime := ⟨hprime⟩
  exact hp hprime g h S cost
    (BallFourier.accurate_of_valid (BallFourier.pair_digits_pos p) hs) hc

/-- A smaller numerical domain for proving the approximation estimate.
The dimension, radius, bit length and side lengths are those of the
paired algorithm. -/
structure PairedTask (p : ℕ) (T : Task) : Prop where
  valid : T.Valid
  rank : T.k < axes p
  digits : T.d = dim p
  radius : T.N ≤ PairWork.maxRadius p
  bits_lower : Nat.clog 2 p ≤ T.b
  bits_upper : T.b ≤ 2 * Nat.clog 2 p
  sides : ∀ i, T.L i ≤ baseY p

theorem input_paired [Fact p.Prime] (hn : 1024 ≤ Nat.clog 2 p) {g h : (ZMod p)ˣ}
    (ht : BallCRT.Needed g h (dim p) Q) (hr : r ∈ Q.primes)
    {i : Fin Q.d} (hi : i ∈ BallPhase.active p Q.d) (t : ℕ) :
    PairedTask p (BallFourier.input Q r i t) := by
  have hprime := Q.prime_spec hr
  let _ : Fact r.Prime := ⟨hprime.1⟩
  have hs := paired_of_needed ht
  have hN : Q.N ≤ PairWork.maxRadius p := by
    have := ht.radius_le
    rw [hs.axes_eq, hs.base_eq] at this
    exact this
  refine ⟨BallPhase.Data.task_valid Q (BallPhase.prepare Q r)
    (ht.fits (BallFourier.pair_digits_pos p)) ht.dim_pos ht.radius_pos hi t,
    ht.dim_lt.trans_eq ht.axes_eq, ht.digits_eq, hN,
    Nat.le_add_right (Nat.clog 2 p) (Nat.clog 2 r),
    source_bitSize hn hs hprime.2.2.2.2, ?_⟩
  intro j
  change DigitPhase.sideLength Q.Y (p - 1) i j ≤ baseY p
  have hy : Q.Y = baseY p := by rw [Query.Y, hs.digits_eq]
  obtain ⟨l,u,_,hu,he⟩ := DigitBoxes.side_interval Q.y_pos (p - 1) i j
  rw [DigitPhase.sideLength_eq, he, Nat.card_Ico]
  exact (Nat.sub_le _ _).trans (hu.trans_eq hy)

theorem correct_and_cost_of_paired (C c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (S : Evaluator)
      (cost : Event g h S → ℕ),
      (∀ T : Task, PairedTask p T →
        ‖RationalInput.value (S T) - T.target‖ ≤ (1 / 2 : ℝ) ^ (20 * T.b)) →
      (∀ e, cost e ≤ PairWork.unitCost p C c v) →
      Solves g h S ∧
        ((∑ e, cost e : ℕ) : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p) := by
  filter_upwards [Cost.bit_length_tendsto.eventually_ge_atTop 1024,
    correct_and_cost C c v hε] with p hn hp
  intro hprime g h S cost hs hc
  let _ : Fact p.Prime := ⟨hprime⟩
  refine hp hprime g h S cost ?_ hc
  intro Q ht r hr i hi t _
  exact hs _ (input_paired hn ht hr hi t)

end DLog.PairBridge
