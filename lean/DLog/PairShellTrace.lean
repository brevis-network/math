import DLog.PairShellBudget
import DLog.BallWindowTrace

/-!
# Local paired lattice accuracy and costs on the adaptive trace

The precision and rank charged to a lattice event are those of its actual
rational data. Accuracy is needed only on one trajectory of the adaptive
counter. The per-event bit costs remain hypotheses about an implementation.
-/

namespace DLog.PairShellTrace

open Finset
open DLog.BallPhase (Task)
open DLog.BallWindow (Requested)
open DLog.BallWindowTrace (Visited)
open DLog.BallCRT (Query)
open DLog.PairBridge (Event QueryIndex PrimeIndex TaskIndex Live selected counter toQuery)
open DLog.PairShellNode (positive solve Close)
open DLog.PairOracle (Oracle)
open DLog.PairPrimes (dim)
open DLog.PairWork (unitCost)

variable {p r : ℕ} {g h : (ZMod p)ˣ} {Q : Query p} {T : Task} {O : Oracle}

/-- Read the exact Gram data associated with a single index of the cost model. -/
def entry (T : Task) (he : Even T.d) (i : TaskIndex T) : PairGram.Output T.d :=
  PairGramInput.output T (PairResult.pairing he) i.1.1 i.2.1 i.1.2 i.2.2.1

def Accurate (O : Oracle) (g h : (ZMod p)ˣ) : Prop :=
  ∀ T, Visited g h (dim p) (counter g (positive O)) T →
    ∀ (he : Even T.d) (i : TaskIndex T), Close O T (entry T he i) i.2.2.2

theorem accurate_of_global [Fact p.Prime] (ho : PairShellNode.Accurate O g h) :
    Accurate O g h :=
  fun T hv _ i => ho T hv.requested i.1.1 i.2.1 i.1.2 i.2.2.1 i.2.2.2

theorem task_accurate [Fact p.Prime] (ho : Accurate O g h)
    (hv : Visited g h (dim p) (counter g (positive O)) T) :
    BallFourier.Close (BallFourier.interpret (positive O)) T := by
  have hr := hv.requested
  have ht := hr.good (BallFourier.pair_digits_pos p) (BallWindow.pair_digits_le p)
  have hl := PairResult.side_le hr
  have he := PairResult.even hr
  have hx : PairShellResult.NodeAccurate (PairResult.pairing he) (PairShellNode.source O T) := by
    intro a j q k l
    rw [PairShellNode.source, dif_pos he]
    exact PairShellNode.sample_error T _ a j q k ht.toValid ht.digits_le ht.dim_le hl l
      (ho T hv he ((a, q), j, k, l))
  exact PairResult.frequency_bound ht.toValid ht.digits_le hl
    (PairShellResult.node_accurate ht.toValid ht.digits_le hl hx)

theorem fourier_accurate [Fact p.Prime] (ho : Accurate O g h) :
    BallTrace.AccurateOn g h (dim p) (counter g (positive O))
      (BallFourier.interpret (positive O)) :=
  fun Q hQ r hr j hj t ht => task_accurate ho ⟨Q, hQ, r, hr, j, hj, t, ht, rfl⟩

theorem run_eq [Fact p.Prime] (ho : Accurate O g h) :
    BallFourier.run g h (dim p) (positive O) = BallLift.run g h :=
  BallTrace.run_eq (BallFourier.pair_digits_pos p) (fourier_accurate ho)

theorem solve_correct [Fact p.Prime] (ho : Accurate O g h) :
    match solve g h O with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallTrace.solve_correct (BallFourier.pair_digits_pos p) (fourier_accurate ho)

/-! ## Local charges -/

/-- A fixed polynomial covers non-lattice operations. -/
def basic (p c : ℕ) := Nat.clog 2 p ^ c

def taskPrice (p A c v : ℕ) (T : Task) (i : TaskIndex T) : ℕ :=
  if he : Even T.d then PairShellBudget.price p A c v T (entry T he i) else 0

def primePrice (A c v : ℕ) (Q : Query p) (r : ℕ) : PrimeIndex Q r → ℕ
  | .inl _ => basic p c
  | .inr ⟨_, _, .inl _⟩ => basic p c
  | .inr ⟨j, t, .inr i⟩ => taskPrice p A c v (BallFourier.input Q r j.val t.val) i

def queryPrice (A c v : ℕ) (Q : Query p) : QueryIndex Q → ℕ
  | .inl _ => basic p c
  | .inr (_, .inl _) => basic p c
  | .inr (_, .inr ⟨i, e⟩) => primePrice A c v Q (Q.primes.get i) e

def price (g h : (ZMod p)ˣ) (S : BallFourier.Evaluator) (A c v : ℕ) : Event g h S → ℕ
  | .inl _ => basic p c
  | .inr ⟨i, e⟩ => queryPrice A c v (toQuery g ((selected g h S).get i)) e

theorem basic_le (p A c v : ℕ) [Fact p.Prime] :
    basic p c ≤ unitCost p A (c + 43 * v) (3 * v) := by
  have hp := Nat.clog_pos (by decide : 1 < 2) (Fact.out : p.Prime).one_lt
  rw [unitCost, basic]
  exact ((Nat.pow_le_pow_right hp (Nat.le_add_right c (43 * v))).trans
    (Nat.le_mul_of_pos_left _ (by positivity))).trans
      (Nat.le_mul_of_pos_right _ (by positivity))

theorem taskPrice_le [Fact p.Prime] (ht : Requested g h (dim p) T)
    (A c v : ℕ) (i : TaskIndex T) :
    taskPrice p A c v T i ≤ unitCost p A (c + 43 * v) (3 * v) := by
  rw [taskPrice, dif_pos (PairResult.even ht)]
  exact PairShellBudget.price_le ht _ _ _ _ _ _ _ _

theorem primePrice_le [Fact p.Prime] (hQ : BallCRT.Needed g h (dim p) Q) (hr : r ∈ Q.primes)
    (A c v : ℕ) (e : PrimeIndex Q r) :
    primePrice A c v Q r e ≤ unitCost p A (c + 43 * v) (3 * v) := by
  rcases e with _ | ⟨j, t, _ | i⟩
  · exact basic_le _ _ _ _
  · exact basic_le _ _ _ _
  · have ht : Requested g h (dim p) (BallFourier.input Q r j.val t.val) :=
      ⟨Q, hQ, r, hr, j.val, j.property, t.val, mem_range.mpr t.isLt, rfl⟩
    exact taskPrice_le ht A c v i

theorem needed [Fact p.Prime] {S : BallFourier.Evaluator} {z : PairTrace.Request (ZMod p)ˣ}
    (hz : z ∈ selected g h S) (hl : Live (toQuery g z)) :
    BallCRT.Needed g h (dim p) (toQuery g z) := by
  have hn : ¬ (z.rank = 0 ∨ z.radius = 0) := hl.property
  apply BallTrace.query_needed (F := counter g S)
  exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, decide_eq_true (by omega)⟩, rfl⟩

theorem queryPrice_le [Fact p.Prime] {S : BallFourier.Evaluator} {z : PairTrace.Request (ZMod p)ˣ}
    (hz : z ∈ selected g h S) (A c v : ℕ) (e : QueryIndex (toQuery g z)) :
    queryPrice A c v (toQuery g z) e ≤ unitCost p A (c + 43 * v) (3 * v) := by
  rcases e with _ | ⟨hl, _ | ⟨i, e⟩⟩
  · exact basic_le _ _ _ _
  · exact basic_le _ _ _ _
  · exact primePrice_le (needed hz hl) ((toQuery g z).primes.get_mem i) A c v e

theorem price_le [Fact p.Prime] (g h : (ZMod p)ˣ) (S : BallFourier.Evaluator)
    (A c v : ℕ) (e : Event g h S) :
    price g h S A c v e ≤ unitCost p A (c + 43 * v) (3 * v) := by
  rcases e with _ | ⟨i, e⟩
  · exact basic_le _ _ _ _
  · exact queryPrice_le ((selected g h S).get_mem i) A c v e

open Filter in
/-- Uniform over the group elements and every rational lattice evaluator.
Only the individual calls on the actual path require accurate values.
The assigned bit costs may depend on all the local indices. -/
theorem correct_and_cost (A c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (O : Oracle)
      (cost : Event g h (positive O) → ℕ),
      Accurate O g h → (∀ i, cost i ≤ price g h (positive O) A c v i) →
      ((match solve g h O with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
        ((∑ i, cost i : ℕ) : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p)) := by
  filter_upwards [PairBridge.work_eventually A (c + 43 * v) (3 * v) hε] with p hp
  intro hprime g h O cost ho hc
  let _ : Fact p.Prime := ⟨hprime⟩
  have hs := PairBridge.sum_le_work g h (positive O) A (c + 43 * v) (3 * v) cost
    (fun i => (hc i).trans (price_le _ _ _ A c v i))
  exact ⟨solve_correct ho, (Nat.cast_le.mpr hs).trans (hp g h (positive O))⟩

open Filter in
/-- The explicit event prices themselves have the claimed upper bound,
even for a counter using arbitrary lattice responses. -/
theorem price_eventually (A c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (S : BallFourier.Evaluator),
      ((∑ i, price g h S A c v i : ℕ) : ℝ) ≤
        Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p) := by
  filter_upwards [PairBridge.work_eventually A (c + 43 * v) (3 * v) hε] with p hp
  intro hprime g h S
  let _ : Fact p.Prime := ⟨hprime⟩
  have hs := PairBridge.sum_le_work g h S A (c + 43 * v) (3 * v) _
    (price_le g h S A c v)
  exact (Nat.cast_le.mpr hs).trans (hp g h S)

end DLog.PairShellTrace
