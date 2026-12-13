import DLog.PairUniform
import DLog.PairShellStream

/-!
# Charging the actual rational input of a paired theta evaluation

This module counts the rational entries of the basis, translation and
frequency by their binary digit lengths. The charge includes the numerical
precision and ambient dimension. Its trace bound is conditional on an
implementation meeting the stated per-event charges.
-/

namespace DLog.PairPayload

open Matrix Finset
open PairRows (Height Entries Coordinates)
open BallPhase (Task)
open BallWindow (Requested)
open PairPrimes (dim)
open PairShellNode (basis shift modulation factor)
open PairGramInput (output)
open PairSparse (Pairing)
open PairRational (Group Outer Item Inner)

variable {p H : ℕ} {g h : (ZMod p)ˣ} {T : Task}

/-- One sign and the two binary magnitudes. -/
def digits (q : ℚ) : ℕ :=
  1 + Nat.clog 2 (q.num.natAbs + 1) + Nat.clog 2 (q.den + 1)

theorem digits_le {q : ℚ} (hq : Height q H) : digits q ≤ 2 * H + 3 := by
  have hp := Nat.one_le_two_pow (n := H)
  have h1 : Nat.clog 2 (q.num.natAbs + 1) ≤ H + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := hq.1
    omega
  have h2 : Nat.clog 2 (q.den + 1) ≤ H + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := hq.2
    omega
  unfold digits
  omega

section Arrays

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The actual count of binary digits, without any storage padding. -/
def payload (F : Matrix ι κ ℚ) (a ξ : ι → ℚ) : ℕ :=
  ∑ i, ((∑ j, digits (F i j)) + digits (a i) + digits (ξ i))

theorem payload_le {F : Matrix ι κ ℚ} {a ξ : ι → ℚ}
    (hf : Entries F H) (ha : Coordinates a H) (hξ : Coordinates ξ H) :
    payload F a ξ ≤ Fintype.card ι * ((Fintype.card κ + 2) * (2 * H + 3)) := by
  refine le_trans (sum_le_card_nsmul _ _ ((Fintype.card κ + 2) * (2 * H + 3)) ?_) ?_
  · intro i _
    have hh := sum_le_card_nsmul univ (fun j => digits (F i j)) (2 * H + 3)
      (fun j _ => digits_le (hf i j))
    rw [card_univ, smul_eq_mul] at hh
    rw [add_mul, two_mul (2 * H + 3), ← add_assoc]
    exact Nat.add_le_add (Nat.add_le_add hh (digits_le (ha i))) (digits_le (hξ i))
  · rw [card_univ, smul_eq_mul]

end Arrays

def units (p : ℕ) (T : Task) (D : PairGram.Output T.d) (l : BallInterpolation.Index T.N) : ℕ :=
  Nat.clog 2 p + (T.k + T.d) + (T.k + (factor D).m) + 1 +
    payload (basis T D l) (shift T D) (modulation T D) + PairShellNode.bits T

private theorem rank_le [Fact p.Prime] (hr : Requested g h (dim p) T) :
    T.k + T.d ≤ Nat.clog 2 p ^ 4 := by
  have h9 := hr.bits_lower
  have hb := hr.bits_le (BallFourier.pair_digits_pos p) (BallWindow.pair_digits_le p)
  have hv := hr.good (BallFourier.pair_digits_pos p) (BallWindow.pair_digits_le p)
  have he : 20 ≤ Nat.clog 2 p ^ 3 := (by decide : 20 ≤ 9^3).trans (Nat.pow_le_pow_left h9 3)
  exact (show T.k + T.d ≤ 20 * Nat.clog 2 p by
    have := hv.dim_le; have := hv.digits_le; omega).trans
    ((Nat.mul_le_mul_right _ he).trans_eq (pow_succ _ 3).symm)

section Request

variable (P : Pairing T.d) (a : Group T) (j : Outer T) (q : Item T) (k : Inner T)
  (l : BallInterpolation.Index T.N)

local notation "D" => output T P a j q k

theorem request_payload [Fact p.Prime] (hr : Requested g h (dim p) T) :
    payload (basis T D l) (shift T D) (modulation T D) ≤ Nat.clog 2 p ^ 189 := by
  let n := Nat.clog 2 p
  have hn : 9 ≤ n := hr.bits_lower
  have h := PairRows.uniform hr P a j q k l
  have he := payload_le h.basisBits h.shiftBits h.modulationBits
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at he
  have h₁ : T.k + T.d + 2 ≤ 3 * n^4 := by
    have h' : T.k + T.d ≤ n^4 := rank_le hr
    have hp : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have h₂ : 2 * n^93 + 3 ≤ 5 * n^93 := by
    have hp : 1 ≤ n ^ 93 := Nat.one_le_pow _ _ (by omega)
    omega
  refine he.trans ((Nat.mul_le_mul h.ambient (Nat.mul_le_mul h₁ h₂)).trans ?_)
  change n^90 * (3*n^4 * (5*n^93)) ≤ n^189
  have h₃ : 15 ≤ n^2 := (by decide : 15 ≤ 9^2).trans (Nat.pow_le_pow_left hn 2)
  calc
    _ = 15 * n^187 := by ring
    _ ≤ n^2 * n^187 := Nat.mul_le_mul_right _ h₃
    _ = _ := (pow_add n 2 187).symm

theorem units_le [Fact p.Prime] (hr : Requested g h (dim p) T) :
    units p T D l ≤ Nat.clog 2 p ^ 190 * PairShellBudget.precision T D := by
  let n := Nat.clog 2 p
  let r := PairShellBudget.precision T D
  have hn : 9 ≤ n := hr.bits_lower
  have hp : 0 < n := by omega
  have hr' : 0 < r := by unfold r PairShellBudget.precision; omega
  have h₁ : n ≤ n ^ 189 := by
    have hx := Nat.pow_le_pow_right hp (by decide : 1 ≤ 189)
    rwa [pow_one] at hx
  have h₂ : T.k + T.d ≤ n ^ 189 :=
    (rank_le hr).trans (Nat.pow_le_pow_right hp (by decide : 4 ≤ 189))
  have h₃ : T.k + (factor D).m ≤ n ^ 189 :=
    (PairRows.uniform hr P a j q k l).ambient.trans
      (Nat.pow_le_pow_right hp (by decide : 90 ≤ 189))
  have h₄ : payload (basis T D l) (shift T D) (modulation T D) ≤ n^189 :=
    request_payload P a j q k l hr
  have h₅ : PairShellNode.bits T ≤ r := PairShellBudget.bits_le T D
  calc
    _ ≤ 5 * n^189 + r := by unfold units; change n + _ + _ + _ + _ + _ ≤ _; omega
    _ ≤ 5 * n^189 * r + n^189 * r :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hr') (Nat.le_mul_of_pos_left _ (by positivity))
    _ = 6 * n^189 * r := by ring
    _ ≤ n * n^189 * r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by rw [← pow_succ']

/-- An exponential in rank and a polynomial in the actual rational input,
numerical precision and field size. -/
def charge (p A c v : ℕ) (T : Task) (Y : PairGram.Output T.d)
    (l : BallInterpolation.Index T.N) : ℕ :=
  2^(A * (T.k + T.d)) * Nat.clog 2 p ^ c * units p T Y l ^ v

theorem charge_le [Fact p.Prime] (hr : Requested g h (dim p) T) (A c v : ℕ) :
    charge p A c v T D l ≤ PairShellBudget.price p A (c + 190 * v) v T D := by
  rw [charge, PairShellBudget.price]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (units_le P a j q k l hr) v)).trans_eq ?_
  rw [mul_pow, pow_add, pow_mul (Nat.clog 2 p) 190 v]
  simp only [mul_assoc]

end Request

section Trace

open PairBridge (Event QueryIndex PrimeIndex TaskIndex selected toQuery)
open PairShellTrace (entry basic)
open BallCRT (Query)

variable {r : ℕ} {Q : Query p}

def taskPrice (p A c v : ℕ) (T : Task) (i : TaskIndex T) : ℕ :=
  if he : Even T.d then charge p A c v T (entry T he i) i.2.2.2 else 0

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

private theorem basic_le [Fact p.Prime] (c v : ℕ) :
    basic p c ≤ basic p (c + 190 * v) :=
  Nat.pow_le_pow_right (Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt)
    (Nat.le_add_right _ _)

theorem taskPrice_le [Fact p.Prime] (ht : Requested g h (dim p) T)
    (A c v : ℕ) (i : TaskIndex T) :
    taskPrice p A c v T i ≤ PairShellTrace.taskPrice p A (c + 190 * v) v T i := by
  rw [taskPrice, PairShellTrace.taskPrice, dif_pos (PairResult.even ht), dif_pos (PairResult.even ht)]
  exact charge_le _ _ _ _ _ _ ht A c v

theorem primePrice_le [Fact p.Prime] (hQ : BallCRT.Needed g h (dim p) Q)
    (hr : r ∈ Q.primes) (A c v : ℕ) (e : PrimeIndex Q r) :
    primePrice A c v Q r e ≤ PairShellTrace.primePrice A (c + 190 * v) v Q r e := by
  rcases e with _ | ⟨j, t, _ | i⟩
  · exact basic_le c v
  · exact basic_le c v
  · have ht : Requested g h (dim p) (BallFourier.input Q r j.val t.val) :=
      ⟨Q, hQ, r, hr, j.val, j.property, t.val, mem_range.mpr t.isLt, rfl⟩
    exact taskPrice_le ht A c v i

theorem queryPrice_le [Fact p.Prime] {S : BallFourier.Evaluator} {z : PairTrace.Request (ZMod p)ˣ}
    (hz : z ∈ selected g h S) (A c v : ℕ) (e : QueryIndex (toQuery g z)) :
    queryPrice A c v (toQuery g z) e ≤ PairShellTrace.queryPrice A (c + 190 * v) v (toQuery g z) e := by
  rcases e with _ | ⟨hl, _ | ⟨i, e⟩⟩
  · exact basic_le c v
  · exact basic_le c v
  · exact primePrice_le (PairShellTrace.needed hz hl) ((toQuery g z).primes.get_mem i) A c v e

theorem price_le [Fact p.Prime] (g h : (ZMod p)ˣ) (S : BallFourier.Evaluator)
    (A c v : ℕ) (e : Event g h S) :
    price g h S A c v e ≤ PairShellTrace.price g h S A (c + 190 * v) v e := by
  rcases e with _ | ⟨i, e⟩
  · exact basic_le c v
  · exact queryPrice_le ((selected g h S).get_mem i) A c v e

open Filter in
/-- The sum of the concrete size-dependent event prices has the paired
asymptotic bound, independently of numerical accuracy. -/
theorem price_eventually (A c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (S : BallFourier.Evaluator),
      ((∑ i, price g h S A c v i : ℕ) : ℝ) ≤
        Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p) := by
  filter_upwards [PairShellTrace.price_eventually A (c + 190 * v) v hε] with p hp
  intro hprime g h S
  let _ : Fact p.Prime := ⟨hprime⟩
  exact (Nat.cast_le.mpr (sum_le_sum (fun i _ => price_le g h S A c v i))).trans
    (hp hprime g h S)

open Filter in
/-- Correctness and a total charge bound for the streamed implementation.
Accuracy and the cost allowance concern only events on its actual trace. -/
theorem correct_and_cost (A c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (O : PairOracle.Oracle)
      (cost : Event g h (PairShellStream.positive O) → ℕ),
      PairShellTrace.Accurate O g h →
      (∀ i, cost i ≤ price g h (PairShellStream.positive O) A c v i) →
      ((match PairShellStream.solve g h O with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
        ((∑ i, cost i : ℕ) : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p)) := by
  filter_upwards [PairShellStream.correct_and_cost A (c + 190 * v) v hε] with p hp
  intro hprime g h O cost ho hc
  let _ : Fact p.Prime := ⟨hprime⟩
  exact hp hprime g h O cost ho fun i => (hc i).trans (price_le _ _ _ A c v i)

end Trace

end DLog.PairPayload
