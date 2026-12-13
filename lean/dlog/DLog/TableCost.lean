import DLog.ParityCost
import DLog.SquareRequest

/-!
# Table sizes and the number of distance comparisons

For a square query count the actual signed-list scans in preprocessing
and the closest-point queries, and the numbers of pairs in the base and
recurrence layers. The bound is uniform in an input scale x, which later
includes the ambient rational input and requested precision.
-/

namespace DLog.TableCost

open SquareBits (Query)
open PairRows (Entries Coordinates)
open AdaptiveBits (actual)
open ParityCost (gridBits queryBits buildBits scans)
open DuplicationTable (Site Edge)

variable {d x a b i j : ℕ}

private theorem aSum (hx : 9 ≤ x) (ha : a ≤ x ^ i) (hb : b ≤ x ^ j) :
    a + b ≤ x ^ (max i j + 1) := by
  have hp : 0 < x := by omega
  have hu := ha.trans (Nat.pow_le_pow_right hp (le_max_left i j))
  have hv := hb.trans (Nat.pow_le_pow_right hp (le_max_right i j))
  rw [pow_succ]
  exact (Nat.add_le_add hu hv).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega))

private theorem aProd (ha : a ≤ x ^ i) (hb : b ≤ x ^ j) :
    a * b ≤ x ^ (i+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

private theorem digit_heights (hx : 9 ≤ x) (hd : d ≤ x) (hb : b ≤ x ^ 32) :
    buildBits d b ≤ x ^ 59 ∧ queryBits d b ≤ x ^ 40 := by
  have hD : d ≤ x ^ 1 := by simpa using hd
  have h1 : 1 ≤ x ^ 0 := by simp
  have h3 : 3 ≤ x ^ 1 := by rw [pow_one]; omega
  have h4 : 4 ≤ x ^ 1 := by rw [pow_one]; omega
  have hden : ParityCost.denBits d b ≤ x ^ 36 :=
    aSum hx (aProd (aProd (aSum hx hb h1) hD) hD) (aProd hb hD)
  have hg : gridBits d b ≤ x ^ 37 := aSum hx hden hb
  have hq : queryBits d b ≤ x ^ 40 := aSum hx (aSum hx hD (aSum hx (aSum hx hD h1) hg)) h1
  let e := gridBits d b + d
  have he : e ≤ x ^ 38 := aSum hx hg hD
  have hm : ParityHeight.gramBits d e ≤ x ^ 41 := aProd hD (aSum hx (aSum hx he he) h1)
  have ht : PairRows.detBits d (ParityHeight.gramBits d e) ≤ x ^ 46 :=
    aProd (aSum hx (aSum hx hD (aProd (aProd hm hD) hD)) hm) hD
  have hu : ParityHeight.dualBits d e ≤ x ^ 50 :=
    aProd hD (aSum hx (aSum hx he (aProd h4 ht)) h1)
  have hc : ParityHeight.columnBits d e ≤ x ^ 55 :=
    aSum hx (aSum hx he (aProd hD (aSum hx (aSum hx hu hm) h1))) h1
  have hp : ParityHeight.poly d e ≤ x ^ 58 :=
    aSum hx (aProd (aProd hc hD) hD) hc
  exact ⟨aSum hx hp (aProd h3 hD), hq⟩

def requests (q : Query d) :=
  ParityBuild.queryCount (ParityTable.family (ClosestShell.basis q.B 0))

def ties (q : Query d) :=
  let L := ParityTable.prepare q.B
  ∑ x : Site d, (ClosestShell.table q.B q.c L x).card

def pairs (q : Query d) := Fintype.card (Edge d (actual q).J)

def trials (d : ℕ) := Fintype.card (Site d) * 2 ^ d

theorem trials_eq (d : ℕ) : trials d = 2 * 4 ^ d := by
  rw [trials, DuplicationTable.site_count, mul_assoc, ← mul_pow]
  rfl

theorem ties_le (q : Query d) : ties q ≤ trials d := by
  unfold ties trials
  dsimp only
  refine le_trans (Finset.sum_le_card_nsmul _ _ (2 ^ d) (fun x _ =>
    ClosestShell.table_card_le ..)) ?_
  rw [Finset.card_univ, smul_eq_mul]

theorem pairs_eq (q : Query d) : pairs q = (actual q).J * trials d := by
  rw [pairs, DuplicationTable.edge_count, trials_eq, pow_succ', pow_mul]
  rfl

/-- Count the preparation queries, list scans, parity trials, initial phases,
and all weighted pairs. One extra unit allows fixed preparation and output. -/
def count (q : Query d) :=
  1 + requests q + scans q.B q.c + trials d + ties q + pairs q

/-- Numerical input, square basis, translation, frequency and working precision. -/
def size (q : Query d) (x : ℕ) :=
  x + PairPayload.payload q.B q.c q.ν + ((actual q).p + d + 4)

theorem scan_bound (hx : 9 ≤ x) (hd : d ≤ x) {q : Query d}
    (hf : q.B.det ≠ 0) (hb : Entries q.B (x ^ 32)) (hc : Coordinates q.c (x ^ 32)) :
    scans q.B q.c ≤ (64 : ℕ) ^ d * x ^ 61 := by
  obtain ⟨h₁, h₂⟩ := digit_heights hx hd (le_refl (x ^ 32))
  have h₃ := h₂.trans (Nat.pow_le_pow_right (by omega : 0 < x) (by decide : 40 ≤ 59))
  refine (ParityCost.scans_le hf hb hc).trans ?_
  calc
    _ ≤ 6 * 64 ^ d * x ^ 59 + 4 * 64 ^ d * x ^ 59 := by gcongr <;> decide
    _ = 64 ^ d * (10 * x ^ 59) := by ring
    _ ≤ _ := by
      rw [show 61 = 2 + 59 by decide, pow_add x]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        ((by decide : 10 ≤ 9 ^ 2).trans (Nat.pow_le_pow_left hx 2)))

theorem count_bound (hx : 9 ≤ x) (hd : d ≤ x) {q : Query d}
    (hf : q.B.det ≠ 0) (hb : Entries q.B (x ^ 32)) (hc : Coordinates q.c (x ^ 32))
    (hj : (actual q).J ≤ x ^ 47) :
    count q ≤ 2 ^ (6 * d) * x ^ 62 := by
  let C := 64 ^ d * x ^ 61
  have xp : 0 < x := by omega
  have h1 : 1 ≤ C := Nat.one_le_iff_ne_zero.mpr (by unfold C; positivity)
  have hu : 3 ≤ x ^ 61 := (show 3 ≤ x from by omega).trans
    (Nat.le_self_pow (by decide) _)
  have hr : requests q ≤ C := (ParityBuild.queryCount_le_exp _).trans (by
    rw [mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hu)
  have hs : scans q.B q.c ≤ C := scan_bound hx hd hf hb hc
  have ht : trials d ≤ C := by
    rw [trials_eq, mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) ((by decide : 2 ≤ 3).trans hu)
  have hi := (ties_le q).trans ht
  have hp : pairs q ≤ C := by
    rw [pairs_eq, trials_eq, mul_comm 2, mul_left_comm, ← mul_assoc]
    have h2 : (actual q).J * 2 ≤ x ^ 61 := by
      refine (aProd hj (show 2 ≤ x ^ 1 by rw [pow_one]; omega)).trans ?_
      exact Nat.pow_le_pow_right xp (by decide)
    rw [mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) h2
  have he : count q ≤ C * 6 := by unfold count; omega
  rw [pow_mul, pow_succ x 61, ← mul_assoc]
  exact he.trans (Nat.mul_le_mul_left _ (by omega))

theorem size_bound (hx : 9 ≤ x) {q : Query d}
    (hr : PairPayload.payload q.B q.c q.ν ≤ x ^ 37)
    (hp : (actual q).p + d + 4 ≤ x ^ 93) : size q x ≤ x ^ 94 :=
  aSum hx (aSum hx (show x ≤ x ^ 1 by simp) hr) hp

open BallPhase (Task)
open PairPrimes (dim)
open PairBridge (TaskIndex)
open PairShellTrace (entry)
open PairPayload (units)
open PairShellNode (shift modulation bits)

variable {p : ℕ} {g h : (ZMod p)ˣ} {T : Task}

/-- The actual square query for a live lattice event. -/
def task (T : Task) (he : Even T.d) (e : TaskIndex T) : Query (T.k + T.d) :=
  let D := entry T he e
  SquareBits.query (PairRows.columns T D e.2.2.2) (shift T D) (modulation T D) (bits T)

theorem local_bounds [Fact p.Prime] (hr : BallWindow.Requested g h (dim p) T)
    (he : Even T.d) (e : TaskIndex T) :
    let q := task T he e
    let x := units p T (entry T he e) e.2.2.2
    count q ≤ 2 ^ (6 * (T.k + T.d)) * x ^ 62 ∧ size q x ≤ x ^ 94 := by
  have h := SquareRequest.event hr he e
  obtain ⟨hn,hd,_⟩ := SquareRequest.units_bounds p T (entry T he e) e.2.2.2
  have hx := hr.bits_lower.trans hn
  exact ⟨count_bound hx hd h.det h.basis h.shift h.depth, size_bound hx h.payload h.phase⟩

def price (p A c v : ℕ) (T : Task) (e : TaskIndex T) : ℕ :=
  if he : Even T.d then
    let q := task T he e
    let x := units p T (entry T he e) e.2.2.2
    count q * (2 ^ (A * (T.k + T.d)) * Nat.clog 2 p ^ c * size q x ^ v)
  else 0

private theorem price_aux (x D size count n A c v : ℕ)
    (hn : count ≤ 2 ^ (6 * D) * x ^ 62) (hs : size ≤ x ^ 94) :
    count * (2 ^ (A * D) * n ^ c * size ^ v) ≤
      2 ^ ((6 + A) * D) * n ^ c * x ^ (62 + 94 * v) := by
  refine (Nat.mul_le_mul hn (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs v))).trans_eq ?_
  rw [add_mul 6 A, pow_add 2, pow_add x, pow_mul x 94 v]
  ac_rfl

theorem price_le [Fact p.Prime] (hr : BallWindow.Requested g h (dim p) T)
    (A c v : ℕ) (e : TaskIndex T) :
    price p A c v T e ≤ PairPayload.taskPrice p (6 + A) c (62 + 94 * v) T e := by
  have he := PairResult.even hr
  rw [price, PairPayload.taskPrice, dif_pos he, dif_pos he, PairPayload.charge]
  obtain ⟨hn,hs⟩ := local_bounds hr he e
  exact price_aux _ _ _ _ _ _ _ _ hn hs

end DLog.TableCost
