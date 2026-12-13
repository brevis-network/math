import DLog.BallWindowTrace

/-!
# Indexed charges for the ordinary ball-window algorithm

An index includes the position in the adaptive query trace, the selected
auxiliary prime, active box, frequency, node and retained product. Scan
grids allow for trial division and generator search. The number of indices
is proved without a running-time premise. Conversion to bit operations
requires a cost allowance at each index, including lattice evaluation.
-/

namespace DLog.BallWindowWork

open Finset Filter
open DLog.BallWindow (Slot Requested)
open DLog.BallWindowTrace (Visited positive)
open DLog.BallPhase (active Task)
open DLog.BallCRT (Query Needed)
open DLog.BallSearch (axes ballBase ModCounter)
open DLog.BallTrace (queries)
open DLog.BallLimit (height)
open DLog.Cost (naturalScale)

variable {p r : ℕ} {g h : (ZMod p)ˣ} {F : ModCounter p} {Q : Query p} {T : Task}

abbrev dim (p : ℕ) := BallLimit.digits (Nat.clog 2 p)
def core (p : ℕ) := BallLimit.products (Nat.clog 2 p) (2 ^ 24) 1
def outer (p : ℕ) := 2 ^ (18 * axes (Nat.clog 2 p))
def overhead (p : ℕ) :=
  1 + 4 * axes (Nat.clog 2 p) * ballBase (Nat.clog 2 p) + BallLimit.calls p

abbrev Grid (m : ℕ) := Fin m × Fin m

/-- The negative transform is charged again in every active box. -/
abbrev Row (Q : Query p) (r : ℕ) (j : Fin Q.d) (t : Fin (r - 1)) :=
  (Unit ⊕ Fin r) ⊕ Slot (BallFourier.input Q r j t.val)

abbrev PrimeEvent (Q : Query p) (r : ℕ) :=
  ((Unit ⊕ Grid Q.source.bound) ⊕ Grid r) ⊕
    ((j : ↥(active p Q.d)) × (t : Fin (r - 1)) × Row Q r j.val t)

abbrev QueryEvent (Q : Query p) :=
  (Unit ⊕ Grid Q.source.bound) ⊕
    ((i : Fin Q.primes.length) × PrimeEvent Q (Q.primes.get i))

/-- List positions distinguish repeated evaluations of the same query. -/
abbrev Event (g h : (ZMod p)ˣ) (F : ModCounter p) :=
  Fin (overhead p) ⊕
    ((i : Fin (queries g h (dim p) F).length) × QueryEvent ((queries g h (dim p) F).get i))

private theorem sigma_card_le {α : Type} [Fintype α] {β : α → Type} [∀ i, Fintype (β i)]
    {m n : ℕ} (ha : Fintype.card α ≤ m) (hb : ∀ i, Fintype.card (β i) ≤ n) :
    Fintype.card ((i : α) × β i) ≤ m * n := by
  rw [Fintype.card_sigma]
  refine (sum_le_card_nsmul _ _ _ (fun i _ => hb i)).trans ?_
  rw [card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ ha

private theorem grid_card (m : ℕ) : Fintype.card (Grid m) = m ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, sq]

theorem height_pos (p : ℕ) : 0 < height p := by
  unfold height BallLift.uniformHeight BallLift.height
  dsimp only
  omega

theorem query_height_le (hQ : Needed g h (dim p) Q) : Q.height ≤ height p := by
  have hm := BallLift.height_mono hQ.dim_lt.le (Nat.clog 2 p) Q.d Q.W Q.Y
  unfold BallCRT.Query.W BallCRT.Query.Y at hm
  rw [hQ.digits_eq, hQ.axes_eq, hQ.radix_eq] at hm
  unfold BallCRT.Query.height BallCRT.Query.W BallCRT.Query.Y
  rw [hQ.digits_eq, hQ.axes_eq, hQ.radix_eq]
  exact hm

theorem scan_le [Fact p.Prime] (hn : 9 ≤ Nat.clog 2 p) (hQ : Needed g h (dim p) Q) :
    Q.source.bound ≤ Nat.clog 2 p ^ 4 * height p := by
  let n := Nat.clog 2 p
  have hn' : 9 ≤ n := hn
  have hl : Nat.clog 2 Q.height ≤ 6 * n + 3 :=
    Nat.clog_le_of_le_pow (BallWindow.height_le hQ (BallFourier.ball_digits_pos p)
      (BallWindow.ball_digits_le p))
  refine (Q.bound_le hQ.width_pos).trans (Nat.mul_le_mul ?_ (query_height_le hQ))
  calc
    28 * (Nat.clog 2 Q.height + 4) ≤ 9 ^ 3 * n := by omega
    _ ≤ n ^ 3 * n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn' _)
    _ = n ^ 4 := (pow_succ _ _).symm

theorem row_le [Fact p.Prime] (hQ : Needed g h (dim p) Q) (hr : r ∈ Q.primes)
    (j : ↥(active p Q.d)) (t : Fin (r - 1)) :
    Fintype.card (Row Q r j.val t) ≤ 1 + r + outer p * core p := by
  have ht : Requested g h (dim p) (BallFourier.input Q r j.val t.val) :=
    ⟨Q, hQ, r, hr, j.val, j.property, t.val, mem_range.mpr t.isLt, rfl⟩
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  exact Nat.add_le_add_left (ht.slots_le.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide : 4 ≤ 18))))) _

private theorem prime_arithmetic {n E H P B r : ℕ} (hn : 9 ≤ n) (he : 0 < E)
    (hh : 0 < H) (hB : B ≤ n ^ 4 * H) (hr : r ≤ B) :
    1 + B ^ 2 + r ^ 2 + n * (r * (1 + r + E * P)) ≤
      E * n ^ 10 * (H ^ 2 + H * P) := by
  let U := E * n ^ 8 * (H ^ 2 + H * P)
  have hu : 0 < U := by unfold U; positivity
  have hb : B ^ 2 ≤ U := by
    refine (Nat.pow_le_pow_left hB 2).trans ?_
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ he) (Nat.le_add_right _ _)
  have hr2 := (Nat.pow_le_pow_left hr 2).trans hb
  have hr1 := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans hr2
  have hf : r * (E * P) ≤ U := by
    calc
      _ ≤ n ^ 4 * H * (E * P) := Nat.mul_le_mul_right _ (hr.trans hB)
      _ = E * n ^ 4 * (H * P) := by ring
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))) (Nat.le_add_left _ _)
  have hc : r * (1 + r + E * P) ≤ 3 * U := by
    rw [mul_add, mul_add, mul_one, ← sq]
    omega
  calc
    _ ≤ 3 * U + n * (3 * U) := Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hc)
    _ = (3 + n * 3) * U := by ring
    _ ≤ n ^ 2 * U := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by unfold U; ring

theorem prime_le [Fact p.Prime] (hn : 9 ≤ Nat.clog 2 p)
    (hQ : Needed g h (dim p) Q) (hr : r ∈ Q.primes) :
    Fintype.card (PrimeEvent Q r) ≤
      outer p * Nat.clog 2 p ^ 10 * (height p ^ 2 + height p * core p) := by
  have hr' : r ≤ Q.source.bound := (Q.prime_spec hr).2.2.2.2
  have ha : Fintype.card ↥(active p Q.d) ≤ Nat.clog 2 p := by
    rw [Fintype.card_coe]
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_fin, hQ.digits_eq]
    exact min_le_left _ _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
    grid_card, grid_card]
  refine le_trans (Nat.add_le_add_left (sigma_card_le ha (fun j => sigma_card_le (m := r)
    (by rw [Fintype.card_fin]; exact Nat.sub_le r 1) (row_le hQ hr j))) _) ?_
  exact prime_arithmetic (E := outer p) hn (by unfold outer; positivity) (height_pos p) (scan_le hn hQ) hr'

/-- Only the height-squared term is multiplied by the product count. -/
def allowance (p : ℕ) :=
  outer p * Nat.clog 2 p ^ 12 * (height p ^ 3 + height p ^ 2 * core p)

private theorem query_arithmetic {n E H P B L : ℕ} (hn : 9 ≤ n) (he : 0 < E)
    (hh : 0 < H) (hB : B ≤ n ^ 4 * H) (hl : L ≤ H + 2) :
    1 + B ^ 2 + L * (E * n ^ 10 * (H ^ 2 + H * P)) ≤
      E * n ^ 12 * (H ^ 3 + H ^ 2 * P) := by
  let U := E * n ^ 11 * (H ^ 3 + H ^ 2 * P)
  have hu : 0 < U := by unfold U; positivity
  have hb : B ^ 2 ≤ U := by
    refine (Nat.pow_le_pow_left hB 2).trans ?_
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 4 * 2 ≤ 11)).trans
        (Nat.le_mul_of_pos_left _ he))
      ((Nat.pow_le_pow_right hh (by decide : 2 ≤ 3)).trans (Nat.le_add_right _ _))
  have hs : L * (E * n ^ 10 * (H ^ 2 + H * P)) ≤ U := by
    refine (Nat.mul_le_mul_right _ (show L ≤ n * H by nlinarith)).trans_eq ?_
    unfold U
    ring
  calc
    _ ≤ 3 * U := by omega
    _ ≤ n * U := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by unfold U; ring

theorem query_le [Fact p.Prime] (hn : 9 ≤ Nat.clog 2 p) (hQ : Needed g h (dim p) Q) :
    Fintype.card (QueryEvent Q) ≤ allowance p := by
  have hl : Fintype.card (Fin Q.primes.length) ≤ Q.primes.length := (Fintype.card_fin _).le
  have hq : Q.primes.length ≤ height p + 2 := by
    rw [Q.primes_length]
    exact Nat.add_le_add_right (query_height_le hQ) _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, grid_card]
  refine le_trans (Nat.add_le_add_left (sigma_card_le hl
    (fun i => prime_le hn hQ (Q.primes.get_mem i))) _) ?_
  exact query_arithmetic (E := outer p) hn (by unfold outer; positivity) (height_pos p) (scan_le hn hQ) hq

theorem overhead_le (hn : 9 ≤ Nat.clog 2 p) : overhead p ≤ allowance p := by
  have hp : 0 < Nat.clog 2 p := by omega
  have hs := BallLimit.query_factor_le hp (BallLimit.calls_le p)
  rw [BallLimit.outer_eq_axes hp] at hs
  have hh := height_pos p
  exact hs.trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := 12) hp)).trans
    (Nat.le_mul_of_pos_right _ ((Nat.pow_pos (n := 3) hh).trans_le (Nat.le_add_right _ (height p ^ 2 * core p)))))

theorem event_card [Fact p.Prime] (hn : 9 ≤ Nat.clog 2 p) (g h : (ZMod p)ˣ) (F : ModCounter p) :
    Fintype.card (Event g h F) ≤
      (1 + 4 * axes (Nat.clog 2 p) * ballBase (Nat.clog 2 p) + (BallSearch.run g h F).1) *
      allowance p := by
  have hl : Fintype.card (Fin (queries g h (dim p) F).length) ≤ (BallSearch.run g h F).1 := by
    rw [Fintype.card_fin]
    exact BallTrace.queries_length _ _ _ _
  rw [Fintype.card_sum, Fintype.card_fin, add_mul]
  exact Nat.add_le_add ((overhead_le hn).trans (Nat.le_mul_of_pos_left _ (by omega)))
    (sigma_card_le hl fun i => query_le hn (BallTrace.query_needed
      ((queries g h (dim p) F).get_mem i)))

/-- A single-exponential dimension factor with polynomial dependence on
the original bit length and on the number of precision bits. -/
def unitCost (p C c v : ℕ) :=
  let a := axes (Nat.clog 2 p)
  2 ^ (4 * C * a) * Nat.clog 2 p ^ c * (2 ^ (9 * a + 30)) ^ v

theorem taskCost_le [Fact p.Prime] (ht : Visited g h (dim p) F T) (C c v : ℕ) :
    2 ^ (C * (T.k + T.d)) * Nat.clog 2 p ^ c * BallTheta.guardBits T ^ v ≤
      unitCost p C c v := by
  have h := ht.requested
  have hd := Nat.mul_le_mul_left C h.ball_dimension_le.le
  rw [← mul_assoc, mul_comm C 4] at hd
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd))
    (Nat.pow_le_pow_left (h.guardBits_le (BallFourier.ball_digits_pos p) (BallWindow.ball_digits_le p)) _)

def work (g h : (ZMod p)ˣ) (F : ModCounter p) (C c v : ℕ) :=
  Fintype.card (Event g h F) * unitCost p C c v

theorem work_le [Fact p.Prime] (hn : 9 ≤ Nat.clog 2 p)
    (g h : (ZMod p)ˣ) (F : ModCounter p) (C c v : ℕ) :
    work g h F C c v ≤
      BallLimit.charge p (18 + 4 * C + 39 * v) (12 + c) (core p) (BallSearch.run g h F).1 := by
  let a := axes (Nat.clog 2 p)
  have ha : 0 < a := BallSearch.axes_pos _
  have hc : unitCost p C c v ≤ 2 ^ ((4 * C + 39 * v) * a) * Nat.clog 2 p ^ c := by
    change 2 ^ (4 * C * a) * Nat.clog 2 p ^ c * (2 ^ (9 * a + 30)) ^ v ≤ _
    rw [mul_right_comm, ← pow_mul, ← pow_add]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.mul_le_mul_right v (show 9 * a + 30 ≤ 39 * a by omega)]
  refine (Nat.mul_le_mul (event_card hn g h F) hc).trans_eq ?_
  unfold BallLimit.charge allowance outer
  dsimp only
  rw [BallLimit.outer_eq_axes (by omega), add_assoc 18, add_mul 18,
    pow_add 2 (18 * axes (Nat.clog 2 p)), pow_add (Nat.clog 2 p) 12]
  unfold a
  ac_rfl

/-- The weighted event count has the ordinary asymmetric leading constant. -/
theorem work_eventually (C c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (F : ModCounter p),
      (work g h F C c v : ℝ) ≤ Real.exp ((2 * Real.sqrt 2 + ε) * naturalScale p) := by
  filter_upwards [Cost.bit_length_tendsto.eventually_ge_atTop 9,
    BallLimit.of_le_run (18 + 4 * C + 39 * v) (12 + c) (2 ^ 24) 1 hε] with p hn hp
  intro hprime g h F
  let _ : Fact p.Prime := ⟨hprime⟩
  exact hp g h F (core p) _ le_rfl (work_le hn g h F C c v)

/-- The bit prices can depend on every index. The per-index bound is a
hypothesis about the chosen implementation. -/
theorem weighted_eventually (C c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (F : ModCounter p)
      (cost : Event g h F → ℕ), (∀ i, cost i ≤ unitCost p C c v) →
      ((∑ i, cost i : ℕ) : ℝ) ≤ Real.exp ((2 * Real.sqrt 2 + ε) * naturalScale p) := by
  filter_upwards [work_eventually C c v hε] with p hp
  intro hprime g h F cost hc
  apply le_trans _ (hp hprime g h F)
  apply Nat.cast_le.mpr
  simpa only [work, card_univ, smul_eq_mul] using
    (sum_le_card_nsmul univ cost (unitCost p C c v) fun i _ => hc i)

/-- Both premises refer to the same execution. The first is about numerical
accuracy at precisely its lattice calls. The second charges the bit cost of
each indexed operation, including any exact rational work assigned to it. -/
theorem correct_and_cost (C c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (O : BallTheta.Oracle)
      (cost : Event g h (BallTrace.counter g (dim p) (positive O)) → ℕ),
      BallWindowTrace.AccurateOn O g h (dim p) (BallTrace.counter g (dim p) (positive O)) →
      (∀ i, cost i ≤ unitCost p C c v) →
      ((match BallWindowTrace.solve g h O with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
      ((∑ i, cost i : ℕ) : ℝ) ≤ Real.exp ((2 * Real.sqrt 2 + ε) * naturalScale p)) := by
  filter_upwards [weighted_eventually C c v hε] with p hp
  intro hprime g h O cost ho hc
  let _ : Fact p.Prime := ⟨hprime⟩
  exact ⟨BallWindowTrace.solveBall_correct ho, hp hprime g h _ cost hc⟩

end DLog.BallWindowWork
