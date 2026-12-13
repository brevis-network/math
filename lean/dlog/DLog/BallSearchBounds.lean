import DLog.BallSearch
import DLog.CostLimits

/-!
# Radix choice and call count for the signed-ball search

The counted implementation below charges one call to a modular vector counter
for each feasible coordinate tested during witness extraction. It includes the
membership sweep and the large-order sweep, and does not count a modular
exponentiation as a call to this counter. No time bound for the counter itself
is assumed.
-/

namespace DLog.BallSearch

open Filter Finset
open scoped Topology

variable {n a B M p : ℕ}

/-- For positive bit lengths this equals `⌈√n⌉`. -/
def axes (n : ℕ) := Nat.sqrt (n - 1) + 1

def baseBits (n : ℕ) := (n - 2) / axes n - 6

/-- Truncated subtraction makes a small input use radix one, which selects the
direct-search branch. -/
def ballBase (n : ℕ) := 2 ^ baseBits n

theorem axes_pos (n : ℕ) : 0 < axes n := Nat.succ_pos _

theorem axes_eq (hn : 0 < n) : axes n = ⌈Real.sqrt n⌉₊ := by
  apply eq_of_forall_ge_iff
  intro k
  rw [axes, Nat.add_one_le_iff, Nat.sqrt_lt', Nat.ceil_le,
    Real.sqrt_le_left (Nat.cast_nonneg _)]
  norm_cast
  omega

theorem axes_lower (n : ℕ) : n ≤ axes n ^ 2 := by
  have h := Nat.lt_succ_sqrt' (n - 1)
  change n - 1 < axes n ^ 2 at h
  omega

theorem axes_upper (hn : 0 < n) : axes n ^ 2 ≤ 4 * n := by
  have hsq := Nat.sqrt_le' (n - 1)
  have hle : Nat.sqrt (n - 1) ≤ n := (Nat.sqrt_le_self _).trans (Nat.sub_le _ _)
  unfold axes
  nlinarith [Nat.sub_add_cancel hn]

theorem baseBits_le (n : ℕ) : baseBits n ≤ axes n := by
  have h := Nat.div_mul_le_self (n - 2) (axes n)
  have h' := axes_lower n
  rw [sq] at h'
  have hv : (n - 2) / axes n ≤ axes n :=
    Nat.le_of_mul_le_mul_right (h.trans ((Nat.sub_le _ _).trans h')) (axes_pos n)
  exact (Nat.sub_le _ _).trans hv

theorem ballBase_le (n : ℕ) : ballBase n ≤ 2 ^ axes n :=
  Nat.pow_le_pow_right (by decide) (baseBits_le n)

/-- All bit lengths from 58 onward take the ball-search branch. -/
theorem ballBase_ge_two (hn : 58 ≤ n) : 2 ≤ ballBase n := by
  have ht : 7 * axes n ≤ n - 2 := by
    by_cases h : axes n ≤ 8
    · omega
    · have hsq := Nat.sqrt_le' (n - 1)
      unfold axes at *
      have hk : 8 ≤ Nat.sqrt (n - 1) := by omega
      nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 2 ≤ n), Nat.mul_le_mul_right (Nat.sqrt (n - 1)) hk]
  have hdiv := (Nat.le_div_iff_mul_le (axes_pos n)).mpr ht
  exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide)
    (show 1 ≤ baseBits n by unfold baseBits; omega))

theorem ballBase_size (hB : 2 ≤ ballBase n) : (64 * ballBase n) ^ axes n ≤ 2 ^ (n - 2) := by
  have hb : 0 < baseBits n := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    simp [ballBase, hz] at hB
  have he : 6 + baseBits n = (n - 2) / axes n := by unfold baseBits at *; omega
  unfold ballBase
  rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add, ← pow_mul, he]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

theorem ballBase_safe (hp : 1 < p) (hB : 2 ≤ ballBase (Nat.clog 2 p)) :
    (64 * ballBase (Nat.clog 2 p)) ^ axes (Nat.clog 2 p) < p := by
  refine (ballBase_size hB).trans_lt ?_
  refine lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
    (Nat.pow_pred_clog_lt_self (by decide) hp)
  simpa only [Nat.pred_eq_sub_one] using Nat.sub_le_sub_left (by decide : 1 ≤ 2) (Nat.clog 2 p)

theorem quotient_size (n : ℕ) :
    2 ^ n ≤ ballBase n ^ axes n * 2 ^ (7 * axes n + 2) := by
  have h : n - 2 < ((n - 2) / axes n + 1) * axes n :=
    (Nat.div_lt_iff_lt_mul (axes_pos n)).mp (Nat.lt_succ_self _)
  have hdiv : (n - 2) / axes n + 1 ≤ baseBits n + 7 := by unfold baseBits; omega
  have h' := h.trans_le (Nat.mul_le_mul_right (axes n) hdiv)
  rw [add_mul] at h'
  rw [ballBase, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- All of the quotient centers needed for the unsigned exponent interval fit
within the same exponential bound, including the upper endpoint. -/
theorem quotient_le (hM : M ≤ 2 ^ n) :
    M ⌈/⌉ (ballBase n ^ axes n) ≤ 2 ^ (7 * axes n + 2) := by
  have hp : 0 < ballBase n ^ axes n := by unfold ballBase; positivity
  exact (ceilDiv_le_iff_le_mul hp).mpr (hM.trans (quotient_size n))

theorem width_le (n : ℕ) : axes n * ballBase n ≤ 2 ^ (2 * axes n) := by
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (ballBase_le n)

theorem radius_sq_le (n : ℕ) : axes n * ballBase n ^ 2 ≤ 2 ^ (3 * axes n) := by
  calc
    _ ≤ 2 ^ axes n * (2 ^ axes n) ^ 2 :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (ballBase_le n) _)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-! ## Instrumenting the coordinate scan and the single recursive descent -/

variable {G : Type*}

/-- An out-of-radius candidate costs no oracle call. A success stops the scan. -/
def scanCounted (test : Tester G) (B k : ℕ) (C : ℤ) (N : ℕ) (h : G) :
    List ℤ → ℕ × Option ℤ
  | [] => (0, none)
  | t :: ts =>
    if t.natAbs ^ 2 ≤ N then
      if test (C + t * (B : ℤ) ^ k) k (N - t.natAbs ^ 2) h then (1, some t)
      else
        let next := scanCounted test B k C N h ts
        (1 + next.1, next.2)
    else scanCounted test B k C N h ts

theorem scanCounted_spec (test : Tester G) (B k : ℕ) (C : ℤ) (N : ℕ) (h : G) (ts : List ℤ) :
    (scanCounted test B k C N h ts).1 ≤ ts.length ∧
      (scanCounted test B k C N h ts).2 = ts.find? (accept test B k C N h) := by
  induction ts with
  | nil => simp [scanCounted]
  | cons t ts ih =>
    obtain ⟨hlen, he⟩ := ih
    by_cases ht : t.natAbs ^ 2 ≤ N
    · cases hv : test (C + t * (B : ℤ) ^ k) k (N - t.natAbs ^ 2) h <;>
        simp [scanCounted, accept, ht, hv, he, Nat.add_comm 1, hlen]
    · simp [scanCounted, accept, ht, he]
      omega

section Counted

variable [Group G] [DecidableEq G]

/-- Identical to `extract` with an extra accumulator for calls to `test`. -/
def extractCounted (g : G) (a B : ℕ) (test : Tester G) (h : G) :
    ℕ → ℤ → ℕ → ℕ × Option ℤ
  | 0, C, _ => (0, if g ^ C = h then some C else none)
  | k + 1, C, N =>
    let scan := scanCounted test B k C N h (choices a B)
    match scan.2 with
    | none => (scan.1, none)
    | some t =>
      let b := extractCounted g a B test h k (C + t * (B : ℤ) ^ k) (N - t.natAbs ^ 2)
      (scan.1 + b.1, b.2)

theorem extractCounted_spec (g : G) (a B : ℕ) (test : Tester G) (h : G)
    (k : ℕ) (C : ℤ) (N : ℕ) :
    (extractCounted g a B test h k C N).1 ≤ k * (2 * (a * B) + 1) ∧
    (extractCounted g a B test h k C N).2 = extract g a B test h k C N := by
  induction k generalizing C N with
  | zero => simp [extractCounted, extract]
  | succ k ih =>
    obtain ⟨hlen, he⟩ := scanCounted_spec test B k C N h (choices a B)
    rw [choices_length] at hlen
    rw [extractCounted, extract, ← he, Nat.succ_mul]
    dsimp only
    cases hs : (scanCounted test B k C N h (choices a B)).2 with
    | none => exact ⟨hlen.trans (Nat.le_add_left _ _), rfl⟩
    | some t =>
      obtain ⟨hrec, hresult⟩ := ih (C + t * (B : ℤ) ^ k) (N - t.natAbs ^ 2)
      exact ⟨(Nat.add_le_add hlen hrec).trans_eq (Nat.add_comm _ _), hresult⟩

/-- A short-circuiting first-success scan with nonuniform call counts. -/
def firstCounted {α β : Type*} (f : α → ℕ × Option β) : List α → ℕ × Option β
  | [] => (0, none)
  | x :: xs =>
    let t := f x
    match t.2 with
    | some y => (t.1, some y)
    | none =>
      let next := firstCounted f xs
      (t.1 + next.1, next.2)

theorem firstCounted_spec {α β : Type*} {f : α → ℕ × Option β} {xs : List α}
    {w : ℕ} (hw : ∀ x ∈ xs, (f x).1 ≤ w) :
    (firstCounted f xs).1 ≤ xs.length * w ∧
      (firstCounted f xs).2 = xs.findSome? (fun x => (f x).2) := by
  induction xs with
  | nil => simp [firstCounted]
  | cons x xs ih =>
    have hx := hw x (by simp)
    obtain ⟨hlen, he⟩ := ih fun z hz => hw z (List.mem_cons_of_mem _ hz)
    rw [firstCounted, List.findSome?_cons, List.length_cons, Nat.succ_mul]
    dsimp only
    cases (f x).2 with
    | none => exact ⟨(Nat.add_le_add hx hlen).trans_eq (Nat.add_comm _ _), he⟩
    | some y => exact ⟨hx.trans (Nat.le_add_left _ _), rfl⟩

def memberCounted (g h : G) (M a B : ℕ) (test : Tester G) : ℕ × Option ℤ :=
  firstCounted (fun A => extractCounted g a B test h a (center B a A) (a * B ^ 2))
    (List.range (M / B ^ a + 1))

theorem memberCounted_spec (g h : G) (M a B : ℕ) (test : Tester G) :
    (memberCounted g h M a B test).1 ≤ (M / B ^ a + 1) * (a * (2 * (a * B) + 1)) ∧
    (memberCounted g h M a B test).2 = memberWitness M a B (fromTests g a B test) h := by
  let f (A : ℕ) := extractCounted g a B test h a (center B a A) (a * B ^ 2)
  have hw (A : ℕ) : (f A).1 ≤ a * (2 * (a * B) + 1) :=
    (extractCounted_spec _ _ _ _ _ _ _ _).1
  have he : (fun A => (f A).2) = fun A => fromTests g a B test (center B a A) a (a * B ^ 2) h :=
    funext fun A => (extractCounted_spec _ _ _ _ _ _ _ _).2
  have hg := firstCounted_spec (f := f) (xs := List.range (M / B ^ a + 1)) (fun A _ => hw A)
  rw [List.length_range, he] at hg
  exact hg

/-- Common upper endpoint for the quotient indices of all order probes. -/
def probeLimit (M a B : ℕ) := max (4 * a * B) (M ⌈/⌉ B ^ a)

/-- Enumerate the same dimension-quotient pairs as `probes`. -/
def probeList (M a B : ℕ) : List (ℕ × ℕ) :=
  ((Icc 1 a).sort (· ≤ ·)).flatMap fun k =>
    ((Icc (4 * a) (probeLimit M a B)).sort (· ≤ ·)).map fun A => (k, A)

theorem mem_probeList {z : ℕ × ℕ} :
    z ∈ probeList M a B ↔ z ∈ probes M a B := by
  obtain ⟨k, A⟩ := z
  simp [probeList, probes, probeLimit]

theorem probeList_length (M a B : ℕ) :
    (probeList M a B).length = a * (probeLimit M a B + 1 - 4 * a) := by
  simp [probeList, List.length_flatMap, List.map_const', Nat.card_Icc]

theorem probeList_length_le (ha : 0 < a) (M B : ℕ) :
    (probeList M a B).length ≤ a * probeLimit M a B := by
  rw [probeList_length]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Keep one counted result per scheduled pair. -/
def orderResults (g : G) (M a B : ℕ) (test : Tester G) : List (ℕ × Option ℤ) :=
  (probeList M a B).map fun z =>
    extractCounted g a B test 1 z.1 (center B z.1 z.2) (a * B ^ 2)

theorem orderResults_set (g : G) (M a B : ℕ) (test : Tester G) :
    ((orderResults g M a B test).filterMap Prod.snd).toFinset =
      orderWitnesses M a B (fromTests g a B test) := by
  ext y
  rw [List.mem_toFinset, List.mem_filterMap, mem_orderWitnesses]
  constructor
  · rintro ⟨result, hr, he⟩
    obtain ⟨⟨k, A⟩, hp, rfl⟩ := List.mem_map.mp hr
    exact ⟨k, A, mem_probeList.mp hp,
      (extractCounted_spec g a B test 1 k (center B k A) (a * B ^ 2)).2.symm.trans he⟩
  · rintro ⟨k, A, hp, he⟩
    refine ⟨_, List.mem_map.mpr ⟨(k, A), mem_probeList.mpr hp, rfl⟩, ?_⟩
    exact (extractCounted_spec g a B test 1 k (center B k A) (a * B ^ 2)).2.trans he

theorem orderResults_calls (ha : 0 < a) (g : G) (M B : ℕ) (test : Tester G) :
    ((orderResults g M a B test).map Prod.fst).sum ≤
      a * probeLimit M a B * (a * (2 * (a * B) + 1)) := by
  let w := a * (2 * (a * B) + 1)
  have hw : ∀ r ∈ orderResults g M a B test, r.1 ≤ w := by
    intro r hr
    obtain ⟨⟨k, A⟩, hp, rfl⟩ := List.mem_map.mp hr
    have hk : k ≤ a := (mem_Icc.mp (mem_product.mp (mem_probeList.mp hp)).1).2
    exact (extractCounted_spec g a B test 1 k (center B k A) (a * B ^ 2)).1.trans
      (Nat.mul_le_mul_right _ hk)
  have he := List.sum_le_card_nsmul ((orderResults g M a B test).map Prod.fst) w (by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact hw r hr)
  rw [List.length_map, orderResults, List.length_map, smul_eq_mul] at he
  exact he.trans (Nat.mul_le_mul_right w (probeList_length_le ha M B))

def orderCounted (g : G) (M a B : ℕ) (test : Tester G) : ℕ × ℕ :=
  if ht : (trials g a B).Nonempty then (0, (trials g a B).min' ht)
  else
    let result := orderResults g M a B test
    let s := (result.filterMap Prod.snd).toFinset
    ((result.map Prod.fst).sum, if hs : s.Nonempty then (s.min' hs).toNat else 0)

theorem orderCounted_spec (ha : 0 < a) (g : G) (M B : ℕ) (test : Tester G) :
    (orderCounted g M a B test).1 ≤ a * probeLimit M a B * (a * (2 * (a * B) + 1)) ∧
    (orderCounted g M a B test).2 = recoverOrder g M a B (fromTests g a B test) := by
  unfold orderCounted recoverOrder
  by_cases ht : (trials g a B).Nonempty
  · simp [ht]
  · simp only [dif_neg ht, orderResults_set]
    exact ⟨orderResults_calls ha g M B test, trivial⟩

/-- Extract and reduce only on a successful membership query. -/
def solveCounted (g h : G) (M a B : ℕ) (test : Tester G) : ℕ × Option ℕ :=
  let mem := memberCounted g h M a B test
  match mem.2 with
  | none => (mem.1, none)
  | some y =>
    let ord := orderCounted g M a B test
    (mem.1 + ord.1, some (residue ord.2 y))

def callBudget (M a B : ℕ) : ℕ :=
  (M / B ^ a + 1 + a * probeLimit M a B) * (a * (2 * (a * B) + 1))

theorem solveCounted_spec (ha : 0 < a) (g h : G) (M B : ℕ) (test : Tester G) :
    (solveCounted g h M a B test).1 ≤ callBudget M a B ∧
      (solveCounted g h M a B test).2 = solve g h M a B (fromTests g a B test) := by
  obtain ⟨hm, hm'⟩ := memberCounted_spec g h M a B test
  obtain ⟨ho, ho'⟩ := orderCounted_spec ha g M B test
  rw [callBudget, add_mul, solveCounted, solve, ← hm', ← ho']
  dsimp only
  cases (memberCounted g h M a B test).2 with
  | none => exact ⟨hm.trans (Nat.le_add_right _ _), rfl⟩
  | some _ => exact ⟨Nat.add_le_add hm ho, rfl⟩

end Counted

/-! ## Uniform bounds at the chosen radix -/

theorem direct_trials_le (n : ℕ) : 4 * axes n * ballBase n ≤ 2 ^ (2 * axes n + 2) := by
  rw [pow_add, mul_assoc, mul_comm]
  exact Nat.mul_le_mul_right _ (width_le n)

theorem probeLimit_le (hM : M ≤ 2 ^ n) :
    probeLimit M (axes n) (ballBase n) ≤ 2 ^ (7 * axes n + 2) :=
  max_le ((direct_trials_le n).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (quotient_le hM)

theorem extraction_le (n : ℕ) :
    axes n * (2 * (axes n * ballBase n) + 1) ≤ 2 ^ (3 * axes n + 2) := by
  have ht : 2 * (axes n * ballBase n) + 1 ≤ 2 ^ (2 * axes n + 2) := by
    have hw := width_le n
    have ho : 1 ≤ 2 ^ (2 * axes n) := Nat.one_le_pow _ _ (by decide)
    rw [pow_add]
    omega
  rw [show 3 * axes n + 2 = axes n + (2 * axes n + 2) by omega, pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le ht

theorem calls_outer_le (hM : M ≤ 2 ^ n) :
    M / ballBase n ^ axes n + 1 + axes n * probeLimit M (axes n) (ballBase n) ≤
      2 ^ (8 * axes n + 3) := by
  let v := 2 ^ (7 * axes n + 2)
  have hq : M / ballBase n ^ axes n ≤ v :=
    (show M ⌊/⌋ (ballBase n ^ axes n) ≤ M ⌈/⌉ (ballBase n ^ axes n) from
      floorDiv_le_ceilDiv).trans (quotient_le hM)
  have hv : 1 ≤ v := Nat.one_le_pow _ _ (by decide)
  have ha : axes n + 2 ≤ 2 ^ (axes n + 1) := Nat.lt_two_pow_self
  calc
    _ ≤ v + v + axes n * v :=
      Nat.add_le_add (Nat.add_le_add hq hv) (Nat.mul_le_mul_left _ (probeLimit_le hM))
    _ = (axes n + 2) * v := by ring
    _ ≤ 2 ^ (axes n + 1) * v := Nat.mul_le_mul_right _ ha
    _ = _ := by unfold v; rw [← pow_add]; congr 1; omega

theorem callBudget_le (hM : M ≤ 2 ^ n) :
    callBudget M (axes n) (ballBase n) ≤ 2 ^ (11 * axes n + 5) := by
  calc
    _ ≤ 2 ^ (8 * axes n + 3) * 2 ^ (3 * axes n + 2) :=
      Nat.mul_le_mul (calls_outer_le hM) (extraction_le n)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- The exponent of the number of calls is lower order than `√(n log₂ n)`. -/
theorem call_exponent_limit :
    Tendsto (fun n : ℕ => (((11 * axes n + 5 : ℕ) : ℝ) / Cost.X n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => (axes n : ℝ) / Cost.X n) atTop (𝓝 0) := by
    have hu := ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop Cost.log_tendsto).sqrt
    rw [Real.sqrt_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact div_nonneg (Nat.cast_nonneg _) (Cost.X_pos hn).le
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn' : 0 < n := by omega
      have hx := Cost.X_pos hn
      have hl : 0 < Real.logb 2 n :=
        Real.logb_pos (by norm_num) (by exact_mod_cast hn : (1 : ℝ) < n)
      apply Real.le_sqrt_of_sq_le
      rw [div_pow, Cost.X_sq hn]
      have ha : (axes n : ℝ) ^ 2 ≤ 4 * n := by exact_mod_cast axes_upper hn'
      field_simp
      simpa only [mul_comm (4 : ℝ)] using ha
  have h := (hs.const_mul 11).add (Cost.inv_X_tendsto.const_mul 5)
  rw [mul_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards with n
  push_cast
  ring

/-- Finitely many small bit lengths are handled by the certified direct prefix
solver. The other branch uses the counted modular-ball oracle. -/
def run (g h : (ZMod p)ˣ) (f : ModCounter p) : ℕ × Option ℕ :=
  let n := Nat.clog 2 p
  if 2 ≤ ballBase n then solveCounted g h (p - 1) (axes n) (ballBase n) (nonzero f)
  else (0, FiniteField.solve p (FiniteField.prefixCount g h))

theorem run_calls (g h : (ZMod p)ˣ) (f : ModCounter p) :
    (run g h f).1 ≤ 2 ^ (11 * axes (Nat.clog 2 p) + 5) := by
  unfold run
  dsimp only
  split
  · exact (solveCounted_spec (axes_pos _) _ _ _ _ _).1.trans
      (callBudget_le ((Nat.sub_le _ _).trans (Nat.le_pow_clog (by decide) p)))
  · exact Nat.zero_le _

/-- The counter is required to be correct only when the ball branch is used. -/
theorem run_correct [Fact p.Prime] (g h : (ZMod p)ˣ) {f : ModCounter p}
    (hf : 2 ≤ ballBase (Nat.clog 2 p) →
      CountsMod g (axes (Nat.clog 2 p)) (ballBase (Nat.clog 2 p)) f) :
    match (run g h f).2 with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  rw [run]
  by_cases hB : 2 ≤ ballBase (Nat.clog 2 p)
  · have hp := ballBase_safe (Fact.out : p.Prime).one_lt hB
    rw [if_pos hB, (solveCounted_spec (axes_pos (Nat.clog 2 p)) g h (p - 1) (ballBase (Nat.clog 2 p))
      (nonzero f)).2]
    exact solveFromCounts_correct g h (axes_pos (Nat.clog 2 p)) hB hp (hf hB)
  · rw [if_neg hB]
    exact FiniteField.solve_correct g h (count := FiniteField.prefixCount g h) (fun _ _ => rfl)

/-- The query overhead contributes no positive leading constant, uniformly
over the group elements and over the supplied counter. -/
theorem run_calls_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ (g h : (ZMod p)ˣ) (f : ModCounter p),
      ((run g h f).1 : ℝ) ≤ (2 : ℝ) ^ (ε * Cost.X (Nat.clog 2 p)) := by
  have he := call_exponent_limit.comp Cost.bit_length_tendsto
  filter_upwards [Cost.bit_length_tendsto.eventually_ge_atTop 2,
    he.eventually_lt_const hε] with p hn hp
  intro g h f
  calc
    _ ≤ (2 : ℝ) ^ (11 * axes (Nat.clog 2 p) + 5) := by exact_mod_cast run_calls g h f
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((div_lt_iff₀ (Cost.X_pos hn)).mp hp).le

end DLog.BallSearch
