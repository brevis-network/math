import DLog.BallSearchBounds

/-!
# Finite input domain for the modular ball counter

The outer search chooses a bounded center. Fixing a coordinate can increase
its absolute value by at most one further block. We track this invariant
through the counted search, so the counter needs to agree with the true
counts only on inputs of bounded size.
-/

namespace DLog.BallSearch

open Finset

variable {n p k A M N : ℕ} {C t : ℤ}

/-- The bound for an initial center, and also for a single coordinate update. -/
def blockBound (n : ℕ) : ℕ := 2 ^ (n + 7 * axes n + 2)

/-- The absolute-value bound after fixing at most `axes n - k` coordinates. -/
def CenterOK (n k : ℕ) (C : ℤ) : Prop :=
  C.natAbs ≤ (axes n + 1 - k) * blockBound n

theorem axes_le (hn : 0 < n) : axes n ≤ n := by
  have h := Nat.sqrt_le_self (n - 1)
  unfold axes
  omega

theorem powers_le (hk : k ≤ axes n) : ballBase n ^ k ≤ 2 ^ n := by
  have hd := Nat.div_mul_le_self (n - 2) (axes n)
  have he : baseBits n * axes n ≤ n := by
    unfold baseBits
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (hd.trans (Nat.sub_le _ _))
  rw [ballBase, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ hk).trans he)

theorem block_mul_le (hk : k ≤ axes n) (hA : A ≤ 2 ^ (7 * axes n + 2)) :
    A * ballBase n ^ k ≤ blockBound n := by
  calc
    _ ≤ 2 ^ (7 * axes n + 2) * 2 ^ n := Nat.mul_le_mul hA (powers_le hk)
    _ = _ := by unfold blockBound; rw [← pow_add]; congr 1; omega

theorem center_ok (hk : k ≤ axes n) (hA : A ≤ 2 ^ (7 * axes n + 2)) :
    CenterOK n k (center (ballBase n) k A) := by
  rw [CenterOK, center, Int.natAbs_natCast]
  exact (block_mul_le hk hA).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem member_center_ok (hM : M ≤ 2 ^ n)
    (hA : A ∈ List.range (M / ballBase n ^ axes n + 1)) :
    CenterOK n (axes n) (center (ballBase n) (axes n) A) := by
  have ha : A ≤ M / ballBase n ^ axes n := Nat.lt_succ_iff.mp (List.mem_range.mp hA)
  have hfloor : M / ballBase n ^ axes n ≤ M ⌈/⌉ (ballBase n ^ axes n) :=
    floorDiv_le_ceilDiv (a := ballBase n ^ axes n) (b := M)
  exact center_ok le_rfl (ha.trans (hfloor.trans (quotient_le hM)))

theorem order_center_ok (hM : M ≤ 2 ^ n) (hp : (k, A) ∈ probes M (axes n) (ballBase n)) :
    CenterOK n k (center (ballBase n) k A) := by
  obtain ⟨hk, hA⟩ := mem_product.mp hp
  exact center_ok (mem_Icc.mp hk).2 ((mem_Icc.mp hA).2.trans (probeLimit_le hM))

theorem CenterOK.step (hC : CenterOK n (k + 1) C) (hk : k + 1 ≤ axes n)
    (ht : t ∈ choices (axes n) (ballBase n)) :
    CenterOK n k (C + t * (ballBase n : ℤ) ^ k) := by
  have hco : t.natAbs ≤ 2 ^ (7 * axes n + 2) :=
    ((mem_choices.mp ht).trans (width_le n)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hterm : (t * (ballBase n : ℤ) ^ k).natAbs ≤ blockBound n := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact block_mul_le (by omega) hco
  unfold CenterOK at *
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [show axes n + 1 - k = (axes n + 1 - (k + 1)) + 1 by omega, Nat.succ_mul]
  exact Nat.add_le_add hC hterm

/-- In particular, the signed center has bit length linear in the input length. -/
theorem CenterOK.bound (hC : CenterOK n k C) (hn : 0 < n) : C.natAbs ≤ 2 ^ (9 * n + 2) := by
  have ha := axes_le hn
  have hcoef : axes n + 1 - k ≤ 2 ^ axes n :=
    (Nat.sub_le _ _).trans (Nat.lt_two_pow_self (n := axes n))
  calc
    _ ≤ (axes n + 1 - k) * blockBound n := hC
    _ ≤ 2 ^ axes n * blockBound n := Nat.mul_le_mul_right _ hcoef
    _ ≤ _ := by
      rw [blockBound, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

variable {G : Type*} {f f' : Tester G}

/-- It suffices for two testers to agree on this finite range of integer arguments.
The queried dimension is always strictly smaller than the full number of axes. -/
def Agree (n : ℕ) (f f' : Tester G) : Prop :=
  ∀ C : ℤ, C.natAbs ≤ 2 ^ (9 * n + 2) → ∀ k < axes n, ∀ N ≤ axes n * ballBase n ^ 2,
    ∀ h, f C k N h = f' C k N h

theorem scanCounted_congr (hf : Agree n f f') (hn : 0 < n)
    (hk : k + 1 ≤ axes n) (hC : CenterOK n (k + 1) C) (hN : N ≤ axes n * ballBase n ^ 2)
    (h : G) (ts : List ℤ) (hs : ∀ t ∈ ts, t ∈ choices (axes n) (ballBase n)) :
    scanCounted f (ballBase n) k C N h ts = scanCounted f' (ballBase n) k C N h ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hc := (hC.step hk (hs t (by simp))).bound hn
    have he := hf _ hc k hk (N - t.natAbs ^ 2) ((Nat.sub_le _ _).trans hN) h
    have hi := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    simp only [scanCounted, he, hi]

private theorem firstCounted_congr {α β : Type*} {u v : α → ℕ × Option β} {xs : List α}
    (h : ∀ x ∈ xs, u x = v x) : firstCounted u xs = firstCounted v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have he := h x (by simp)
    have hi := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [firstCounted, he, hi]

section Search

variable [Group G] [DecidableEq G]

theorem extractCounted_congr (hf : Agree n f f') (hn : 0 < n) (hk : k ≤ axes n)
    (hC : CenterOK n k C) (hN : N ≤ axes n * ballBase n ^ 2) (g h : G) :
    extractCounted g (axes n) (ballBase n) f h k C N =
      extractCounted g (axes n) (ballBase n) f' h k C N := by
  induction k generalizing C N with
  | zero => rfl
  | succ k ih =>
    have hscan := scanCounted_congr hf hn hk hC hN h
      (choices (axes n) (ballBase n)) (fun _ ht => ht)
    rw [extractCounted, extractCounted]
    simp only [hscan]
    cases hs : (scanCounted f' (ballBase n) k C N h (choices (axes n) (ballBase n))).2 with
    | none => rfl
    | some t =>
      have ht := List.mem_of_find?_eq_some
        ((scanCounted_spec f' (ballBase n) k C N h (choices (axes n) (ballBase n))).2.symm.trans hs)
      have he := ih (by omega) (hC.step hk ht)
        ((Nat.sub_le N (t.natAbs ^ 2)).trans hN)
      simp only [he]

/-- A returned exponent is the final center. This bound does not require any
correctness assumption on the supplied yes/no answers. -/
theorem extract_witness_bound (hn : 0 < n) (hk : k ≤ axes n)
    (hC : CenterOK n k C) {g h : G} {y : ℤ}
    (hy : extract g (axes n) (ballBase n) f h k C N = some y) :
    y.natAbs ≤ 2 ^ (9 * n + 2) := by
  induction k generalizing C N with
  | zero =>
    rw [extract] at hy
    split at hy
    · exact Option.some.inj hy ▸ hC.bound hn
    · nomatch hy
  | succ k ih =>
    rw [extract] at hy
    split at hy
    · nomatch hy
    · rename_i t ht
      exact ih (by omega) (hC.step hk (List.mem_of_find?_eq_some ht)) hy

theorem memberCounted_congr (hf : Agree n f f') (hn : 0 < n) (hM : M ≤ 2 ^ n) (g h : G) :
    memberCounted g h M (axes n) (ballBase n) f =
      memberCounted g h M (axes n) (ballBase n) f' := by
  unfold memberCounted
  exact firstCounted_congr fun A hA =>
    extractCounted_congr hf hn le_rfl (member_center_ok hM hA) le_rfl g h

theorem orderCounted_congr (hf : Agree n f f') (hn : 0 < n) (hM : M ≤ 2 ^ n) (g : G) :
    orderCounted g M (axes n) (ballBase n) f = orderCounted g M (axes n) (ballBase n) f' := by
  have he : orderResults g M (axes n) (ballBase n) f =
      orderResults g M (axes n) (ballBase n) f' := by
    unfold orderResults
    refine List.map_congr_left ?_
    rintro ⟨k, A⟩ hp
    have hm := mem_probeList.mp hp
    have hk : k ≤ axes n := (mem_Icc.mp (mem_product.mp hm).1).2
    exact extractCounted_congr hf hn hk (order_center_ok hM hm) le_rfl g 1
  simp only [orderCounted, he]

/-- Both the return value and the number of calls are insensitive to values of
the tester outside the bounded input domain. -/
theorem solveCounted_congr (hf : Agree n f f') (hn : 0 < n) (hM : M ≤ 2 ^ n) (g h : G) :
    solveCounted g h M (axes n) (ballBase n) f =
      solveCounted g h M (axes n) (ballBase n) f' := by
  simp only [solveCounted, memberCounted_congr hf hn hM g h, orderCounted_congr hf hn hM g]

end Search

theorem member_witness_bound [Group G] [DecidableEq G] {g h : G} {y : ℤ}
    (hn : 0 < n) (hM : M ≤ 2 ^ n)
    (hy : memberWitness M (axes n) (ballBase n)
      (fromTests g (axes n) (ballBase n) f) h = some y) :
    y.natAbs ≤ 2 ^ (9 * n + 2) := by
  obtain ⟨l₁, A, l₂, hl, he, _⟩ := List.findSome?_eq_some_iff.mp hy
  have hA : A ∈ List.range (M / ballBase n ^ axes n + 1) := by rw [hl]; simp
  exact extract_witness_bound hn le_rfl (member_center_ok hM hA) he

theorem order_witness_bound [Group G] [DecidableEq G] {g : G} {y : ℤ}
    (hn : 0 < n) (hM : M ≤ 2 ^ n)
    (hy : y ∈ orderWitnesses M (axes n) (ballBase n)
      (fromTests g (axes n) (ballBase n) f)) :
    y.natAbs ≤ 2 ^ (9 * n + 2) := by
  obtain ⟨k, A, hp, he⟩ := mem_orderWitnesses.mp hy
  have hk : k ≤ axes n := (mem_Icc.mp (mem_product.mp hp).1).2
  exact extract_witness_bound hn hk (order_center_ok hM hp) he

/-- Both signed centers and the remaining squared radius have linear bit length. -/
theorem subproblem_sizes (hn : 0 < n) (hC : CenterOK n k C)
    (hN : N ≤ axes n * ballBase n ^ 2) :
    C.natAbs ≤ 2 ^ (9 * n + 2) ∧ N ≤ 2 ^ (3 * n) :=
  ⟨hC.bound hn, hN.trans ((radius_sq_le n).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3 (axes_le hn))))⟩

/-- Agreement on the bounded subproblems preserves the cost and result of
the actual selected-parameter solver, including the small-input branch. -/
theorem run_congr (hp : 1 < p) (g h : (ZMod p)ˣ) {F F' : ModCounter p}
    (hf : 2 ≤ ballBase (Nat.clog 2 p) →
      Agree (Nat.clog 2 p) (nonzero F) (nonzero F')) :
    run g h F = run g h F' := by
  rw [run, run]
  by_cases hB : 2 ≤ ballBase (Nat.clog 2 p)
  · rw [if_pos hB, if_pos hB]
    exact solveCounted_congr (hf hB) (Nat.clog_pos (by decide) hp)
      ((Nat.sub_le _ _).trans (Nat.le_pow_clog (by decide) p)) g h
  · rw [if_neg hB, if_neg hB]

/-- A finite input specification. Counter correctness is required only in the
ball-search branch, at bounded signed centers and dimensions strictly below `a`. -/
def CountsBounded (g : (ZMod p)ˣ) (F : ModCounter p) : Prop :=
  let n := Nat.clog 2 p
  2 ≤ ballBase n →
    ∀ C : ℤ, C.natAbs ≤ 2 ^ (9 * n + 2) → ∀ k < axes n, ∀ N ≤ axes n * ballBase n ^ 2,
      ∀ h, F C k N h = (count g (ballBase n) C k N h : ZMod p)

/-- A counter may be arbitrary on all other inputs. The reference counter
appears only in the proof of correctness. -/
theorem run_correct_bounded [Fact p.Prime] (g h : (ZMod p)ˣ) {F : ModCounter p}
    (hf : CountsBounded g F) :
    match (run g h F).2 with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  have hp := (Fact.out : p.Prime).one_lt
  have he : run g h F = run g h (directCount g (ballBase (Nat.clog 2 p))) := by
    apply run_congr hp
    intro hB C hC k hk N hN u
    rw [nonzero, nonzero, hf hB C hC k hk N hN u]
    rfl
  rw [he]
  exact run_correct g h (fun _ => directCount_spec _ _ _)

end DLog.BallSearch
