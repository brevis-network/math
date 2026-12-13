import DLog.BallLift
import DLog.BallInputs
import DLog.PrimeStream

/-!
# Auxiliary primes and streaming CRT for a signed ball query

The exclusion product uses the actual rectangular array of lifted bases and
the shifted linear bases of this query. Only the proofs refer to the list
of selected primes. Both the main scan and its cofactor scans use the same
bounded trial-division procedure.
-/

namespace DLog.BallCRT

open Finset
open DLog.IntegerBall (ball)
open DLog.BallSearch (axes ballBase)
open DLog.PrimeStream (Source)

variable {p r : ℕ}

/-- A signed query with its two radix parameters and filter digit count. -/
structure Query (p : ℕ) where
  g : (ZMod p)ˣ
  h : (ZMod p)ˣ
  a : ℕ
  B : ℕ
  d : ℕ
  C : ℤ
  k : ℕ
  N : ℕ

namespace Query

variable (Q : Query p)

def W : ℕ := Q.a * Q.B

def Y : ℕ := FiniteField.radix p Q.d

def u (i : Fin Q.k) (j : Fin Q.d) : ℕ :=
  BallLift.baseU Q.g Q.B Q.Y i.val j.val

def v (j : Fin Q.d) : ℕ :=
  BallLift.baseV Q.g Q.h Q.B Q.Y Q.W Q.k Q.C j.val

/-- The exact lift and height are used for correctness and the prime quota.
The implementation needs only the height. -/
def lift : ℕ := BallLift.lift Q.g Q.h Q.a Q.B Q.d Q.C Q.k Q.N

def height : ℕ := BallLift.height (Nat.clog 2 p) Q.k Q.d Q.W Q.Y

/-- These conditions suffice even for a ball smaller than the uniform bound. -/
structure Fits : Prop where
  digits : 0 < Q.d
  radius : Q.N ≤ Q.a * Q.B ^ 2
  card : (ball Q.k Q.N).card < p

theorem y_pos : 0 < Q.Y := by unfold Y FiniteField.radix; positivity

theorem coord {x : Fin Q.k → ℤ} (hf : Q.Fits) (hx : x ∈ ball Q.k Q.N) :
    ∀ i, (x i).natAbs ≤ Q.W :=
  IntegerBall.coord_le ((IntegerBall.mem_ball.mp hx).trans hf.radius)

theorem lift_lt [Fact p.Prime] (hf : Q.Fits) : Q.lift < 2 ^ Q.height := by
  have hn := Nat.le_pow_clog (by decide : 1 < 2) p
  exact BallLift.liftedSum_lt Q.g Q.h Q.B Q.C Q.d hn (hf.card.le.trans hn)
    (fun _ hx => Q.coord hf hx) Q.y_pos

/-- The standard representatives are positive, including for negative centers. -/
theorem u_bounds [Fact p.Prime] (i : Fin Q.k) (j : Fin Q.d) :
    0 < Q.u i j ∧ Q.u i j < p := BallLift.baseU_bounds _ _ _ _ _

theorem v_bounds [Fact p.Prime] (j : Fin Q.d) :
    0 < Q.v j ∧ Q.v j < p := BallLift.baseV_bounds _ _ _ _ _ _ _ _

/-- All bases that must be invertible at an auxiliary prime. -/
def Valid (r : ℕ) : Prop := (∀ i j, ¬ r ∣ Q.u i j) ∧ ∀ j, ¬ r ∣ Q.v j

def exclusion : ℕ := (∏ i, ∏ j, Q.u i j) * ∏ j, Q.v j

def excludedBound : ℕ := Nat.clog 2 p * (Q.k * Q.d + Q.d)

def budget : ℕ := Q.height + 2 + Q.excludedBound + 2

def source : Source p :=
  ⟨Q.exclusion, PrimeTable.searchLimit Q.budget, Q.height + 2⟩

/-- This reference list specifies the scan order without requiring the
list to be stored during execution. -/
def candidates : List ℕ :=
  (List.range (Q.source.bound + 1)).filter Q.source.accept

def primes : List ℕ := Q.candidates.take Q.source.quota

theorem valid_of_not_dvd (hr : ¬ r ∣ Q.exclusion) : Q.Valid r := by
  constructor
  · intro i j hd
    have hu : Q.u i j ∣ ∏ l, Q.u i l := dvd_prod_of_mem _ (mem_univ j)
    have hv : (∏ l, Q.u i l) ∣ ∏ t, ∏ l, Q.u t l := dvd_prod_of_mem _ (mem_univ i)
    exact hr (dvd_mul_of_dvd_left ((hd.trans hu).trans hv) _)
  · intro j hd
    have hv : Q.v j ∣ ∏ l, Q.v l := dvd_prod_of_mem _ (mem_univ j)
    exact hr (dvd_mul_of_dvd_right (hd.trans hv) _)

theorem mem_candidates :
    r ∈ Q.candidates ↔ r ≤ Q.source.bound ∧ r.Prime ∧ r ≠ 2 ∧ r ≠ p ∧ ¬r ∣ Q.exclusion := by
  simp only [candidates, List.mem_filter, List.mem_range, Nat.lt_succ_iff,
    PrimeStream.Source.accept, decide_eq_true_eq, Nat.prime_def_minFac]
  rfl

theorem primes_sorted : Q.primes.SortedLT :=
  ((List.pairwise_lt_range.filter Q.source.accept).take).sortedLT

theorem prime_spec (hr : r ∈ Q.primes) :
    r.Prime ∧ Odd r ∧ r ≠ p ∧ Q.Valid r ∧ r ≤ PrimeTable.searchLimit Q.budget := by
  obtain ⟨hle, hprime, htwo, hne, hdiv⟩ := Q.mem_candidates.mp (List.take_subset _ _ hr)
  exact ⟨hprime, hprime.odd_of_ne_two htwo, hne, Q.valid_of_not_dvd hdiv, hle⟩

section Supply

variable [Fact p.Prime]

theorem exclusion_pos : 0 < Q.exclusion :=
  mul_pos (prod_pos fun i _ => prod_pos fun j _ => (Q.u_bounds i j).1)
    (prod_pos fun j _ => (Q.v_bounds j).1)

theorem exclusion_le : Q.exclusion ≤ 2 ^ Q.excludedBound := by
  have hprod {k : ℕ} {f : Fin k → ℕ} {t : ℕ} (hf : ∀ i, f i ≤ t) :
      ∏ i, f i ≤ t ^ k := by
    simpa only [card_univ, Fintype.card_fin] using prod_le_pow_card univ f t (fun i _ => hf i)
  calc
    Q.exclusion ≤ (p ^ Q.d) ^ Q.k * p ^ Q.d :=
      Nat.mul_le_mul (hprod fun i => hprod fun j => (Q.u_bounds i j).2.le)
        (hprod fun j => (Q.v_bounds j).2.le)
    _ = p ^ (Q.k * Q.d + Q.d) := by rw [← pow_mul, mul_comm Q.d Q.k, pow_add]
    _ ≤ _ := by
      rw [excludedBound, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) p) _

theorem excluded_le : Q.exclusion.primeFactors.card ≤ Q.excludedBound := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ ∏ r ∈ Q.exclusion.primeFactors, r :=
      pow_card_le_prod _ _ _ (fun _ hr => (Nat.prime_of_mem_primeFactors hr).two_le)
    _ ≤ Q.exclusion := Nat.le_of_dvd Q.exclusion_pos (Nat.prod_primeFactors_dvd _)
    _ ≤ _ := Q.exclusion_le

theorem candidates_length : Q.height + 2 ≤ Q.candidates.length := by
  let bad := insert 2 (insert p Q.exclusion.primeFactors)
  let allPrimes := Nat.primesLE Q.source.bound
  have hbad : bad.card ≤ Q.excludedBound + 2 := by
    have h₁ := card_insert_le 2 (insert p Q.exclusion.primeFactors)
    have h₂ := card_insert_le p Q.exclusion.primeFactors
    have h₃ := Q.excluded_le
    unfold bad
    omega
  have hsub : allPrimes \ bad ⊆ Q.candidates.toFinset := by
    intro r hm
    obtain ⟨hr, hn⟩ := mem_sdiff.mp hm
    simp only [bad, mem_insert, not_or] at hn
    have hp := Nat.prime_of_mem_primesLE hr
    exact List.mem_toFinset.mpr (Q.mem_candidates.mpr
      ⟨Nat.le_of_mem_primesLE hr, hp, hn.1, hn.2.1,
        fun hdiv => hn.2.2 (hp.mem_primeFactors hdiv Q.exclusion_pos.ne')⟩)
  have htotal : Q.budget ≤ allPrimes.card := PrimeTable.primes_sufficient _
  have hnum : allPrimes.card ≤ (allPrimes \ bad).card + bad.card :=
    card_le_card_sdiff_add_card
  have hn : Q.candidates.Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hn]
  unfold budget at htotal
  exact (show Q.height + 2 ≤ (allPrimes \ bad).card by omega).trans (card_le_card hsub)

theorem primes_length : Q.primes.length = Q.height + 2 :=
  List.length_take.trans (min_eq_left Q.candidates_length)

/-- The two extra primes supply exactly the margin needed for the CRT correction. -/
theorem gap (hf : Q.Fits) : 4 * Q.lift < ∏ r ∈ Q.primes.toFinset, r := by
  calc
    4 * Q.lift < 4 * 2 ^ Q.height := Nat.mul_lt_mul_of_pos_left (Q.lift_lt hf) (by decide)
    _ = 2 ^ (Q.height + 2) := by rw [pow_add, mul_comm]; rfl
    _ = 2 ^ Q.primes.toFinset.card := by
      rw [List.toFinset_card_of_nodup Q.primes_sorted.nodup, Q.primes_length]
    _ ≤ _ := pow_card_le_prod _ _ _ fun _ hr =>
      (Q.prime_spec (List.mem_toFinset.mp hr)).1.two_le

end Supply

/-! ## The two scans -/

theorem fold_eq {α : Type*} (step : α → ℕ → α) (init : α) :
    Q.source.fold step init = Q.primes.foldl step init := by
  rw [PrimeStream.Source.fold, PrimeStream.foldFrom_eq, ← List.range_eq_range']
  rfl

theorem cofactors_eq (r : ℕ) :
    Q.source.cofactors r = CRT.scanCofactors Q.primes id r p := by
  rw [PrimeStream.Source.cofactors, Q.fold_eq]
  rfl

theorem stream_eq (b : ℕ → ℕ) (P : ℕ) :
    Q.source.stream b P = CRT.stream Q.primes id b P p := by
  rw [PrimeStream.Source.stream, PrimeStream.Source.scan, Q.fold_eq]
  simp_rw [Q.cofactors_eq]
  rfl

/-- Only the current residue, cofactor residues and fixed-point sums are needed. -/
def recover (b : ℕ → ℕ) : ℕ :=
  let S := Q.source
  S.stream b (Recover.scale S.quota)

def count (b : ℕ → ℕ) : ZMod p :=
  ((p - 1 : ℕ) : ZMod p)⁻¹ * (Q.recover b : ZMod p)

theorem recover_eq [Fact p.Prime] (hf : Q.Fits) {b : ℕ → ℕ}
    (hb : ∀ r ∈ Q.primes, b r ≡ Q.lift [MOD r]) :
    Q.recover b = Q.lift % p := by
  have hcop : Set.Pairwise (↑Q.primes.toFinset : Set ℕ) Nat.Coprime :=
    fun _ hi _ hj hne => (Nat.coprime_primes
      (Q.prime_spec (List.mem_toFinset.mp hi)).1
      (Q.prime_spec (List.mem_toFinset.mp hj)).1).mpr hne
  simp only [recover, Q.stream_eq]
  apply CRT.stream_eq_mod p Q.primes_sorted.nodup hcop (Q.gap hf) hb
  · unfold Recover.scale
    positivity
  · rw [Q.primes_length]
    exact Nat.le_pow_clog (by decide) _

theorem count_eq [Fact p.Prime] (hf : Q.Fits) {b : ℕ → ℕ}
    (hb : ∀ r ∈ Q.primes, b r ≡ Q.lift [MOD r]) :
    Q.count b = (BallSearch.count Q.g Q.B Q.C Q.k Q.N Q.h : ZMod p) := by
  rw [count, Q.recover_eq hf hb, ZMod.natCast_mod, lift]
  exact BallLift.lift_normalized Q.g Q.h Q.C hf.digits hf.radius

/-- A concrete near-linear prime search bound in the actual lift height. -/
theorem bound_le (hw : 0 < Q.W) :
    Q.source.bound ≤ 28 * (Nat.clog 2 Q.height + 4) * Q.height := by
  have hy := Q.y_pos
  have hm : Q.excludedBound ≤ Q.height := by
    have h₁ : Q.k * Q.d ≤ 2 * Q.k * Q.d * Q.W * Q.Y := by
      calc
        _ ≤ 2 * Q.k * Q.d := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 * Q.k * Q.d * Q.W := Nat.le_mul_of_pos_right _ hw
        _ ≤ _ := Nat.le_mul_of_pos_right _ hy
    exact (Nat.mul_le_mul_left (Nat.clog 2 p)
      (Nat.add_le_add h₁ (Nat.le_mul_of_pos_right Q.d hy))).trans (Nat.le_add_left _ _)
  have hh : 0 < Q.height := by unfold height BallLift.height; positivity
  have hk : Q.budget + 1 ≤ 7 * Q.height := by unfold budget; omega
  have hl : Nat.clog 2 (Q.budget + 1) ≤ Nat.clog 2 Q.height + 3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
    have := Nat.le_pow_clog (by decide : 1 < 2) Q.height
    omega
  calc
    Q.source.bound ≤ 4 * (Nat.clog 2 Q.height + 4) * (7 * Q.height) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hk
    _ = _ := by ring

/-- Dimension zero and radius zero have only the zero vector. -/
private theorem singleton (h : Q.k = 0 ∨ Q.N = 0) : ball Q.k Q.N = {0} := by
  ext x
  rw [IntegerBall.mem_ball, mem_singleton]
  constructor
  · intro hx
    funext i
    have hi := (IntegerBall.coord_sq_le x i).trans hx
    by_contra hn
    have hn' : x i ≠ 0 := hn
    have hp : 0 < (x i).natAbs ^ 2 := pow_pos (Int.natAbs_pos.mpr hn') _
    have := i.isLt
    omega
  · rintro rfl
    simp [IntegerBall.normSq]

/-- No Fourier estimates are requested for a singleton ball. -/
def answer (b : ℕ → ℕ) : ZMod p :=
  if Q.k = 0 ∨ Q.N = 0 then if Q.g ^ Q.C = Q.h then 1 else 0 else Q.count b

theorem answer_singleton (h : Q.k = 0 ∨ Q.N = 0) (b : ℕ → ℕ) :
    Q.answer b = (BallSearch.count Q.g Q.B Q.C Q.k Q.N Q.h : ZMod p) := by
  rw [answer, if_pos h, BallSearch.count, Q.singleton h, filter_singleton]
  by_cases he : Q.g ^ Q.C = Q.h <;> simp [IntegerBall.offset, he]

end Query

/-! ## Restrict the assumptions to bounded subproblems and the two search targets -/

variable {d : ℕ} {g h : (ZMod p)ˣ}

/-- The finite domain used by the search. In particular, extraction fixes
one coordinate before testing a subproblem and the order search targets one. -/
structure Needed (g h : (ZMod p)ˣ) (d : ℕ) (Q : Query p) : Prop where
  base : Q.g = g
  target : Q.h = h ∨ Q.h = 1
  axes_eq : Q.a = axes (Nat.clog 2 p)
  radix_eq : Q.B = ballBase (Nat.clog 2 p)
  digits_eq : Q.d = d
  branch : 2 ≤ Q.B
  center : Q.C.natAbs ≤ 2 ^ (9 * Nat.clog 2 p + 2)
  dim_pos : 0 < Q.k
  dim_lt : Q.k < Q.a
  radius_pos : 0 < Q.N
  radius_le : Q.N ≤ Q.a * Q.B ^ 2

theorem Needed.fits [Fact p.Prime] {Q : Query p} (hn : Needed g h d Q) (hd : 0 < d) :
    Q.Fits := by
  have hgap : (64 * Q.B) ^ Q.a < p := by
    rw [hn.radix_eq, hn.axes_eq]
    exact BallSearch.ballBase_safe (Fact.out : p.Prime).one_lt (hn.radix_eq ▸ hn.branch)
  exact ⟨hn.digits_eq.symm ▸ hd, hn.radius_le,
    IntegerBall.card_lt hn.branch hn.dim_lt.le hn.radius_le hgap⟩

theorem Needed.width_pos {Q : Query p} (hn : Needed g h d Q) : 0 < Q.W :=
  Nat.mul_pos (Nat.zero_lt_of_lt hn.dim_lt) (lt_of_lt_of_le (by decide) hn.branch)

theorem Needed.prime_le {Q : Query p} (hn : Needed g h d Q) (hr : r ∈ Q.primes) :
    r ≤ 28 * (Nat.clog 2 Q.height + 4) * Q.height :=
  (Q.prime_spec hr).2.2.2.2.trans (Q.bound_le hn.width_pos)

abbrev Provider (p : ℕ) := Query p → ℕ → ℕ

def Accurate (g h : (ZMod p)ˣ) (d : ℕ) (f : Provider p) : Prop :=
  ∀ Q, Needed g h d Q → ∀ r ∈ Q.primes, f Q r ≡ Q.lift [MOD r]

def counter (g : (ZMod p)ˣ) (d : ℕ) (f : Provider p) : BallSearch.ModCounter p :=
  let n := Nat.clog 2 p
  fun C k N v =>
    let Q : Query p := ⟨g, v, axes n, ballBase n, d, C, k, N⟩
    Q.answer (f Q)

def run (g h : (ZMod p)ˣ) (d : ℕ) (f : Provider p) : ℕ × Option ℕ :=
  BallSearch.run g h (counter g d f)

section Targets

open DLog.BallSearch

private theorem run_targets (g h : (ZMod p)ˣ) {f f' : ModCounter p}
    (he : ∀ C k N v, v = h ∨ v = 1 → f C k N v = f' C k N v) :
    BallSearch.run g h f = BallSearch.run g h f' := by
  have hscan (B k : ℕ) (C : ℤ) (N : ℕ) (v : (ZMod p)ˣ) (hv : v = h ∨ v = 1)
      (ts : List ℤ) :
      scanCounted (nonzero f) B k C N v ts = scanCounted (nonzero f') B k C N v ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [scanCounted, scanCounted, ih]
      have hm (C : ℤ) (N : ℕ) : nonzero f C k N v = nonzero f' C k N v :=
        congrArg (fun z : ZMod p => decide (z ≠ 0)) (he C k N v hv)
      rw [hm]
  have hex (a B : ℕ) (v : (ZMod p)ˣ) (hv : v = h ∨ v = 1)
      (k : ℕ) (C : ℤ) (N : ℕ) :
      extractCounted g a B (nonzero f) v k C N =
        extractCounted g a B (nonzero f') v k C N := by
    induction k generalizing C N with
    | zero => rfl
    | succ k ih =>
      rw [extractCounted, extractCounted, hscan _ _ _ _ v hv]
      dsimp only
      split <;> simp only [ih]
  have hm (M a B) : memberCounted g h M a B (nonzero f) =
      memberCounted g h M a B (nonzero f') := by
    unfold memberCounted
    exact congrArg (fun z => firstCounted z _) (funext fun _ => hex _ _ h (Or.inl rfl) _ _ _)
  have ho (M a B) : orderResults g M a B (nonzero f) =
      orderResults g M a B (nonzero f') := by
    unfold orderResults
    exact congrArg (fun z => List.map z _) (funext fun _ => hex _ _ 1 (Or.inr rfl) _ _ _)
  have hr (M a B) : orderCounted g M a B (nonzero f) =
      orderCounted g M a B (nonzero f') := by
    unfold orderCounted
    rw [ho]
  simp only [BallSearch.run, solveCounted, hm, hr]

end Targets

variable {f : Provider p}

/-- On the needed targets a correct local residue provider reproduces the
exact counts, including the shortcut for the singleton ball. -/
theorem counter_eq [Fact p.Prime] (hf : Accurate g h d f) (hd : 0 < d)
    (hB : 2 ≤ ballBase (Nat.clog 2 p))
    (C : ℤ) (hC : C.natAbs ≤ 2 ^ (9 * Nat.clog 2 p + 2))
    (k : ℕ) (hk : k < axes (Nat.clog 2 p)) (N : ℕ)
    (hN : N ≤ axes (Nat.clog 2 p) * ballBase (Nat.clog 2 p) ^ 2)
    (v : (ZMod p)ˣ) (hv : v = h ∨ v = 1) :
    counter g d f C k N v = (BallSearch.count g (ballBase (Nat.clog 2 p)) C k N v : ZMod p) := by
  let n := Nat.clog 2 p
  let Q : Query p := ⟨g, v, axes n, ballBase n, d, C, k, N⟩
  by_cases hs : k = 0 ∨ N = 0
  · exact Q.answer_singleton hs _
  have hn : Needed g h d Q := ⟨rfl, hv, rfl, rfl, rfl, hB, hC, by change 0 < k; omega,
    hk, by change 0 < N; omega, hN⟩
  change Q.answer (f Q) = _
  rw [Query.answer, if_neg (show ¬(Q.k = 0 ∨ Q.N = 0) from hs)]
  exact Q.count_eq (hn.fits hd) (hf Q hn)

/-- This equality preserves the actual query count as well as the answer. -/
theorem run_eq [Fact p.Prime] (hf : Accurate g h d f) (hd : 0 < d) :
    run g h d f = BallLift.run g h := by
  let n := Nat.clog 2 p
  let ref := BallLift.counter g (axes n) (ballBase n) (Cost.dimension n 4)
  let adjusted : BallSearch.ModCounter p :=
    fun C k N v => if v = h ∨ v = 1 then counter g d f C k N v else ref C k N v
  have hp := (Fact.out : p.Prime).one_lt
  have hn := Nat.clog_pos (by decide : 1 < 2) hp
  have hd' : 0 < Cost.dimension n 4 := by unfold n Cost.dimension Cost.ceilDigits; omega
  refine (run_targets g h (f := counter g d f) (f' := adjusted)
    (fun C k N v hv => (if_pos hv).symm)).trans ?_
  apply BallSearch.run_congr hp g h (F := adjusted) (F' := ref)
  intro hb C hC k hk N hN v
  apply congrArg (fun z : ZMod p => decide (z ≠ 0))
  by_cases hv : v = h ∨ v = 1
  · have he : ref C k N v = (BallSearch.count g (ballBase n) C k N v : ZMod p) :=
      BallLift.countsMod g _ _ hd' C k N v hk.le hN
    exact (if_pos hv).trans ((counter_eq hf hd hb C hC k hk N hN v hv).trans he.symm)
  · exact if_neg hv

theorem run_correct [Fact p.Prime] (hf : Accurate g h d f) (hd : 0 < d) :
    match (run g h d f).2 with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  rw [run_eq hf hd]
  exact BallLift.run_correct g h

end DLog.BallCRT
