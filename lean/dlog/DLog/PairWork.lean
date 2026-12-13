import DLog.PairPrimes
import DLog.PairTrace
import DLog.DigitPhase

/-!
# Counting the nested loops of the paired ball search

The index sets are the nonempty digit boxes, the paired exponential terms,
two common interpolation indices and one ball-shell index. For each query in
the search trace, the finite budget sums the resulting cardinalities over
all frequencies and the shifted-base prime table. The cubic scan allowance
is kept separate from the cost of evaluating products. An operation bound
is conditional on a per-unit bit cost, with no product-count hypothesis.
-/

namespace DLog.PairWork

open Finset Filter DLog.Cost DLog.DigitBoxes
open DLog.PairPrimes (dim axes baseX baseY limit table)
open DLog.PairProducts (bitSize lam cutoff count Term)
open DLog.PairLimit (height)

variable {p r N : ℕ}

/-! ## The digit prefix and sample indices -/

/-- Only the pivots with a nonzero endpoint digit contribute a box. -/
def active (p : ℕ) : Finset (Fin (dim p)) :=
  univ.filter fun i => 0 < FiniteField.digit (baseY p) (p - 1) i.val

def lengths (p : ℕ) (i : Fin (dim p)) : Fin (dim p) → ℕ :=
  DigitPhase.sideLength (baseY p) (p - 1) i

theorem baseY_pos (p : ℕ) : 0 < baseY p := by
  unfold baseY FiniteField.radix
  positivity

theorem active_iff (i : Fin (dim p)) :
    i ∈ active p ↔ (box (baseY p) (p - 1) i).Nonempty := by
  rw [active, mem_filter, and_iff_right (mem_univ i), ← not_iff_not,
    not_nonempty_iff_eq_empty, box_empty_iff (baseY_pos p)]
  omega

theorem active_card (hn : 9 ≤ Nat.clog 2 p) : (active p).card ≤ Nat.clog 2 p := by
  refine (card_le_univ _).trans ?_
  rw [Fintype.card_fin]
  exact (PairLimit.digits_bounds hn).2

theorem lengths_bounds {i : Fin (dim p)} (hi : i ∈ active p) (j : Fin (dim p)) :
    0 < lengths p i j ∧ lengths p i j ≤ baseY p := by
  obtain ⟨x,hx⟩ := (active_iff i).mp hi
  obtain ⟨l,u,h,hu,he⟩ := side_interval_of_mem (baseY_pos p) hx j
  rw [lengths, DigitPhase.sideLength_eq, he, Nat.card_Ico]
  omega

theorem prefix_split {α : Type*} [AddCommMonoid α] (hn : 9 ≤ Nat.clog 2 p)
    (f : (Fin (dim p) → ℕ) → α) :
    ∑ j ∈ range (p - 1), f (vec (dim p) (baseY p) j) =
      ∑ i ∈ active p, ∑ x ∈ box (baseY p) (p - 1) i, f x := by
  have hp : 0 < p := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hn
    norm_num at hn
  have hd : 0 < dim p := lt_of_lt_of_le (by decide) (PairLimit.digits_bounds hn).1
  have hu : p - 1 < baseY p ^ dim p :=
    (Nat.sub_lt hp (by decide : 0 < 1)).trans_le (FiniteField.radix_covers p hd)
  rw [sum_prefix_boxes (baseY_pos p) hu]
  symm
  refine sum_subset (subset_univ _) ?_
  intro i _ hi
  rw [not_nonempty_iff_eq_empty.mp (mt (active_iff i).mpr hi), sum_empty]

def damping (b d : ℕ) : ℕ := 8192 * lam b d + 1

def phase (b d : ℕ) : ℕ := 64 * cutoff b d + 1

/-- Each interpolation variable is common to all pairs in the product. -/
def repeats (b d N : ℕ) : ℕ := damping b d * phase b d * (N + 1)

/-- One indexed Gaussian-sum evaluation, including the real shell sample. -/
abbrev Sample (p r N : ℕ) :=
  (i : ↥(active p)) ×
    (Term (bitSize (Nat.clog 2 p) r) (lengths p i.val) ×
      Fin (damping (bitSize (Nat.clog 2 p) r) (dim p)) ×
      Fin (phase (bitSize (Nat.clog 2 p) r) (dim p)) × Fin (N + 1))

def frequency (p r N : ℕ) : ℕ :=
  let b := bitSize (Nat.clog 2 p) r
  ∑ i ∈ active p, count b (lengths p i) * repeats b (dim p) N

theorem sample_card (p r N : ℕ) : Fintype.card (Sample p r N) = frequency p r N := by
  unfold frequency
  dsimp only
  rw [Fintype.card_sigma,
    sum_subtype _ (p := fun i => i ∈ active p) (fun _ => Iff.rfl)]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.card_prod, Fintype.card_fin, PairProducts.card_group,
    PairProducts.card_quad, count, repeats, mul_assoc]

/-! ## Per-frequency bound -/

def maxRadius (p : ℕ) : ℕ := axes p * baseX p ^ 2

theorem radius_le (p : ℕ) : maxRadius p + 1 ≤ 2 ^ (4 * axes p) := by
  have hp : 0 < axes p := BallSearch.axes_pos _
  have h : maxRadius p ≤ 2 ^ (3 * axes p) := BallSearch.radius_sq_le _
  have h₂ : 0 < 2 ^ (3 * axes p) := by positivity
  calc
    maxRadius p + 1 ≤ 2 ^ (3 * axes p) * 2 := by omega
    _ = 2 ^ (3 * axes p + 1) := (pow_succ _ _).symm
    _ ≤ 2 ^ (4 * axes p) := Nat.pow_le_pow_right (by decide) (by omega)

theorem repeats_le (hn : 9 ≤ Nat.clog 2 p) (hr : r ≤ limit p) (hN : N ≤ maxRadius p) :
    repeats (bitSize (Nat.clog 2 p) r) (dim p) N ≤
      2 ^ (56 * axes p) * Nat.clog 2 p ^ 2 := by
  let n := Nat.clog 2 p
  let b := bitSize n r
  have hn' : 9 ≤ n := hn
  have hb : b ≤ 32 * n := (PairPrimes.bitSize_le hn hr).trans (by omega)
  have hl : lam b (dim p) ≤ 47 * n := PairProducts.lam_le hn hb
  have hc : cutoff b (dim p) ≤ 2 ^ 26 * n := PairProducts.cutoff_le hn hb
  have hd : damping b (dim p) ≤ 2 ^ 19 * n := by unfold damping; omega
  have ht : phase b (dim p) ≤ 2 ^ 33 * n := by unfold phase; omega
  have ha : 0 < axes p := BallSearch.axes_pos _
  have hs : N + 1 ≤ 2 ^ (4 * axes p) := (Nat.add_le_add_right hN 1).trans (radius_le p)
  refine (Nat.mul_le_mul (Nat.mul_le_mul hd ht) hs).trans ?_
  calc
    _ = 2 ^ (19 + 33 + 4 * axes p) * n ^ 2 := by rw [pow_add, pow_add]; ring
    _ ≤ 2 ^ (56 * axes p) * n ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- Abbreviation for the proved paired-product allowance. -/
def core (p : ℕ) : ℕ := PairLimit.products (Nat.clog 2 p) (2 ^ 59) 1

theorem frequency_le (hn : 9 ≤ Nat.clog 2 p) (hr : r ≤ limit p) (hN : N ≤ maxRadius p) :
    frequency p r N ≤ 2 ^ (56 * axes p) * Nat.clog 2 p ^ 3 * core p := by
  let n := Nat.clog 2 p
  let b := bitSize n r
  have h (i : Fin (dim p)) (hi : i ∈ active p) :
      count b (lengths p i) * repeats b (dim p) N ≤ core p * (2 ^ (56 * axes p) * n ^ 2) :=
    Nat.mul_le_mul (PairPrimes.count_le_scan hn hr _ (fun j => (lengths_bounds hi j).2))
      (repeats_le hn hr hN)
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (active_card hn)).trans_eq ?_
  unfold n
  ring

/-! ## The auxiliary-prime and frequency loops -/

/-- A prime rescan and primitive-root search, followed by all `r-1`
frequencies. Each frequency includes a fresh pass of length `r` for the
Fourier coefficient, plus every indexed Gaussian-sum evaluation. -/
def perPrime (p r N : ℕ) : ℕ :=
  1 + limit p ^ 2 + r ^ 2 + ∑ _ ∈ range (r - 1), (1 + r + frequency p r N)

/-- Scan once for the initial list, then rescan the eligible prime stream
once per modulus. The list in the expression specifies the mathematical sum. -/
def query (g : (ZMod p)ˣ) (z : PairTrace.Request (ZMod p)ˣ) : ℕ :=
  1 + limit p ^ 2 + ((table g z.target z.center z.rank).map fun r => perPrime p r z.radius).sum

private theorem scan_square (hn : 9 ≤ Nat.clog 2 p) :
    limit p ^ 2 ≤ Nat.clog 2 p ^ 8 * height p ^ 2 := by
  refine (Nat.pow_le_pow_left (PairPrimes.limit_le hn) 2).trans_eq ?_
  rw [mul_pow, ← pow_mul]

theorem perPrime_le (hn : 9 ≤ Nat.clog 2 p) (hr : r ≤ limit p) (hN : N ≤ maxRadius p) :
    perPrime p r N ≤
      2 ^ (56 * axes p) * Nat.clog 2 p ^ 9 * (height p ^ 2 + height p * core p) := by
  let n := Nat.clog 2 p
  let E := 2 ^ (56 * axes p)
  let H := height p
  let P := core p
  let U := E * n ^ 8 * (H ^ 2 + H * P)
  have hn' : 9 ≤ n := hn
  have hh : 0 < H := PairPrimes.height_pos p
  have he : 0 < E := by unfold E; positivity
  have hu : 0 < U :=
    Nat.mul_pos (Nat.mul_pos he (Nat.pow_pos (by omega : 0 < n)))
      ((Nat.pow_pos hh).trans_le (Nat.le_add_right _ _))
  have hs : limit p ^ 2 ≤ U := by
    refine (scan_square hn).trans ?_
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ he) (Nat.le_add_right _ _)
  have hr2 : r ^ 2 ≤ U := (Nat.pow_le_pow_left hr _).trans hs
  have hr1 : r ≤ U := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans hr2
  have hf : r * frequency p r N ≤ U := by
    refine (Nat.mul_le_mul (hr.trans (PairPrimes.limit_le hn)) (frequency_le hn hr hN)).trans ?_
    calc
      _ = E * n ^ 7 * (H * P) := by unfold E n H P; ring
      _ ≤ E * n ^ 8 * (H ^ 2 + H * P) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
          (Nat.le_add_left _ _)
  have hsum : (∑ _ ∈ range (r - 1), (1 + r + frequency p r N)) ≤ 3 * U := by
    rw [sum_const, card_range, smul_eq_mul]
    calc
      _ ≤ r * (1 + r + frequency p r N) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = r + r ^ 2 + r * frequency p r N := by ring
      _ ≤ 3 * U := by omega
  calc
    perPrime p r N ≤ 6 * U := by unfold perPrime; omega
    _ ≤ n * U := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by unfold U E n H P; ring

/-- Uniform per-query allowance. The cubic height term does not carry the
product multiplier. -/
def allowance (p : ℕ) : ℕ :=
  2 ^ (56 * axes p) * Nat.clog 2 p ^ 11 * (height p ^ 3 + height p ^ 2 * core p)

theorem query_le (hn : 9 ≤ Nat.clog 2 p) (g : (ZMod p)ˣ) (z : PairTrace.Request (ZMod p)ˣ)
    (hN : z.radius ≤ maxRadius p) : query g z ≤ allowance p := by
  let n := Nat.clog 2 p
  let E := 2 ^ (56 * axes p)
  let H := height p
  let P := core p
  let V := E * n ^ 9 * (H ^ 2 + H * P)
  let U := E * n ^ 10 * (H ^ 3 + H ^ 2 * P)
  let T := table g z.target z.center z.rank
  have hn' : 9 ≤ n := hn
  have hh : 0 < H := PairPrimes.height_pos p
  have he : 0 < E := by unfold E; positivity
  have hu : 0 < U :=
    Nat.mul_pos (Nat.mul_pos he (Nat.pow_pos (by omega : 0 < n)))
      ((Nat.pow_pos hh).trans_le (Nat.le_add_right _ _))
  have ht : T.length ≤ n * H := by
    have h : T.length ≤ H + 2 := PairPrimes.table_length_le _ _ _ _
    nlinarith
  have hs : limit p ^ 2 ≤ U := by
    refine (scan_square hn).trans ?_
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 8 ≤ 10)).trans
        (Nat.le_mul_of_pos_left _ he))
      ((Nat.pow_le_pow_right hh (by decide : 2 ≤ 3)).trans (Nat.le_add_right _ _))
  have hsum : (T.map fun r => perPrime p r z.radius).sum ≤ U := by
    refine (List.sum_le_card_nsmul _ V ?_).trans ?_
    · intro x hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      exact perPrime_le hn (PairPrimes.table_mem_limit _ _ _ hr) hN
    · rw [List.length_map, smul_eq_mul]
      refine (Nat.mul_le_mul_right _ ht).trans_eq ?_
      unfold U V
      ring
  calc
    query g z ≤ 3 * U := by
      change 1 + limit p ^ 2 + (T.map fun r => perPrime p r z.radius).sum ≤ 3 * U
      omega
    _ ≤ n * U := Nat.mul_le_mul_right _ (by omega)
    _ = allowance p := by unfold U E n H P allowance; ring

/-! ## From the actual query trace to the paired budget -/

/-- Allow for initialization, direct tests and every scheduled scan slot,
even if a particular candidate does not require a modular query. -/
def overhead (p : ℕ) : ℕ := 1 + 4 * axes p * baseX p + BallLimit.calls p

def units (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p) : ℕ :=
  overhead p + ((PairTrace.requests g h f).map (query g)).sum

theorem overhead_le (hn : 9 ≤ Nat.clog 2 p) : overhead p ≤ allowance p := by
  have hp : 0 < Nat.clog 2 p := by omega
  have hs := BallLimit.query_factor_le hp (BallLimit.calls_le p)
  rw [BallLimit.outer_eq_axes hp] at hs
  have hh : 0 < height p ^ 3 + height p ^ 2 * core p :=
    (Nat.pow_pos (PairPrimes.height_pos p)).trans_le (Nat.le_add_right _ _)
  exact hs.trans (((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right (axes p) (by decide : 18 ≤ 56))).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := 11) hp))).trans
    (Nat.le_mul_of_pos_right _ hh))

theorem units_le (hn : 9 ≤ Nat.clog 2 p) (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p) :
    units g h f ≤
      (1 + 4 * axes p * baseX p + (BallSearch.run g h f).1) * allowance p := by
  obtain ⟨hlen, hv⟩ := PairTrace.requests_spec g h f (by omega)
  have hsum : ((PairTrace.requests g h f).map (query g)).sum ≤
      (BallSearch.run g h f).1 * allowance p := by
    refine (List.sum_le_card_nsmul _ (allowance p) ?_).trans_eq ?_
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      exact query_le hn g z (hv z hz).2.2
    · rw [List.length_map, hlen, smul_eq_mul]
  rw [add_mul]
  exact Nat.add_le_add ((overhead_le hn).trans (Nat.le_mul_of_pos_left _ (by omega))) hsum

/-- A uniform bit-cost allowance per elementary charge, including an
arbitrary polynomial dependence on the squared radius. -/
def unitCost (p C c v : ℕ) : ℕ :=
  2 ^ (C * (axes p + dim p)) * Nat.clog 2 p ^ c * (maxRadius p + 1) ^ v

def work (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p) (C c v : ℕ) : ℕ :=
  units g h f * unitCost p C c v

theorem unitCost_le (hn : 9 ≤ Nat.clog 2 p) (C c v : ℕ) :
    unitCost p C c v ≤
      2 ^ ((5 * C + 4 * v) * axes p) * Nat.clog 2 p ^ c := by
  have hd : dim p ≤ 4 * axes p := PairLimit.digits_le_axes (by omega)
  have h : C * (axes p + dim p) ≤ C * (5 * axes p) :=
    Nat.mul_le_mul_left _ (by omega)
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))
    (Nat.pow_le_pow_left (radius_le p) v)).trans_eq ?_
  rw [mul_right_comm, ← pow_mul, ← pow_add,
    show C * (5 * axes p) + 4 * axes p * v = (5 * C + 4 * v) * axes p by ring]

theorem work_le (hn : 9 ≤ Nat.clog 2 p) (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p)
    (C c v : ℕ) :
    work g h f C c v ≤ PairLimit.charge p (5 * C + 4 * v + 56) (c + 11)
      (core p) (BallSearch.run g h f).1 := by
  refine (Nat.mul_le_mul (units_le hn g h f) (unitCost_le hn C c v)).trans_eq ?_
  unfold PairLimit.charge allowance
  dsimp only
  rw [BallLimit.outer_eq_axes (by omega), add_mul (5 * C + 4 * v) 56,
    pow_add 2 ((5 * C + 4 * v) * axes p) (56 * axes p), pow_add (Nat.clog 2 p) c 11]
  ac_rfl

/-- The integer work expression itself has the claimed asymptotic bound.
Every modular query is charged using its own prime table and radius. -/
theorem work_eventually (C c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p),
      (work g h f C c v : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * naturalScale p) := by
  filter_upwards [bit_length_tendsto.eventually_ge_atTop 9,
    PairLimit.of_le_run (5 * C + 4 * v + 56) (c + 11) (2 ^ 59) 1 hε] with p hn hp
  exact fun g h f => hp g h f (core p) _ le_rfl (work_le hn g h f C c v)

theorem of_le_run (C c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p) (t : ℕ),
      t ≤ work g h f C c v →
      (t : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * naturalScale p) := by
  filter_upwards [work_eventually C c v hε] with p hp
  exact fun g h f _ ht => (Nat.cast_le.mpr ht).trans (hp g h f)

/-- Specialization to any actual request at a large prime modulus. In
particular each table covers the lifted integer and each retained filter
box satisfies the term bound at the auxiliary prime's own bit size. -/
theorem request_spec [Fact p.Prime] (hn : 1024 ≤ Nat.clog 2 p)
    (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p)
    {z : PairTrace.Request (ZMod p)ˣ} (hz : z ∈ PairTrace.requests g h f) :
    let n := Nat.clog 2 p
    let T := table g z.target z.center z.rank
    PairTrace.Bounded n z ∧
    BallLift.lift g z.target (axes p) (baseX p) (dim p) z.center z.rank z.radius < 2 ^ height p ∧
    T.SortedLT ∧ T.length = height p + 2 ∧
    ∀ r ∈ T, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧
      PairPrimes.Valid g z.target z.center z.rank r ∧ bitSize n r ≤ 2 * n ∧
      ∀ i ∈ active p, Fintype.card (Term (bitSize n r) (lengths p i)) ≤ core p := by
  intro n T
  have hv := (PairTrace.requests_spec g h f (by omega)).2 z hz
  have hk : z.rank ≤ axes p := hv.2.1.le
  have hN : z.radius ≤ maxRadius p := hv.2.2
  have hs := PairPrimes.table_spec g z.target z.center hk
  refine ⟨hv, PairLimit.lift_lt_height g z.target z.center (by omega) hk hN,
    hs.1, hs.2.1, ?_⟩
  intro r hr
  obtain ⟨hp,ho,hne,hu,hl⟩ := hs.2.2 r hr
  refine ⟨hp,ho,hne,hu,PairPrimes.bitSize_le_double hn hl,?_⟩
  intro i hi
  rw [PairProducts.card_term]
  exact PairPrimes.count_le_scan (by omega) hl _ (fun j => (lengths_bounds hi j).2)

/-! ## Nonuniform bit costs at individual indices -/

/-- Include a charge for initialization, each scan pair, each primitive-root
search pair, each coefficient pass and each fully specified lattice sample. -/
abbrev PrimeEvent (p r N : ℕ) :=
  ((Unit ⊕ (Fin (limit p) × Fin (limit p))) ⊕ (Fin r × Fin r)) ⊕
    (Fin (r - 1) × ((Unit ⊕ Fin r) ⊕ Sample p r N))

/-- A query uses the particular shifted prime table for its target and center. -/
abbrev QueryEvent (g : (ZMod p)ˣ) (z : PairTrace.Request (ZMod p)ˣ) :=
  (Unit ⊕ (Fin (limit p) × Fin (limit p))) ⊕
    ((i : Fin (table g z.target z.center z.rank).length) ×
      PrimeEvent p ((table g z.target z.center z.rank).get i) z.radius)

/-- The list position distinguishes even identical repeated calls. -/
abbrev Event (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p) :=
  Fin (overhead p) ⊕ ((i : Fin (PairTrace.requests g h f).length) ×
    QueryEvent g ((PairTrace.requests g h f).get i))

theorem primeEvent_card (p r N : ℕ) : Fintype.card (PrimeEvent p r N) = perPrime p r N := by
  simp only [PrimeEvent, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit,
    Fintype.card_fin, sample_card, perPrime, sum_const, card_range, smul_eq_mul, sq]

private theorem sum_get {α : Type*} (xs : List α) (f : α → ℕ) :
    (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
  rw [← List.sum_ofFn, ← List.ofFn_getElem_eq_map]
  rfl

theorem queryEvent_card (g : (ZMod p)ˣ) (z : PairTrace.Request (ZMod p)ˣ) :
    Fintype.card (QueryEvent g z) = query g z := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_sigma, query, sq, ← sum_get]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => primeEvent_card _ _ _)

theorem event_card (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p) :
    Fintype.card (Event g h f) = units g h f := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, units, ← sum_get]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => queryEvent_card _ _)

/-- A separate bit-cost function may depend on the query, prime,
frequency, box, all node indices and all sign choices. -/
theorem sum_le_work (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p) (C c v : ℕ)
    (cost : Event g h f → ℕ) (hc : ∀ e, cost e ≤ unitCost p C c v) :
    ∑ e, cost e ≤ work g h f C c v := by
  refine (sum_le_card_nsmul _ _ _ (fun e _ => hc e)).trans_eq ?_
  rw [card_univ, event_card, smul_eq_mul, work]

/-- Only the per-index bit-cost estimate is assumed here. This does not
assert that a specific machine implementation satisfies that estimate. -/
theorem of_local_cost (C c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ (g h : (ZMod p)ˣ) (f : BallSearch.ModCounter p)
      (cost : Event g h f → ℕ), (∀ e, cost e ≤ unitCost p C c v) →
      ((∑ e, cost e : ℕ) : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * naturalScale p) := by
  filter_upwards [of_le_run C c v hε] with p hp
  exact fun g h f cost hc => hp g h f _ (sum_le_work g h f C c v cost hc)

end DLog.PairWork
