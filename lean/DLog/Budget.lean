import DLog.CostLimits
import DLog.PrimeTable
import DLog.BoxPrecision
import DLog.Expansion
import DLog.DigitBoxes

/-!
# A conditional bit-operation budget for the digit and lattice algorithm

One ordinary unit pays for at most `n^a` bit operations. This is an external
cost assumption for a bounded amount of bookkeeping, an arithmetic or numerical
step, an enumeration node, or one trial in a quadratic scan. The assumed cost
of one HKZ call in dimension at most `D` is `n^a C^D D^D`. Fixed factors may
be absorbed into `a` since `n ≥ 2`. The definitions are mathematical upper
bounds. They do not require computing a transcendental ceiling in an algorithm.

The coarse powers of `n` in the estimates serve only to establish the order
of the exponent. No sharp leading constant is inferred from this budget.
-/

namespace DLog.Budget

open DLog.Cost
open Filter Asymptotics

noncomputable section

variable {n d r a C c : ℕ}

/-- Upper endpoint for the candidate scan, including candidates later skipped. -/
def scanLimit (n d : ℕ) : ℕ := 140 * (n + 1) * H n d

def bitSize (n r : ℕ) : ℕ := n + Nat.clog 2 r

def base (n r : ℕ) : ℕ := 128 * (bitSize n r + 1)

def precision (n d r : ℕ) : ℕ := Precision.bits (bitSize n r) (2 * d)

def radius (n d r : ℕ) : ℝ := Real.sqrt (64 * (precision n d r : ℝ))

/-- Includes internal visits at every depth of the enumeration tree. -/
def nodes (n d r : ℕ) : ℕ :=
  let D := 2 * d
  let θ := max (Real.sqrt D) (radius n d r / Real.sqrt D)
  ⌈((D : ℝ) + 1) * Real.exp (Real.pi * D) * (2 * θ) ^ D⌉₊

/-- One setup, at most `D+1` HKZ reductions, then one enumeration. -/
def productUnits (n d r C : ℕ) : ℕ :=
  let D := 2 * d
  1 + (D + 1) * (C ^ D * D ^ D) + nodes n d r

/-- Setup and all retained Gaussian products for one positive frequency. -/
def frequencyUnits (n d r C : ℕ) : ℕ :=
  1 + base n r ^ (3 * (2 * d)) * productUnits n d r C

/-- A quadratic negative transform plus at most `r` positive frequencies. -/
def boxUnits (n d r C : ℕ) : ℕ :=
  r ^ 2 + r * frequencyUnits n d r C

/-- Rescan candidates for the CRT, construct a power table, and process all boxes. -/
def primeUnits (n d r C : ℕ) : ℕ :=
  scanLimit n d ^ 2 + r ^ 2 + d ^ 2 * boxUnits n d r C

/-- Initial setup and candidate search, then one pass over the selected moduli. -/
def prefixUnits (n d C : ℕ) (P : List ℕ) : ℕ :=
  1 + scanLimit n d ^ 2 + (P.map (fun r => primeUnits n d r C)).sum

/-- One full-prefix test and at most `n` bisections, charging `n^a` bits per unit. -/
def total (n d a C : ℕ) (P : List ℕ) : ℕ :=
  (n + 1) * prefixUnits n d C P * n ^ a

/-- A table is allowed to be shorter than the worst case. -/
def TableBound (n d : ℕ) (P : List ℕ) : Prop :=
  P.length ≤ H n d + 2 ∧ ∀ r ∈ P, r ≤ scanLimit n d

/-- The actual selected prime table meets both bounds. -/
theorem table_bound {p : ℕ} [Fact p.Prime] (g h : (ZMod p)ˣ)
    (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p) :
    TableBound (Nat.clog 2 p) d (PrimeTable.table g h d) := by
  obtain ⟨_, hlen, hspec⟩ := PrimeTable.table_spec g h d
  exact ⟨hlen.le, fun r hr => (hspec r hr).2.2.2.2.trans
    (PrimeTable.searchLimit_le p d hd hdn)⟩

theorem radius_sq (n d r : ℕ) :
    radius n d r ^ 2 = 64 * (Precision.bits (bitSize n r) (2 * d) : ℝ) :=
  Real.sq_sqrt (by positivity)

/-- The reduction and in-ball hypotheses are the same ones as in the enumeration proof.
The number of HKZ calls and the number of visited nodes are derived from that proof. -/
theorem run_bounds {A : Type*} {G : Enumeration.Reduction A} {x : A}
    {k : ℕ} {u v : List ℝ} {choices : List ℤ → Finset ℤ}
    (run : Enumeration.Run G x k u v) (hd : 0 < d) (hrank : (G.input x).length = 2 * d)
    (hw : Enumeration.InBall choices (v ++ Enumeration.dual u).reverse [] (-(radius n d r) ^ 2)) :
    k ≤ 2 * d + 1 ∧
    Enumeration.visits choices (v ++ Enumeration.dual u).reverse [] ≤ nodes n d r := by
  refine ⟨hrank ▸ run.steps_le, ?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (run.weighted_visits_le Box.gaussianMass hrank (by omega)
    (Real.sqrt_nonneg _) hw).trans (Nat.le_ceil _)

/-- Number of Gaussian products used by the actual finite expansion. -/
theorem products_le (hn : 2 ≤ n) (hr : 3 ≤ r) (J : ℕ) (L : Fin (2 * d) → ℕ)
    (hmax : ∀ i, L i ≤ 2 ^ bitSize n r) :
    (Box.products (bitSize n r) J L).card ≤ base n r ^ (3 * (2 * d)) := by
  have hlog : 2 ≤ Nat.clog 2 r := by
    by_contra! h
    have h' := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (show Nat.clog 2 r ≤ 1 by omega)
    norm_num at h'
    omega
  have hb : 4 ≤ bitSize n r := by unfold bitSize; omega
  exact Box.products_card_le hb J L hmax

/-- Uniform power bound for the entire tree, using the actual precision `λ`. -/
theorem nodes_le_base (hd : 0 < d) (hdn : d ≤ n) :
    nodes n d r ≤ base n r ^ (1 + 3 * (2 * d)) := by
  let D := 2 * d
  let m := base n r
  let θ := max (Real.sqrt D) (radius n d r / Real.sqrt D)
  have hD : 1 ≤ D := by unfold D; omega
  have hDb : D ≤ 2 * bitSize n r := by unfold D bitSize; omega
  have hm : 128 ≤ m := by unfold m base; omega
  have hDm : D + 1 ≤ m := by unfold m base; omega
  have hwidth : 2 * θ ≤ (m : ℝ) ^ 2 :=
    Precision.width_le_sq (by omega) hD hDm (Precision.bits_le_sq hDb) (radius_sq n d r)
  have hexp : Real.exp (Real.pi * D) ≤ (m : ℝ) ^ D := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _)
      (Precision.exp_pi_le.trans (by exact_mod_cast (show 81 ≤ m by omega))) _
  have hθ : 0 ≤ θ := le_max_of_le_left (Real.sqrt_nonneg _)
  change ⌈((D : ℝ) + 1) * Real.exp (Real.pi * D) * (2 * θ) ^ D⌉₊ ≤ m ^ (1 + 3 * D)
  rw [Nat.ceil_le, Nat.cast_pow]
  calc
    _ ≤ (m : ℝ) * m ^ D * ((m : ℝ) ^ 2) ^ D :=
      mul_le_mul (mul_le_mul (by exact_mod_cast hDm) hexp (Real.exp_nonneg _) (by positivity))
        (pow_le_pow_left₀ (by positivity) hwidth D) (by positivity) (by positivity)
    _ = _ := by
      rw [← pow_mul, pow_add, pow_one, mul_assoc, ← pow_add]
      congr 2
      ring

private theorem add_le_pow {x y k : ℕ} (hn : 2 ≤ n) (hx : x ≤ n ^ k) (hy : y ≤ n ^ k) :
    x + y ≤ n ^ (k + 1) := by
  rw [pow_succ]
  exact (Nat.add_le_add hx hy).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hn)

private theorem n_add_one_le_sq (hn : 2 ≤ n) : n + 1 ≤ n ^ 2 := by
  nlinarith

private theorem H_ge_two (hn : 2 ≤ n) (d : ℕ) : 2 ≤ H n d := by
  unfold H FiniteField.height
  omega

private theorem scan_pos (hn : 2 ≤ n) (d : ℕ) : 0 < scanLimit n d := by
  have h := H_ge_two hn d
  unfold scanLimit
  positivity

theorem scan_le (hn : 2 ≤ n) (d : ℕ) : scanLimit n d ≤ H n d * n ^ 10 := by
  have hc : 140 ≤ n ^ 8 := le_trans (by decide : 140 ≤ 2 ^ 8) (Nat.pow_le_pow_left hn _)
  unfold scanLimit
  rw [mul_comm _ (H n d), show (10 : ℕ) = 8 + 2 from rfl, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hc (n_add_one_le_sq hn))

/-- A candidate can have size exponential in `n`, but its bit length is linear. -/
theorem bitSize_le (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n) (hr : r ≤ scanLimit n d) :
    bitSize n r ≤ 19 * n := by
  have hceil : n ⌈/⌉ d ≤ n := (ceilDiv_le_iff_le_mul hd).mpr (Nat.le_mul_of_pos_left _ hd)
  have hell := (clog_bounds hn).2
  have hH : H n d ≤ 2 ^ (8 * n) :=
    (H_le_unbalanced hn hdn).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hscan : r ≤ 2 ^ (18 * n) := by
    calc
      r ≤ H n d * n ^ 10 := hr.trans (scan_le hn d)
      _ ≤ 2 ^ (8 * n) * (2 ^ n) ^ 10 :=
        Nat.mul_le_mul hH (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hscan
  unfold bitSize
  omega

theorem base_le (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n) (hr : r ≤ scanLimit n d) :
    base n r ≤ n ^ 13 := by
  have hb := bitSize_le hn hd hdn hr
  have hc : 2560 ≤ n ^ 12 := le_trans (by decide : 2560 ≤ 2 ^ 12) (Nat.pow_le_pow_left hn _)
  unfold base
  rw [show (13 : ℕ) = 12 + 1 from rfl, pow_succ]
  exact le_trans (by omega : 128 * (bitSize n r + 1) ≤ 2560 * n) (Nat.mul_le_mul_right n hc)

theorem precision_le (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n) (hr : r ≤ scanLimit n d) :
    precision n d r ≤ n ^ 26 := by
  have hDb : 2 * d ≤ 2 * bitSize n r := by unfold bitSize; omega
  calc
    precision n d r ≤ base n r ^ 2 := Precision.bits_le_sq hDb
    _ ≤ (n ^ 13) ^ 2 := Nat.pow_le_pow_left (base_le hn hd hdn hr) 2
    _ = _ := (pow_mul n 13 2).symm

theorem productUnits_le (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n) (hr : r ≤ scanLimit n d)
    (C : ℕ) : productUnits n d r C ≤ n ^ (15 + (C + 39) * (2 * d)) := by
  let D := 2 * d
  let k := 13 + (C + 39) * D
  have hn' : 0 < n := by omega
  have hm := base_le hn hd hdn hr
  have hD : D + 1 ≤ n ^ 13 := by
    refine le_trans ?_ hm
    unfold D base bitSize
    omega
  have hC : C ≤ n ^ C := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn C)
  have hhkz : (D + 1) * (C ^ D * D ^ D) ≤ n ^ k := by
    calc
      _ ≤ n ^ 13 * ((n ^ C) ^ D * (n ^ 13) ^ D) :=
        Nat.mul_le_mul hD (Nat.mul_le_mul (Nat.pow_le_pow_left hC D)
          (Nat.pow_le_pow_left ((Nat.le_succ _).trans hD) D))
      _ = n ^ (13 + (C + 13) * D) := by rw [← mul_pow, ← pow_add, ← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right hn' (Nat.add_le_add_left
        (Nat.mul_le_mul_right D (by omega : C + 13 ≤ C + 39)) _)
  have hnodes : nodes n d r ≤ n ^ k := by
    calc
      _ ≤ (n ^ 13) ^ (1 + 3 * D) :=
        (nodes_le_base hd hdn).trans (Nat.pow_le_pow_left hm _)
      _ = n ^ (13 + 39 * D) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right hn' (Nat.add_le_add_left
        (Nat.mul_le_mul_right D (by omega : 39 ≤ C + 39)) _)
  have hsum := add_le_pow hn (add_le_pow hn (Nat.one_le_pow k n hn') hhkz)
    (hnodes.trans (Nat.pow_le_pow_right hn' (Nat.le_succ k)))
  change 1 + (D + 1) * (C ^ D * D ^ D) + nodes n d r ≤ n ^ (15 + (C + 39) * D)
  rwa [show 15 + (C + 39) * D = k + 1 + 1 by unfold k; omega]

theorem frequencyUnits_le (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    (hr : r ≤ scanLimit n d) (C : ℕ) :
    frequencyUnits n d r C ≤ n ^ (16 + (C + 78) * (2 * d)) := by
  have hprod : base n r ^ (3 * (2 * d)) * productUnits n d r C ≤
      n ^ (15 + (C + 78) * (2 * d)) := by
    calc
      _ ≤ (n ^ 13) ^ (3 * (2 * d)) * n ^ (15 + (C + 39) * (2 * d)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (base_le hn hd hdn hr) _) (productUnits_le hn hd hdn hr C)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  unfold frequencyUnits
  rw [show 16 + (C + 78) * (2 * d) = 15 + (C + 78) * (2 * d) + 1 by omega]
  exact add_le_pow hn (Nat.one_le_pow _ _ (by omega)) hprod

theorem primeUnits_le (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n) (hr : r ≤ scanLimit n d)
    (C : ℕ) :
    primeUnits n d r C ≤ scanLimit n d ^ 2 * n ^ (20 + (C + 78) * (2 * d)) := by
  let m := scanLimit n d ^ 2
  let w := (C + 78) * (2 * d)
  have hn' : 0 < n := by omega
  have hr2 : r ^ 2 ≤ m := Nat.pow_le_pow_left hr _
  have hrm : r ≤ m := hr.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hbox : boxUnits n d r C ≤ m * n ^ (17 + w) := by
    calc
      _ ≤ m + m * n ^ (16 + w) :=
        Nat.add_le_add hr2 (Nat.mul_le_mul hrm (frequencyUnits_le hn hd hdn hr C))
      _ = m * (1 + n ^ (16 + w)) := by ring
      _ ≤ m * n ^ (17 + w) := by
        rw [show 17 + w = 16 + w + 1 by omega]
        exact Nat.mul_le_mul_left m (add_le_pow hn (Nat.one_le_pow _ _ hn') le_rfl)
  calc
    primeUnits n d r C ≤ m + m + n ^ 2 * (m * n ^ (17 + w)) :=
      Nat.add_le_add (Nat.add_le_add le_rfl hr2)
        (Nat.mul_le_mul (Nat.pow_le_pow_left hdn _) hbox)
    _ = m * (2 + n ^ (19 + w)) := by simp only [pow_add]; ring
    _ ≤ m * n ^ (20 + w) := by
      rw [show 20 + w = 19 + w + 1 by omega]
      exact Nat.mul_le_mul_left m
        (add_le_pow hn (hn.trans (Nat.le_self_pow (by omega) _)) le_rfl)

/-- A rescan only regenerates the table. No earlier frequency sums are charged again. -/
theorem prefixUnits_le (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    {P : List ℕ} (hP : TableBound n d P) (C : ℕ) :
    prefixUnits n d C P ≤
      n ^ 2 * H n d * (scanLimit n d ^ 2 * n ^ (20 + (C + 78) * (2 * d))) := by
  let w := scanLimit n d ^ 2 * n ^ (20 + (C + 78) * (2 * d))
  have hsum : (P.map (fun r => primeUnits n d r C)).sum ≤ P.length * w := by
    have h := List.sum_le_card_nsmul (P.map (fun r => primeUnits n d r C)) w (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact primeUnits_le hn hd hdn (hP.2 r hr) C)
    simpa using h
  have hm := scan_pos hn d
  have hscan : scanLimit n d ^ 2 ≤ w := Nat.le_mul_of_pos_right _ (by positivity)
  have hone : 1 ≤ w := (Nat.one_le_pow _ _ hm).trans hscan
  have hlen : 2 + P.length ≤ n ^ 2 * H n d := by
    have hH := H_ge_two hn d
    have hp := hP.1
    exact le_trans (by omega : 2 + P.length ≤ 4 * H n d)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2))
  calc
    prefixUnits n d C P ≤ w + w + P.length * w :=
      Nat.add_le_add (Nat.add_le_add hone hscan) hsum
    _ = (2 + P.length) * w := by ring
    _ ≤ _ := Nat.mul_le_mul_right w hlen

/-- A deliberately coarse coefficient sufficient for `n^(K d)`. -/
def K (a C : ℕ) : ℕ := a + 2 * C + 200

/-- The two scan powers and the number of primes account for the cubic power of `H`. -/
theorem total_le (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    {P : List ℕ} (hP : TableBound n d P) (a C : ℕ) :
    total n d a C P ≤ H n d ^ 3 * n ^ (K a C * d) := by
  let w := (C + 78) * (2 * d)
  have he : a + 44 + w ≤ K a C * d := by
    calc
      a + 44 + w ≤ (a + 44) * d + w := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hd) _
      _ = _ := by unfold w K; ring
  calc
    total n d a C P ≤
        n ^ 2 * (n ^ 2 * H n d * (scanLimit n d ^ 2 * n ^ (20 + w))) * n ^ a :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (n_add_one_le_sq hn) (prefixUnits_le hn hd hdn hP C))
    _ ≤ n ^ 2 * (n ^ 2 * H n d * ((H n d * n ^ 10) ^ 2 * n ^ (20 + w))) * n ^ a := by
      gcongr
      exact scan_le hn d
    _ = H n d ^ 3 * n ^ (a + 44 + w) := by simp only [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)

/-- Full budget with the actual table selected from the bases in the prime field. -/
def tableTotal {p : ℕ} (g h : (ZMod p)ˣ) (d a C : ℕ) : ℕ :=
  total (Nat.clog 2 p) d a C (PrimeTable.table g h d)

theorem tableTotal_le {p : ℕ} [Fact p.Prime] (g h : (ZMod p)ˣ)
    (hn : 2 ≤ Nat.clog 2 p) (hd : 0 < d) (hdn : d ≤ Nat.clog 2 p) (a C : ℕ) :
    tableTotal g h d a C ≤ H (Nat.clog 2 p) d ^ 3 * (Nat.clog 2 p) ^ (K a C * d) :=
  total_le hn hd hdn (table_bound g h hd hdn) a C

/-- Composing the budget with the balanced choice of the number of digits. -/
theorem balanced_total_le (hn : 2 ≤ n) (hc : 3 ≤ c) (hc' : c ≤ 8)
    {P : List ℕ} (hP : TableBound n (dimension n c) P) (a C : ℕ) :
    total n (dimension n c) a C P ≤ 2 ^ ((9 * 3 + 3 * K a C) * scale n) := by
  obtain ⟨hd, hdn⟩ := dimension_bounds hn c
  exact cost_le hn hc hc' (total_le hn hd hdn hP a C)

theorem balanced_tableTotal_le {p : ℕ} [Fact p.Prime] (g h : (ZMod p)ˣ)
    (hn : 2 ≤ Nat.clog 2 p) (hc : 3 ≤ c) (hc' : c ≤ 8) (a C : ℕ) :
    tableTotal g h (dimension (Nat.clog 2 p) c) a C ≤
      2 ^ ((9 * 3 + 3 * K a C) * scale (Nat.clog 2 p)) := by
  obtain ⟨hd, hdn⟩ := dimension_bounds hn c
  exact balanced_total_le hn hc hc' (table_bound g h hd hdn) a C

/-! ## From individual charges to the complete budget

These lists describe a mathematical record of the work. They need not be stored
during execution. Their elements are nonnegative bit costs. The `Valid`
predicates isolate local assumptions, without assuming a bound on the total.
-/

private theorem sum_bound {ι : Type*} {xs : List ι} {f : ι → ℕ} {k u : ℕ}
    (hx : xs.length ≤ k) (hf : ∀ x ∈ xs, f x ≤ u) : (xs.map f).sum ≤ k * u := by
  have h := List.sum_le_card_nsmul (xs.map f) u (by
    intro y hy
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hy
    exact hf x hx')
  exact le_trans (by simpa using h : (xs.map f).sum ≤ xs.length * u) (Nat.mul_le_mul_right u hx)

private theorem charges_bound {xs : List ℕ} {k u : ℕ}
    (hx : xs.length ≤ k) (hf : ∀ x ∈ xs, x ≤ u) : xs.sum ≤ k * u := by
  simpa using sum_bound (f := id) hx hf

structure ProductTrace where
  setup : ℕ
  reductions : List ℕ
  visits : List ℕ

def ProductTrace.cost (t : ProductTrace) : ℕ := t.setup + t.reductions.sum + t.visits.sum

/-- External bit costs, separated from the geometric bounds on the number of calls. -/
def ProductTrace.LocalCosts (t : ProductTrace) (n d a C : ℕ) : Prop :=
  t.setup ≤ n ^ a ∧
  (∀ x ∈ t.reductions, x ≤ n ^ a * C ^ (2 * d) * (2 * d) ^ (2 * d)) ∧
  (∀ x ∈ t.visits, x ≤ n ^ a)

def ProductTrace.Valid (t : ProductTrace) (n d r a C : ℕ) : Prop :=
  t.LocalCosts n d a C ∧ t.reductions.length ≤ 2 * d + 1 ∧ t.visits.length ≤ nodes n d r

theorem ProductTrace.valid_of_run {A : Type*} {G : Enumeration.Reduction A} {x : A}
    {k : ℕ} {u v : List ℝ} {choices : List ℤ → Finset ℤ} {t : ProductTrace}
    (hc : t.LocalCosts n d a C) (run : Enumeration.Run G x k u v) (hd : 0 < d)
    (hrank : (G.input x).length = 2 * d)
    (hw : Enumeration.InBall choices (v ++ Enumeration.dual u).reverse [] (-(radius n d r) ^ 2))
    (hk : t.reductions.length ≤ k)
    (hv : t.visits.length ≤ Enumeration.visits choices (v ++ Enumeration.dual u).reverse []) :
    t.Valid n d r a C := by
  obtain ⟨hk', hv'⟩ := run_bounds run hd hrank hw
  exact ⟨hc, hk.trans hk', hv.trans hv'⟩

theorem ProductTrace.cost_le {t : ProductTrace} (h : t.Valid n d r a C) :
    t.cost ≤ productUnits n d r C * n ^ a := by
  obtain ⟨⟨hs, hk, hv⟩, hk', hv'⟩ := h
  refine le_trans (Nat.add_le_add (Nat.add_le_add hs (charges_bound hk' hk))
    (charges_bound hv' hv)) ?_
  unfold productUnits
  dsimp only
  exact le_of_eq (by ring)

structure FrequencyTrace where
  setup : ℕ
  products : List ProductTrace

def FrequencyTrace.cost (t : FrequencyTrace) : ℕ :=
  t.setup + (t.products.map ProductTrace.cost).sum

def FrequencyTrace.Valid (t : FrequencyTrace) (n d r a C : ℕ) : Prop :=
  t.setup ≤ n ^ a ∧ t.products.length ≤ base n r ^ (3 * (2 * d)) ∧
    ∀ x ∈ t.products, x.Valid n d r a C

theorem FrequencyTrace.valid_of_expansion {t : FrequencyTrace} (hn : 2 ≤ n) (hr : 3 ≤ r)
    (J : ℕ) (L : Fin (2 * d) → ℕ) (hmax : ∀ i, L i ≤ 2 ^ bitSize n r)
    (hs : t.setup ≤ n ^ a) (hp : t.products.length ≤ (Box.products (bitSize n r) J L).card)
    (ht : ∀ x ∈ t.products, x.Valid n d r a C) :
    t.Valid n d r a C :=
  ⟨hs, hp.trans (products_le hn hr J L hmax), ht⟩

theorem FrequencyTrace.cost_le {t : FrequencyTrace} (h : t.Valid n d r a C) :
    t.cost ≤ frequencyUnits n d r C * n ^ a := by
  obtain ⟨hs, hp, ht⟩ := h
  refine le_trans (Nat.add_le_add hs (sum_bound hp (fun x hx => ProductTrace.cost_le (ht x hx)))) ?_
  unfold frequencyUnits
  exact le_of_eq (by ring)

structure BoxTrace where
  negative : List ℕ
  positive : List FrequencyTrace

def BoxTrace.cost (t : BoxTrace) : ℕ :=
  t.negative.sum + (t.positive.map FrequencyTrace.cost).sum

def BoxTrace.Valid (t : BoxTrace) (n d r a C : ℕ) : Prop :=
  t.negative.length ≤ r ^ 2 ∧ (∀ y ∈ t.negative, y ≤ n ^ a) ∧
    t.positive.length ≤ r ∧ ∀ x ∈ t.positive, x.Valid n d r a C

theorem BoxTrace.cost_le {t : BoxTrace} (h : t.Valid n d r a C) :
    t.cost ≤ boxUnits n d r C * n ^ a := by
  obtain ⟨hn, hw, hp, ht⟩ := h
  refine le_trans (Nat.add_le_add (charges_bound hn hw)
    (sum_bound hp (fun x hx => FrequencyTrace.cost_le (ht x hx)))) ?_
  unfold boxUnits
  exact le_of_eq (by ring)

structure PrimeTrace where
  rescan : List ℕ
  powers : List ℕ
  boxes : List BoxTrace

def PrimeTrace.cost (t : PrimeTrace) : ℕ :=
  t.rescan.sum + t.powers.sum + (t.boxes.map BoxTrace.cost).sum

def PrimeTrace.Valid (t : PrimeTrace) (n d r a C : ℕ) : Prop :=
  t.rescan.length ≤ scanLimit n d ^ 2 ∧ (∀ y ∈ t.rescan, y ≤ n ^ a) ∧
  t.powers.length ≤ r ^ 2 ∧ (∀ y ∈ t.powers, y ≤ n ^ a) ∧
  t.boxes.length ≤ d ^ 2 ∧ ∀ x ∈ t.boxes, x.Valid n d r a C

theorem PrimeTrace.valid_of_boxes {t : PrimeTrace} (B U V : ℕ)
    (hr : t.rescan.length ≤ scanLimit n d ^ 2) (hr' : ∀ y ∈ t.rescan, y ≤ n ^ a)
    (hp : t.powers.length ≤ r ^ 2) (hp' : ∀ y ∈ t.powers, y ≤ n ^ a)
    (hb : t.boxes.length ≤ (DigitBoxes.activePairs d B U V).card)
    (ht : ∀ x ∈ t.boxes, x.Valid n d r a C) : t.Valid n d r a C :=
  ⟨hr, hr', hp, hp', hb.trans (DigitBoxes.card_activePairs_le d B U V), ht⟩

theorem PrimeTrace.cost_le {t : PrimeTrace} (h : t.Valid n d r a C) :
    t.cost ≤ primeUnits n d r C * n ^ a := by
  obtain ⟨hr, hr', hp, hp', hb, ht⟩ := h
  refine le_trans (Nat.add_le_add (Nat.add_le_add (charges_bound hr hr') (charges_bound hp hp'))
    (sum_bound hb (fun x hx => BoxTrace.cost_le (ht x hx)))) ?_
  unfold primeUnits
  exact le_of_eq (by ring)

structure PrefixTrace where
  setup : ℕ
  search : List ℕ
  atPrime : ℕ → PrimeTrace

def PrefixTrace.cost (P : List ℕ) (t : PrefixTrace) : ℕ :=
  t.setup + t.search.sum + (P.map (fun r => (t.atPrime r).cost)).sum

def PrefixTrace.Valid (t : PrefixTrace) (n d a C : ℕ) (P : List ℕ) : Prop :=
  t.setup ≤ n ^ a ∧ t.search.length ≤ scanLimit n d ^ 2 ∧ (∀ y ∈ t.search, y ≤ n ^ a) ∧
    ∀ r ∈ P, (t.atPrime r).Valid n d r a C

theorem PrefixTrace.cost_le {P : List ℕ} {t : PrefixTrace} (h : t.Valid n d a C P) :
    t.cost P ≤ prefixUnits n d C P * n ^ a := by
  obtain ⟨hs, hk, hk', ht⟩ := h
  have hsum :
      (P.map (fun r => (t.atPrime r).cost)).sum ≤
        (P.map (fun r => primeUnits n d r C * n ^ a)).sum :=
    List.sum_le_sum fun r hr => PrimeTrace.cost_le (ht r hr)
  rw [List.sum_map_mul_right P (fun r => primeUnits n d r C)] at hsum
  refine le_trans (Nat.add_le_add (Nat.add_le_add hs (charges_bound hk hk')) hsum) ?_
  unfold prefixUnits
  exact le_of_eq (by ring)

/-- All local charges satisfy the stated bounds, with at most `n+1` prefix queries. -/
def ValidTrace (T : List PrefixTrace) (n d a C : ℕ) (P : List ℕ) : Prop :=
  T.length ≤ n + 1 ∧ ∀ t ∈ T, t.Valid n d a C P

def traceCost (P : List ℕ) (T : List PrefixTrace) : ℕ := (T.map (PrefixTrace.cost P)).sum

theorem traceCost_le {P : List ℕ} {T : List PrefixTrace} (ht : ValidTrace T n d a C P) :
    traceCost P T ≤ total n d a C P := by
  rw [total, mul_assoc]
  exact sum_bound ht.1 (fun t h => PrefixTrace.cost_le (ht.2 t h))

/-! ## Query counts and the final implication -/

/-- Record the actual midpoint queries together with the output of bisection. -/
def bisectLog (count : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ × ℕ
  | 0, _, hi => ([], hi)
  | k + 1, lo, hi =>
    let mid := (lo + hi) / 2
    let next := if count mid = 0 then bisectLog count k mid hi else bisectLog count k lo mid
    (mid :: next.1, next.2)

theorem bisectLog_spec (count : ℕ → ℕ) (k lo hi : ℕ) :
    (bisectLog count k lo hi).1.length = k ∧
      (bisectLog count k lo hi).2 = FiniteField.bisect count k lo hi := by
  induction k generalizing lo hi with
  | zero => simp [bisectLog, FiniteField.bisect]
  | succ k ih =>
    rw [bisectLog, FiniteField.bisect]
    by_cases h : count ((lo + hi) / 2) = 0
    · simpa only [h, if_true, List.length_cons, Nat.succ.injEq] using ih ((lo + hi) / 2) hi
    · simpa only [if_neg h, List.length_cons, Nat.succ.injEq] using ih lo ((lo + hi) / 2)

/-- The full test is the only query when the solution set is empty. -/
def solveLog (p : ℕ) (count : ℕ → ℕ) : List ℕ × Option ℕ :=
  if count (p - 1) = 0 then ([p - 1], none)
  else
    let b := bisectLog count (Nat.clog 2 p) 0 (p - 1)
    ((p - 1) :: b.1, some (b.2 - 1))

theorem solveLog_spec (p : ℕ) (count : ℕ → ℕ) :
    (solveLog p count).1.length ≤ Nat.clog 2 p + 1 ∧
      (solveLog p count).2 = FiniteField.solve p count := by
  unfold solveLog FiniteField.solve
  obtain ⟨hlen, hres⟩ := bisectLog_spec count (Nat.clog 2 p) 0 (p - 1)
  by_cases h : count (p - 1) = 0 <;> simp [h, hlen, hres]

theorem validTrace_of_log {p : ℕ} {P : List ℕ} (count : ℕ → ℕ) (record : ℕ → PrefixTrace)
    (hc : ∀ U ∈ (solveLog p count).1, (record U).Valid (Nat.clog 2 p) d a C P) :
    ValidTrace ((solveLog p count).1.map record) (Nat.clog 2 p) d a C P := by
  refine ⟨by rw [List.length_map]; exact (solveLog_spec p count).1, ?_⟩
  intro t ht
  obtain ⟨U, hU, rfl⟩ := List.mem_map.mp ht
  exact hc U hU

theorem traceCost_balanced (hn : 2 ≤ n) (hc : 3 ≤ c) (hc' : c ≤ 8)
    {P : List ℕ} {T : List PrefixTrace} (hP : TableBound n (dimension n c) P)
    (ht : ValidTrace T n (dimension n c) a C P) :
    traceCost P T ≤ 2 ^ ((9 * 3 + 3 * K a C) * scale n) :=
  (traceCost_le ht).trans (balanced_total_le hn hc hc' hP a C)

/-- Coarse constant in front of `√(n log₂ n)`. -/
def exponentFactor (a C : ℕ) : ℝ := ((9 * 3 + 3 * K a C : ℕ) : ℝ) * 3

theorem total_le_real (hn : 2 ≤ n) (hc : 3 ≤ c) (hc' : c ≤ 8)
    {P : List ℕ} (hP : TableBound n (dimension n c) P) (a C : ℕ) :
    (total n (dimension n c) a C P : ℝ) ≤ (2 : ℝ) ^ (exponentFactor a C * X n) := by
  obtain ⟨hd, hdn⟩ := dimension_bounds hn c
  exact cost_le_real hn hc hc' (total_le hn hd hdn hP a C)

/-- For fixed cost parameters, the bound is uniform over the field elements and over
all large prime moduli. Here `naturalScale p = √(ln p · ln ln p)`. -/
theorem tableTotal_eventually (hc : 3 ≤ c) (hc' : c ≤ 8) (a C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g h : (ZMod p)ˣ,
      (tableTotal g h (dimension (Nat.clog 2 p) c) a C : ℝ) ≤
        Real.exp ((exponentFactor a C + ε) * naturalScale p) := by
  have hlim := scale_conversion.const_mul (exponentFactor a C)
  rw [mul_one] at hlim
  filter_upwards [bit_length_tendsto.eventually_ge_atTop 2,
    scale_conversion.eventually_const_lt zero_lt_one,
    hlim.eventually_lt_const (lt_add_of_pos_right _ hε)] with p hn hpos he
  intro hp g h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd, hdn⟩ := dimension_bounds hn c
  refine (total_le_real hn hc hc' (table_bound g h hd hdn) a C).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  have hs : 0 < naturalScale p := by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) ?_
    intro hz
    rw [← hz, div_zero] at hpos
    exact lt_irrefl _ hpos
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he.le hs.le)
  rw [mul_assoc (exponentFactor a C), div_mul_cancel₀ _ hs.ne']
  ring

/-- Local cost assumptions suffice for the same uniform subexponential bound on the
sum of the recorded charges. No global time bound on the record is assumed. -/
theorem traceCost_eventually (hc : 3 ≤ c) (hc' : c ≤ 8) (a C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (T : List PrefixTrace),
      let n := Nat.clog 2 p
      let d := dimension n c
      let P := PrimeTable.table g h d
      ValidTrace T n d a C P →
      (traceCost P T : ℝ) ≤ Real.exp ((exponentFactor a C + ε) * naturalScale p) := by
  filter_upwards [tableTotal_eventually hc hc' a C hε] with p hp
  intro hprime g h T
  dsimp only
  intro ht
  exact (Nat.cast_le.mpr (traceCost_le ht)).trans (hp hprime g h)

theorem bisectLog_queries (count : ℕ → ℕ) (k : ℕ) {p lo hi : ℕ}
    (hlo : lo < p) (hhi : hi < p) :
    ∀ U ∈ (bisectLog count k lo hi).1, U < p := by
  induction k generalizing lo hi with
  | zero => simp [bisectLog]
  | succ k ih =>
    have hmid : (lo + hi) / 2 < p := by omega
    rw [bisectLog]
    intro U hU
    rcases List.mem_cons.mp hU with rfl | ht
    · exact hmid
    · split at ht
      · exact ih hmid hhi U ht
      · exact ih hlo hmid U ht

theorem solveLog_queries {p : ℕ} (hp : 0 < p) (count : ℕ → ℕ) :
    ∀ U ∈ (solveLog p count).1, U < p := by
  have hM : p - 1 < p := by omega
  unfold solveLog
  split
  · simpa using hM
  · intro U hU
    rcases List.mem_cons.mp hU with rfl | ht
    · exact hM
    · exact bisectLog_queries count _ hp hM U ht

/-- Correctness and the cost of the same prefix queries. Besides the count
specification, only the local accounting assumptions for a single prefix are
required. The validity of those charges for a machine implementation remains
an external premise. -/
theorem solve_with_budget (hc : 3 ≤ c) (hc' : c ≤ 8) (a C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (count : ℕ → ℕ) (record : ℕ → PrefixTrace),
      let n := Nat.clog 2 p
      let d := dimension n c
      let P := PrimeTable.table g h d
      (∀ U < p, count U = FiniteField.prefixCount g h U) →
      (∀ U < p, (record U).Valid n d a C P) →
      (match (solveLog p count).2 with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
      (traceCost P ((solveLog p count).1.map record) : ℝ) ≤
        Real.exp ((exponentFactor a C + ε) * naturalScale p) := by
  filter_upwards [traceCost_eventually hc hc' a C hε] with p hp
  intro hprime g h count record
  dsimp only
  intro hcount hrecord
  let _ : Fact p.Prime := ⟨hprime⟩
  constructor
  · rw [(solveLog_spec p count).2]
    exact FiniteField.solve_correct g h hcount
  · exact hp hprime g h _ (validTrace_of_log count record
      (fun U hU => hrecord U (solveLog_queries hprime.pos count U hU)))

end

end DLog.Budget
