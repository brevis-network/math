import DLog.Polyspace.PrefixBlocks

/-!
# A finite supply of auxiliary roots for digit prefixes

The digit bases all have a nonzero coefficient below the field cardinality.
Counting their reductions and averaging over shifts gives a uniform supply
of primes. The shift preserves both the field problem and the exact
integer digit bases. The final quota absorbs the added coefficient height
for the entire search interval.
-/

namespace PrefixBlocks
open Polynomial Finset LiftedFilter
open scoped Classical
noncomputable section
variable {p m : ℕ}

/-! ## Supply of simultaneous roots for the actual digit bases -/

namespace Input
variable (I : Input p m)

/-- Index all d² bilinear and d linear digit bases without deduplication. -/
abbrev Locations := Option (Fin I.d) × Fin I.d

def polynomial (a : I.Locations) := I.digitBase a.1 a.2

def sites := I.d^2 + I.d

theorem sites_eq : (univ : Finset I.Locations).card = I.sites := by
  unfold Locations
  rw [card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, sites]
  ring

/-- The base polynomial has a nonzero coefficient strictly below Q. -/
theorem base_bounds [Fact p.Prime] (a : I.Locations) :
    (I.polynomial a).natDegree < m ∧
      ∃ j, (I.polynomial a).coeff j ≠ 0 ∧ ((I.polynomial a).coeff j).natAbs < p^m := by
  let _ : Fact (1 < p^m) := ⟨I.size_gt_one⟩
  let _ : Fact (Irreducible I.residue) := ⟨I.residue_irreducible⟩
  have hs : I.project (I.source a.1) ≠ 0 := by
    cases a.1 with
    | none => exact left_ne_zero_of_mul_eq_one I.inverse
    | some i =>
      rw [source, map_pow]
      exact pow_ne_zero _ I.base
  have hn : I.polynomial a ≠ 0 := by
    intro h
    have hz : I.project (Digits.read I.lifted (I.polynomial a)) ≠ 0 := by
      rw [polynomial, digitBase, Digits.read_rep, map_pow, map_pow]
      exact pow_ne_zero _ (pow_ne_zero _ hs)
    exact hz (by rw [h, map_zero, map_zero])
  have hd : (I.polynomial a).degree < I.lifted.natDegree :=
    Digits.rep_degree (I.monic.map _) _
  rw [I.lifted_degree] at hd
  let j := (I.polynomial a).natDegree
  have hh : 0 ≤ (I.polynomial a).coeff j ∧ (I.polynomial a).coeff j < (p^m : ℕ) :=
    Digits.rep_bounds (I.monic.map _) _ _
  refine ⟨(natDegree_lt_iff_degree_lt hn).mpr hd, j, leadingCoeff_ne_zero.mpr hn, ?_⟩
  omega

def shifted (b : ℕ) : ℤ[X] := I.F - C ((b : ℤ)*(p^m : ℕ))

/-- A shift leaves the entire lifted polynomial algebra unchanged. -/
theorem lift_shift (b : ℕ) :
    (I.shifted b).map (Int.castRingHom (ZMod (p^m))) = I.lifted := by
  rw [shifted, Polynomial.map_sub, map_C, _root_.map_mul, map_natCast, map_natCast,
    ZMod.natCast_self, mul_zero, C_0, sub_zero]

/-- A usable root simultaneously preserves every digit base. -/
def usableRoot (F : ℤ[X]) {r : ℕ} (t : ZMod r) : Prop :=
  (∀ a b, (I.digitBase a b).eval₂ (Int.castRingHom (ZMod r)) t ≠ 0) ∧
    F.eval₂ (Int.castRingHom (ZMod r)) t = 0

def usable (F : ℤ[X]) (r : ℕ) : Prop := ∃ t : ZMod r, I.usableRoot F t

theorem good_iff (b r : ℕ) [Fact r.Prime] :
    Blocks.Supply.good I.F (∏ a, I.polynomial a) (p^m) b r ↔ I.usable (I.shifted b) r := by
  rw [Blocks.Supply.good_iff]
  refine exists_congr fun t => and_congr_left' ?_
  constructor
  · exact fun h a b => h (a,b) (mem_univ _)
  · exact fun h a _ => h a.1 a.2

/-- Any given set of sufficiently large primes admits a common shift
retaining a quantified fraction, after accounting for the bases. -/
theorem average [Fact p.Prime] {R : ℕ} (hr : 0 < R) (S : Finset ℕ)
    (pr : ∀ r ∈ S, r.Prime) (le : ∀ r ∈ S, r ≤ R)
    (other : ∀ r ∈ S, r ≠ p) (large : ∀ r ∈ S, 2*(I.sites*(m-1)) ≤ r) :
    ∃ b < R, S.card ≤ I.sites*Nat.clog 2 (p^m) +
      4*m*(S.filter (I.usable (I.shifted b))).card := by
  have ok (r : ℕ) (h : r ∈ S) : ¬r ∣ p^m :=
    fun hdiv => other r h (Nat.dvd_prime (Fact.out : p.Prime) |>.mp
      ((pr r h).dvd_of_dvd_pow hdiv) |>.resolve_left (pr r h).ne_one)
  have h := Blocks.Supply.average (s := univ) (U := I.polynomial) (n := Nat.clog 2 (p^m))
    I.monic (I.degree_eq.symm ▸ I.hm) hr pr le ok
    (fun a _ => (I.base_bounds a).1.trans_eq I.degree_eq.symm)
    (fun r h => by rw [sites_eq, I.degree_eq]; exact large r h)
    (fun a _ => by
      obtain ⟨j,hj,ht⟩ := (I.base_bounds a).2
      exact ⟨j,hj,ht.trans_le (Nat.le_pow_clog (by decide) _)⟩)
  obtain ⟨b,hb,hsize⟩ := h
  refine ⟨b,hb,?_⟩
  have eq : (S.filter fun r => Blocks.Supply.good I.F (∏ a, I.polynomial a) (p^m) b r) =
      S.filter (I.usable (I.shifted b)) := by
    refine filter_congr fun r hr => ?_
    let _ : Fact r.Prime := ⟨pr r hr⟩
    exact I.good_iff b r
  rwa [sites_eq, I.degree_eq, eq] at hsize

/-- A finite bound for obtaining at least k usable primes after a shift. -/
def searchLimit (k : ℕ) :=
  DLog.PrimeTable.searchLimit (I.sites*Nat.clog 2 (p^m) + 4*m*k + 2*(I.sites*(m-1)) + 2)

/-- The available shift and the usable primes lie in one explicit finite
interval. Each prime is odd and differs from the residue characteristic. -/
theorem supply [Fact p.Prime] (k : ℕ) :
    ∃ b < I.searchLimit k, ∃ S : Finset ℕ, k ≤ S.card ∧
      ∀ r ∈ S, r.Prime ∧ Odd r ∧ r ≠ p ∧ r ≤ I.searchLimit k ∧ I.usable (I.shifted b) r := by
  let R := I.searchLimit k
  let cut := 2*(I.sites*(m-1))
  let banned := insert 2 (insert p (range cut))
  let pool := Nat.primesLE R
  let S := pool \ banned
  have hR : 0 < R := by unfold R searchLimit DLog.PrimeTable.searchLimit; positivity
  have prop (r : ℕ) (hr : r ∈ S) : r.Prime ∧ Odd r ∧ r ≠ p ∧ r ≤ R ∧ cut ≤ r := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hr
    simp only [banned, mem_insert, mem_range, not_or, not_lt] at h₂
    have h := Nat.prime_of_mem_primesLE h₁
    exact ⟨h, h.odd_of_ne_two h₂.1, h₂.2.1, Nat.le_of_mem_primesLE h₁, h₂.2.2⟩
  have hc : banned.card ≤ cut+2 := by
    have h₁ := card_insert_le 2 (insert p (range cut))
    have h₂ := card_insert_le p (range cut)
    rw [card_range] at h₂
    unfold banned
    omega
  have hpool : I.sites*Nat.clog 2 (p^m) + 4*m*k + cut + 2 ≤ pool.card :=
    DLog.PrimeTable.primes_sufficient _
  have hs : pool.card ≤ S.card + banned.card := card_le_card_sdiff_add_card
  obtain ⟨b,hb,he⟩ := I.average hR S (fun r hr => (prop r hr).1)
    (fun r hr => (prop r hr).2.2.2.1) (fun r hr => (prop r hr).2.2.1)
    (fun r hr => (prop r hr).2.2.2.2)
  refine ⟨b, hb, S.filter (I.usable (I.shifted b)), ?_, ?_⟩
  · have hm := I.hm
    exact Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < 4*m)
  · intro r hr
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
    obtain ⟨hp,ho,hn,hle,_⟩ := prop r h₁
    exact ⟨hp,ho,hn,hle,h₂⟩

/-! The preceding shift can be applied to the input without changing the
field problem, the digit bases or the prescribed radix. -/

private def move {L G : (ZMod (p^m))[X]} (e : L = G) (z : AdjoinRoot L) : AdjoinRoot G := e ▸ z

private theorem move_base {L G : (ZMod (p^m))[X]} (e : L = G) (hm : 0 < m)
    {g : AdjoinRoot L} (hg : Concrete.reduce hm L g ≠ 0) :
    Concrete.reduce hm G (move e g) ≠ 0 := by
  cases e
  exact hg

private theorem move_inverse {L G : (ZMod (p^m))[X]} (e : L = G) (hm : 0 < m)
    {t h : AdjoinRoot L} (ht : Concrete.reduce hm L t * Concrete.reduce hm L h = 1) :
    Concrete.reduce hm G (move e t) * Concrete.reduce hm G (move e h) = 1 := by
  cases e
  exact ht

private theorem move_hit {L G : (ZMod (p^m))[X]} (e : L = G) (hm : 0 < m)
    (g h : AdjoinRoot L) (i : ℕ) :
    (Concrete.reduce hm G (move e g))^i = Concrete.reduce hm G (move e h) ↔
      (Concrete.reduce hm L g)^i = Concrete.reduce hm L h := by
  cases e
  rfl

private theorem move_pow {L G : (ZMod (p^m))[X]} (e : L = G) (g : AdjoinRoot L) (i : ℕ) :
    (move e g)^i = move e (g^i) := by
  cases e
  rfl

private theorem move_rep {L G : (ZMod (p^m))[X]} (e : L = G) (g : AdjoinRoot L)
    (hl : L.Monic) (hg : G.Monic) (i : ℕ) :
    Digits.rep hg (((move e g)^(p^m))^i) = Digits.rep hl ((g^(p^m))^i) := by
  cases e
  rfl

def shift (b : ℕ) : Input p m where
  hm := I.hm
  F := I.shifted b
  A := I.A + C ((b : ℤ)*(p^m : ℕ))
  defining := by rw [shifted, I.defining, sub_sub]
  nonnegative := by
    intro i
    rw [coeff_add, coeff_C]
    exact add_nonneg (I.nonnegative i) (by split <;> positivity)
  degree := by
    apply (natDegree_add_le _ _).trans_lt
    rw [natDegree_C, max_eq_left (Nat.zero_le _)]
    exact I.degree
  irreducible := by
    rw [shifted, Polynomial.map_sub, map_C, _root_.map_mul, map_natCast, map_natCast,
        Nat.cast_pow, ZMod.natCast_self, zero_pow I.hm.ne', mul_zero, C_0, sub_zero]
    exact I.irreducible
  B := I.B
  d := I.d
  radix := I.radix
  cover := I.cover
  g := move (I.lift_shift b).symm I.g
  h := move (I.lift_shift b).symm I.h
  t := move (I.lift_shift b).symm I.t
  base := move_base (I.lift_shift b).symm I.hm I.base
  inverse := move_inverse (I.lift_shift b).symm I.hm I.inverse

theorem hit_shift (b i : ℕ) :
    ((I.shift b).project (I.shift b).g)^i = (I.shift b).project (I.shift b).h ↔
      (I.project I.g)^i = I.project I.h :=
  move_hit (I.lift_shift b).symm I.hm I.g I.h i

theorem correct_shift (b : ℕ) (z : Option ℕ) : (I.shift b).Correct z ↔ I.Correct z := by
  cases z <;> simp only [Correct, ne_eq, hit_shift]

theorem base_shift (b : ℕ) (a : Option (Fin I.d)) (j : Fin I.d) :
    (I.shift b).digitBase a j = I.digitBase a j := by
  have he : (I.shift b).source a = move (I.lift_shift b).symm (I.source a) := by
    cases a with
    | none => rfl
    | some i => exact move_pow (I.lift_shift b).symm _ _
  refine (congrArg (fun z : AdjoinRoot (I.shift b).lifted =>
    Digits.rep ((I.shift b).monic.map (Int.castRingHom (ZMod (p^m))))
      ((z^(p^m))^(I.B^j.val))) he).trans ?_
  exact move_rep (I.lift_shift b).symm _ _ _ _

theorem usable_shift (b r : ℕ) :
    (I.shift b).usable (I.shift b).F r ↔ I.usable (I.shifted b) r := by
  unfold usable usableRoot
  refine exists_congr fun _ => and_congr_left' ?_
  change (∀ a : Option (Fin I.d), ∀ j : Fin I.d, _) ↔ _
  simp only [base_shift]

/-! The finite schedule groups equally many primes in each block.
We credit each selected prime one bit.
A block uses at most localBits times the bit length of the search limit. -/

def localBits : ℕ := (m + Nat.clog 2 m + (2*m-2)*Nat.clog 2 I.growth)*(2*m)

def totalBits : ℕ := (I.height+3)*(2*m)

theorem localBits_pos : 0 < I.localBits := by
  have hm := I.hm
  unfold localBits
  positivity

/-! ## A noncircular choice of the prime budget

The coefficient bound depends on the size of the shift. The following
finite estimates allow the shift search to be sized in advance. For a
positive integer z, a quota of 8z(1+ceil(log₂ z)) absorbs the logarithm
of the quota itself. The multiplier of the digit exponent in z depends
polynomially on the bit lengths and the dimensions. -/

/-- Shift-independent term in the sum of the two credit thresholds. -/
def fixedBits : ℕ :=
  (1 + 2*Nat.clog 2 (p^m) + I.exponent*Nat.clog 2 (m*p^m) +
    3 + m + Nat.clog 2 m)*(2*m)

/-- Coefficient of the bit length of the shifted relation. -/
def bitSlope : ℕ := ((m-1)*I.exponent + (2*m-2))*(2*m)

def overhead : ℕ := 3 + Nat.clog 2 I.growth + Nat.clog 2 (p^m)

def exclusions : ℕ := I.sites*Nat.clog 2 (p^m) + 2*(I.sites*(m-1)) + 3

def budgetBase : ℕ := I.exclusions + 4*m + I.fixedBits + I.bitSlope*(I.overhead+4)

def quota : ℕ := I.budgetBase * (8*(1+Nat.clog 2 I.budgetBase))

theorem credit_eq (b : ℕ) :
    (I.shift b).totalBits + (I.shift b).localBits =
      I.fixedBits + I.bitSlope*Nat.clog 2 (I.shift b).growth := by
  unfold totalBits localBits height Height.budget fixedBits bitSlope
  rw [show (I.shift b).exponent = I.exponent from rfl]
  ring

theorem base_le : I.exclusions + 4*m ≤ I.budgetBase := by
  unfold budgetBase
  omega

theorem base_pos : 0 < I.budgetBase := by
  have hm := I.hm
  have he := I.base_le
  omega

theorem base_le_quota : I.budgetBase ≤ I.quota := by
  unfold quota
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem quota_log : Nat.clog 2 I.quota ≤ 3 + 2*Nat.clog 2 I.budgetBase := by
  let a := Nat.clog 2 I.budgetBase
  have hz : I.budgetBase ≤ 2^a := Nat.le_pow_clog (by decide) _
  have ha : 1 + a ≤ 2^a := by
    have h := Nat.lt_two_pow_self (n := a)
    omega
  apply Nat.clog_le_of_le_pow
  calc
    I.quota ≤ 2^a * (8 * 2^a) := Nat.mul_le_mul hz (Nat.mul_le_mul_left 8 ha)
    _ = 2^(3 + 2*a) := by rw [pow_add, two_mul, pow_add]; ring

theorem limit_le :
    I.searchLimit I.quota ≤ 2^(2 + 4*Nat.clog 2 I.quota) := by
  let k := I.quota
  let a := Nat.clog 2 k
  let t := I.sites*Nat.clog 2 (p^m) + 4*m*k + 2*(I.sites*(m-1)) + 2
  have hk : 1 ≤ k := I.base_pos.trans_le I.base_le_quota
  have hq : I.exclusions + 4*m ≤ k := I.base_le.trans I.base_le_quota
  have ht : t+1 ≤ 2^(2*a) := by
    calc
      t+1 = I.exclusions + 4*m*k := by unfold t exclusions; ring
      _ ≤ I.exclusions*k + 4*m*k := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hk) _
      _ = (I.exclusions + 4*m)*k := by rw [add_mul]
      _ ≤ k*k := Nat.mul_le_mul_right _ hq
      _ ≤ 2^a * 2^a := Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
      _ = 2^(2*a) := by rw [two_mul, pow_add]
  have hs : Nat.clog 2 (t+1) + 1 ≤ 2^(2*a) := by
    have he := Nat.clog_le_of_le_pow ht
    have hf := Nat.lt_two_pow_self (n := 2*a)
    omega
  calc
    I.searchLimit k ≤ 4*2^(2*a)*2^(2*a) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hs) ht
    _ = 2^(2 + 4*a) := by
      rw [show 4*a = 2*a+2*a by omega, pow_add, pow_add]
      ring

theorem growth_shift (b : ℕ) :
    (I.shift b).growth ≤ I.growth + b*(p^m) := by
  apply max_le (I.growth_pos.trans (Nat.le_add_right _ _))
  apply Int.toNat_le.mpr
  change (I.A + C ((b : ℤ)*(p^m : ℕ))).eval 1 ≤ _
  rw [eval_add, eval_C, Nat.cast_add, Nat.cast_mul]
  exact add_le_add_left I.growth_ge _

theorem growth_log {b : ℕ} (hb : b < I.searchLimit I.quota) :
    Nat.clog 2 (I.shift b).growth ≤ I.overhead + 4*Nat.clog 2 I.quota := by
  let u := Nat.clog 2 I.growth
  let v := Nat.clog 2 (p^m)
  let w := 2 + 4*Nat.clog 2 I.quota
  have ha : I.growth ≤ 2^u := Nat.le_pow_clog (by decide) _
  have hq : p^m ≤ 2^v := Nat.le_pow_clog (by decide) _
  have hr : b ≤ 2^w := hb.le.trans I.limit_le
  apply Nat.clog_le_of_le_pow
  calc
    (I.shift b).growth ≤ I.growth + b*(p^m) := I.growth_shift b
    _ ≤ 2^u + 2^w * 2^v := Nat.add_le_add ha (Nat.mul_le_mul hr hq)
    _ ≤ 2^u * (2^w * 2^v) + 2^u * (2^w * 2^v) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
        (Nat.le_mul_of_pos_left _ (by positivity))
    _ = 2^(I.overhead + 4*Nat.clog 2 I.quota) := by
      rw [← two_mul, ← pow_add, ← pow_add, ← pow_succ']
      congr 1
      unfold u v w overhead
      omega

/-- The single precomputed quota covers both thresholds for every
candidate shift. -/
theorem quota_sufficient {b : ℕ} (hb : b < I.searchLimit I.quota) :
    (I.shift b).totalBits + (I.shift b).localBits ≤ I.quota := by
  have h₁ : I.fixedBits + I.bitSlope*I.overhead ≤ I.budgetBase := by
    unfold budgetBase
    rw [mul_add]
    omega
  have h₂ : I.bitSlope*4 ≤ I.budgetBase := by
    unfold budgetBase
    rw [mul_add]
    omega
  rw [I.credit_eq]
  calc
    _ ≤ I.fixedBits + I.bitSlope * (I.overhead + 4*Nat.clog 2 I.quota) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (I.growth_log hb)) _
    _ = I.fixedBits + I.bitSlope*I.overhead + I.bitSlope*4*Nat.clog 2 I.quota := by ring
    _ ≤ I.budgetBase + I.budgetBase * Nat.clog 2 I.quota :=
      Nat.add_le_add h₁ (Nat.mul_le_mul_right _ h₂)
    _ = I.budgetBase * (1 + Nat.clog 2 I.quota) := by ring
    _ ≤ I.quota := Nat.mul_le_mul_left _ (by have := I.quota_log; omega)

/-- Search shifts below this value and auxiliary primes up to this value. -/
def limit := I.searchLimit I.quota

end Input

end
end PrefixBlocks
