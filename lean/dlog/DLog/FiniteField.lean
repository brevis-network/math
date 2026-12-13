import Mathlib

/-!
# Exact prefix counts and digitwise lifting in a prime field

The sums below use half-open ranges. The lifted expression is a natural number,
so the sole reduction of the whole sum in `liftedSum_cast` is independent of
the reductions that define the individual bases.
-/

namespace DLog.FiniteField

open Finset

variable {p : ℕ}

/-- Number of solutions in the prefix `[0,U)`, with all occurrences counted. -/
def prefixCount (g h : (ZMod p)ˣ) (U : ℕ) : ℕ :=
  ((range U).filter (fun i => g ^ i = h)).card

/-- The unnormalized double sum in (2). -/
def fieldSum (g h : (ZMod p)ˣ) (U : ℕ) : ZMod p :=
  ∑ i ∈ range U, ∑ j ∈ range (p - 1),
    (g : ZMod p) ^ (i * j) * (↑(h⁻¹) : ZMod p) ^ j

theorem prefixCount_le (g h : (ZMod p)ˣ) (U : ℕ) : prefixCount g h U ≤ U := by
  simpa only [prefixCount, card_range] using card_filter_le (range U) (fun i => g ^ i = h)

section Filter

variable [Fact p.Prime] (g h : (ZMod p)ˣ)

/-- The residue of the multiplicative group order is invertible. -/
theorem order_ne_zero : ((p - 1 : ℕ) : ZMod p) ≠ 0 := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

/-- The geometric sum tests equality, without any hypothesis on the order of `g`. -/
theorem innerSum (i : ℕ) :
    (∑ j ∈ range (p - 1), (g : ZMod p) ^ (i * j) * (↑(h⁻¹) : ZMod p) ^ j) =
      if g ^ i = h then ((p - 1 : ℕ) : ZMod p) else 0 := by
  let r : ZMod p := (g : ZMod p) ^ i * ↑(h⁻¹)
  have hr : r ≠ 0 := mul_ne_zero (pow_ne_zero _ g.ne_zero) (h⁻¹).ne_zero
  have htest : r = 1 ↔ g ^ i = h := by
    dsimp only [r]
    rw [Units.val_inv_eq_inv_val, mul_inv_eq_one₀ h.ne_zero,
      ← Units.val_pow_eq_pow_val, Units.val_inj]
  simp_rw [pow_mul, ← mul_pow]
  change (∑ j ∈ range (p - 1), r ^ j) = _
  by_cases hi : g ^ i = h
  · simp [hi, htest.mpr hi]
  · rw [if_neg hi, geom_sum_eq (mt htest.mp hi), ZMod.pow_card_sub_one_eq_one hr]
    simp

/-- Equation (2) holds in the field for a prefix of any length. -/
theorem fieldSum_normalized (U : ℕ) :
    ((p - 1 : ℕ) : ZMod p)⁻¹ * fieldSum g h U = (prefixCount g h U : ZMod p) := by
  unfold fieldSum prefixCount
  rw [mul_sum, ← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  rw [innerSum]
  split
  · exact inv_mul_cancel₀ order_ne_zero
  · exact mul_zero _

/-- For `U < p` the least nonnegative residue is the actual natural number count. -/
theorem fieldSum_recovers {U : ℕ} (hU : U < p) :
    (((p - 1 : ℕ) : ZMod p)⁻¹ * fieldSum g h U).val = prefixCount g h U := by
  rw [fieldSum_normalized, ZMod.val_natCast_of_lt ((prefixCount_le g h U).trans_lt hU)]

end Filter

/-- The standard representative of the small base used at position `a`. -/
def liftedBase (g : (ZMod p)ˣ) (B a : ℕ) : ℕ :=
  ((g : ZMod p) ^ (B ^ a)).val

/-- Integer summand of (3), using `x` and `y` as the two digit vectors. -/
def liftedTerm (g h : (ZMod p)ˣ) (d B : ℕ) (x y : ℕ → ℕ) : ℕ :=
  (∏ a ∈ range d, ∏ b ∈ range d, liftedBase g B (a + b) ^ (x a * y b)) *
  (∏ b ∈ range d, liftedBase (h⁻¹) B b ^ y b)

/-- Equation (3), with arbitrary digit maps, summed in the natural numbers. -/
def liftedSum (g h : (ZMod p)ˣ) (U d B : ℕ) (x y : ℕ → ℕ → ℕ) : ℕ :=
  ∑ i ∈ range U, ∑ j ∈ range (p - 1), liftedTerm g h d B (x i) (y j)

/-- Multiplication of two positional expansions gives the bilinear exponent. -/
theorem digit_product {d B i j : ℕ} {x y : ℕ → ℕ}
    (hx : ∑ a ∈ range d, x a * B ^ a = i)
    (hy : ∑ b ∈ range d, y b * B ^ b = j) :
    ∑ a ∈ range d, ∑ b ∈ range d, B ^ (a + b) * (x a * y b) = i * j := by
  rw [← hx, ← hy, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [pow_add]
  ac_rfl

section Lift

variable [Fact p.Prime] (g h : (ZMod p)ˣ)

theorem liftedBase_bounds (B a : ℕ) : 0 < liftedBase g B a ∧ liftedBase g B a < p := by
  exact ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (pow_ne_zero _ g.ne_zero)), ZMod.val_lt _⟩

theorem liftedTerm_cast {d B i j : ℕ} {x y : ℕ → ℕ}
    (hx : ∑ a ∈ range d, x a * B ^ a = i)
    (hy : ∑ b ∈ range d, y b * B ^ b = j) :
    (liftedTerm g h d B x y : ZMod p) =
      (g : ZMod p) ^ (i * j) * (↑(h⁻¹) : ZMod p) ^ j := by
  have hy' : ∑ b ∈ range d, B ^ b * y b = j := by
    simpa only [mul_comm (B ^ _) _] using hy
  simp only [liftedTerm, liftedBase, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow,
    ZMod.natCast_zmod_val, ← pow_mul, prod_pow_eq_pow_sum, digit_product hx hy, hy']

/-- Reduction of the entire lifted sum gives exactly the unnormalized field sum. -/
theorem liftedSum_cast {U d B : ℕ} {x y : ℕ → ℕ → ℕ}
    (hx : ∀ i < U, ∑ a ∈ range d, x i a * B ^ a = i)
    (hy : ∀ j < p - 1, ∑ b ∈ range d, y j b * B ^ b = j) :
    (liftedSum g h U d B x y : ZMod p) = fieldSum g h U := by
  simp only [liftedSum, fieldSum, Nat.cast_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  exact liftedTerm_cast g h (hx i (mem_range.mp hi)) (hy j (mem_range.mp hj))

/-- Joint form of (2)–(3) for any two digit maps satisfying the expansion identities. -/
theorem prefix_recovery {U d B : ℕ} {x y : ℕ → ℕ → ℕ} (hU : U < p)
    (hx : ∀ i < U, ∑ a ∈ range d, x i a * B ^ a = i)
    (hy : ∀ j < p - 1, ∑ b ∈ range d, y j b * B ^ b = j) :
    (liftedSum g h U d B x y : ZMod p) = fieldSum g h U ∧
    (((p - 1 : ℕ) : ZMod p)⁻¹ * fieldSum g h U).val = prefixCount g h U ∧
    (((p - 1 : ℕ) : ZMod p)⁻¹ * (liftedSum g h U d B x y : ZMod p)).val =
      prefixCount g h U := by
  have hz := liftedSum_cast g h hx hy
  exact ⟨hz, fieldSum_recovers g h hU, by rw [hz, fieldSum_recovers g h hU]⟩

end Lift

/-- The digit at position `a`, with the least significant digit at position zero. -/
def digit (B i a : ℕ) : ℕ := i / B ^ a % B

theorem digit_lt {B : ℕ} (hB : 0 < B) (i a : ℕ) : digit B i a < B :=
  Nat.mod_lt _ hB

theorem digit_sum_mod (B i d : ℕ) :
    ∑ a ∈ range d, digit B i a * B ^ a = i % B ^ d := by
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ, mul_comm (digit B i d)]
    rfl

theorem digit_expansion {B i d : ℕ} (hi : i < B ^ d) :
    ∑ a ∈ range d, digit B i a * B ^ a = i :=
  (digit_sum_mod B i d).trans (Nat.mod_eq_of_lt hi)

/-- The radix from Section 2, with `n = ⌈log₂ p⌉` and `d` digit positions. -/
def radix (p d : ℕ) : ℕ := 2 ^ (Nat.clog 2 p ⌈/⌉ d)

theorem radix_covers (p : ℕ) {d : ℕ} (hd : 0 < d) : p ≤ radix p d ^ d := by
  unfold radix
  rw [← pow_mul, mul_comm _ d]
  refine (Nat.le_pow_clog (by decide : 1 < 2) p).trans ?_
  exact Nat.pow_le_pow_right (by decide) ((ceilDiv_le_iff_le_mul hd).mp le_rfl)

/-- The explicit digit construction covers the full prefix, including repeated solutions.
The paper uses `1 ≤ d ≤ n`. Only the lower bound is needed for this identity. -/
theorem radix_prefix_recovery [Fact p.Prime] (g h : (ZMod p)ˣ) {U d : ℕ}
    (hU : U < p) (hd : 0 < d) :
    let B := radix p d
    let Z := liftedSum g h U d B (digit B) (digit B)
    (Z : ZMod p) = fieldSum g h U ∧
    (((p - 1 : ℕ) : ZMod p)⁻¹ * fieldSum g h U).val = prefixCount g h U ∧
    (((p - 1 : ℕ) : ZMod p)⁻¹ * (Z : ZMod p)).val = prefixCount g h U := by
  have hB := radix_covers p hd
  exact prefix_recovery g h hU
    (fun i hi => digit_expansion ((hi.trans hU).trans_le hB))
    (fun j hj => digit_expansion ((hj.trans_le (Nat.sub_le _ _)).trans_le hB))

/-- Exponent of the strict power-of-two bound (4). -/
def height (n d B : ℕ) : ℕ := 1 + 2 * n + n * (d ^ 2 * B ^ 2 + d * B)

section Height

variable [Fact p.Prime] (g h : (ZMod p)ˣ)

private theorem liftedBase_pow_le {n B a m k : ℕ} (hp : p ≤ 2 ^ n) (hm : m ≤ k) :
    liftedBase g B a ^ m ≤ (2 ^ n) ^ k :=
  (Nat.pow_le_pow_left ((liftedBase_bounds g B a).2.le.trans hp) _).trans
    (Nat.pow_le_pow_right (by positivity) hm)

theorem liftedTerm_le {n d B : ℕ} {x y : ℕ → ℕ} (hp : p ≤ 2 ^ n)
    (hx : ∀ a < d, x a < B) (hy : ∀ b < d, y b < B) :
    liftedTerm g h d B x y ≤ (2 ^ n) ^ (d ^ 2 * B ^ 2 + d * B) := by
  have hprod {f : ℕ → ℕ} {t : ℕ} (hf : ∀ a < d, f a ≤ t) :
      ∏ a ∈ range d, f a ≤ t ^ d := by
    simpa only [card_range] using
      prod_le_pow_card (range d) f t (fun a ha => hf a (mem_range.mp ha))
  calc
    liftedTerm g h d B x y ≤ (((2 ^ n) ^ (B ^ 2)) ^ d) ^ d * ((2 ^ n) ^ B) ^ d := by
      refine Nat.mul_le_mul (hprod fun a ha => hprod fun b hb => ?_) (hprod fun b hb => ?_)
      · apply liftedBase_pow_le g hp
        rw [sq]
        exact Nat.mul_le_mul (hx a ha).le (hy b hb).le
      · exact liftedBase_pow_le h⁻¹ hp (hy b hb).le
    _ = _ := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring

/-- Equation (4) needs only the digit bounds. The expansion identities are unnecessary. -/
theorem liftedSum_lt {U n d B : ℕ} {x y : ℕ → ℕ → ℕ} (hU : U < p) (hp : p ≤ 2 ^ n)
    (hx : ∀ i < U, ∀ a < d, x i a < B)
    (hy : ∀ j < p - 1, ∀ b < d, y j b < B) :
    liftedSum g h U d B x y < 2 ^ height n d B := by
  let e := d ^ 2 * B ^ 2 + d * B
  calc
    liftedSum g h U d B x y ≤ ∑ _i ∈ range U, ∑ _j ∈ range (p - 1), (2 ^ n) ^ e := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      exact liftedTerm_le g h hp (hx i (mem_range.mp hi)) (hy j (mem_range.mp hj))
    _ = U * ((p - 1) * (2 ^ n) ^ e) := by simp
    _ ≤ 2 ^ n * (2 ^ n * (2 ^ n) ^ e) :=
      Nat.mul_le_mul (hU.le.trans hp) (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hp))
    _ = 2 ^ (2 * n + n * e) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    _ < 2 ^ height n d B := by
      apply Nat.pow_lt_pow_right (by decide)
      change 2 * n + n * e < 1 + 2 * n + n * e
      omega

/-- Combined correctness and height guarantee for the specific radix and digit maps. -/
theorem radix_lift {U d : ℕ} (hU : U < p) (hd : 0 < d) :
    let n := Nat.clog 2 p
    let B := radix p d
    let Z := liftedSum g h U d B (digit B) (digit B)
    Z < 2 ^ height n d B ∧
    (Z : ZMod p) = fieldSum g h U ∧
    (((p - 1 : ℕ) : ZMod p)⁻¹ * fieldSum g h U).val = prefixCount g h U ∧
    (((p - 1 : ℕ) : ZMod p)⁻¹ * (Z : ZMod p)).val = prefixCount g h U := by
  have hB : 0 < radix p d := by unfold radix; positivity
  exact ⟨liftedSum_lt g h hU (Nat.le_pow_clog (by decide) p)
      (fun i _ a _ => digit_lt hB i a) (fun j _ b _ => digit_lt hB j b),
    radix_prefix_recovery g h hU hd⟩

end Height

section Search

variable (g h : (ZMod p)ˣ)

theorem prefixCount_pos {U : ℕ} : 0 < prefixCount g h U ↔ ∃ i < U, g ^ i = h := by
  simp [prefixCount, card_pos, Finset.Nonempty]

theorem prefixCount_mono : Monotone (prefixCount g h) := by
  intro U V hUV
  exact card_le_card (filter_subset_filter _ (range_mono hUV))

/-- The first positive prefix ends immediately after the least nonnegative solution. -/
theorem first_prefix {U : ℕ} (hU : IsLeast {V | 0 < prefixCount g h V} U) :
    IsLeast {i : ℕ | g ^ i = h} (U - 1) := by
  obtain ⟨i, hi, he⟩ := (prefixCount_pos g h).mp hU.1
  have hmin : ∀ j : ℕ, g ^ j = h → U ≤ j + 1 := fun j hj =>
    hU.2 ((prefixCount_pos g h).mpr ⟨j, Nat.lt_succ_self j, hj⟩)
  have hu := hmin i he
  refine ⟨?_, fun j hj => ?_⟩
  · rwa [show U - 1 = i by omega]
  · have := hmin j hj
    omega

/-- Testing the full prefix decides membership in the cyclic subgroup. -/
theorem full_prefix_pos [Fact p.Prime] :
    0 < prefixCount g h (p - 1) ↔ h ∈ Subgroup.zpowers g := by
  rw [prefixCount_pos]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g) i
  · intro hh
    obtain ⟨i, hi, hi'⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hh)
    have horder : orderOf g ≤ p - 1 := by
      simpa only [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)] using
        (orderOf_le_card_univ (x := g))
    exact ⟨i, (mem_range.mp hi).trans_le horder, hi'⟩

theorem full_prefix_zero [Fact p.Prime] :
    prefixCount g h (p - 1) = 0 ↔ h ∉ Subgroup.zpowers g := by
  rw [← full_prefix_pos, not_lt, Nat.le_zero]

/-- One midpoint count per recursive step. The initial budget will be `⌈log₂ p⌉`. -/
def bisect (count : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | k + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if count mid = 0 then bisect count k mid hi else bisect count k lo mid

/-- Bisection needs correct count values only on the allowed prefix range. -/
theorem bisect_correct {count : ℕ → ℕ} (hc : ∀ U < p, count U = prefixCount g h U)
    {k lo hi : ℕ} (hlo : prefixCount g h lo = 0) (hhi : 0 < prefixCount g h hi)
    (hbound : hi < p) (hwidth : hi - lo ≤ 2 ^ k) :
    IsLeast {V | 0 < prefixCount g h V} (bisect count k lo hi) := by
  induction k generalizing lo hi with
  | zero =>
    rw [pow_zero] at hwidth
    refine ⟨hhi, ?_⟩
    intro V hV
    have hlt : lo < V := by
      by_contra! hle
      exact (not_lt_of_ge ((prefixCount_mono g h hle).trans hlo.le)) hV
    rw [bisect]
    omega
  | succ k ih =>
    have hlt : lo < hi := by
      by_contra! hle
      exact (not_lt_of_ge ((prefixCount_mono g h hle).trans hlo.le)) hhi
    rw [pow_succ] at hwidth
    have hmid : (lo + hi) / 2 < p := by omega
    rw [bisect]
    simp only [hc _ hmid]
    split
    · rename_i hm
      exact ih hm hhi hbound (by omega)
    · rename_i hm
      exact ih hlo (Nat.pos_of_ne_zero hm) hmid (by omega)

/-- A single full-prefix test followed, if necessary, by bounded bisection. -/
def solve (p : ℕ) (count : ℕ → ℕ) : Option ℕ :=
  if count (p - 1) = 0 then none else some (bisect count (Nat.clog 2 p) 0 (p - 1) - 1)

/-- The solver either certifies nonmembership or returns the least solution. -/
theorem solve_correct [Fact p.Prime] {count : ℕ → ℕ}
    (hc : ∀ U < p, count U = prefixCount g h U) :
    match solve p count with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  have hM : p - 1 < p := Nat.sub_lt (Fact.out : p.Prime).pos (by decide)
  rw [solve, hc _ hM]
  by_cases hz : prefixCount g h (p - 1) = 0
  · rw [if_pos hz]
    exact (full_prefix_zero g h).mp hz
  · rw [if_neg hz]
    have hzero : prefixCount g h 0 = 0 := by simp [prefixCount]
    have hwidth : p - 1 - 0 ≤ 2 ^ Nat.clog 2 p :=
      (Nat.sub_le _ _).trans (hM.le.trans (Nat.le_pow_clog (by decide) p))
    exact first_prefix g h
      (bisect_correct g h hc hzero (Nat.pos_of_ne_zero hz) hM hwidth)

/-- Reference count obtained by evaluating the lifted natural-number sum directly. -/
def liftedCount (g h : (ZMod p)ˣ) (d U : ℕ) : ℕ :=
  let B := radix p d
  let Z := liftedSum g h U d B (digit B) (digit B)
  (((p - 1 : ℕ) : ZMod p)⁻¹ * (Z : ZMod p)).val

/-- Applying the search to the explicit sum gives the exact answer for all prime fields.
This statement concerns correctness, with no time bound for evaluating the sum. -/
theorem solve_lifted_correct [Fact p.Prime] {d : ℕ} (hd : 0 < d) :
    match solve p (liftedCount g h d) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  solve_correct g h (count := liftedCount g h d) fun _ hU =>
    (radix_prefix_recovery g h hU hd).2.2

end Search

end DLog.FiniteField
