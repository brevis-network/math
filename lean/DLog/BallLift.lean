import DLog.BallSearch
import DLog.BallSearchBounds

/-!
# Positive integer lifting for signed integer-ball counts

The two sides use different radices. The signed coordinates use radix `B`
and are shifted by `W` before becoming exponents of positive integers.
The full group-order filter uses `d` digits of radix `Y`. Its linear base
compensates for the shift in the unit group, including negative centers.
-/

namespace DLog.BallLift

open Finset DLog.IntegerBall
open DLog.FiniteField (radix digit liftedBase)

variable {p k N a B Y W d j n : ℕ} {C : ℤ}

/-- Translate one signed coordinate to the nonnegative range. -/
def shifted (W : ℕ) (t : ℤ) : ℕ := (t + W).toNat

/-- Displacement caused by adding `W` in every position. -/
def correction (B W k : ℕ) : ℕ := W * ∑ i : Fin k, B ^ i.val

def shiftedOffset (B W : ℕ) (x : Fin k → ℤ) : ℕ :=
  ∑ i, shifted W (x i) * B ^ i.val

theorem shifted_cast {t : ℤ} (ht : t.natAbs ≤ W) :
    (shifted W t : ℤ) = t + W :=
  Int.toNat_of_nonneg (by omega)

theorem shifted_le {t : ℤ} (ht : t.natAbs ≤ W) : shifted W t ≤ 2 * W := by
  unfold shifted
  omega

theorem shiftedOffset_cast (B : ℕ) {x : Fin k → ℤ} (hx : ∀ i, (x i).natAbs ≤ W) :
    (shiftedOffset B W x : ℤ) = offset B x + (correction B W k : ℤ) := by
  simp only [shiftedOffset, offset, correction, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [shifted_cast (hx i), add_mul]

variable (g h : (ZMod p)ˣ)

/-- The compensating linear base in the unit group. -/
def linear (B W k : ℕ) (C : ℤ) : (ZMod p)ˣ :=
  g ^ (C - (correction B W k : ℤ)) * h⁻¹

/-- Standard representative of `g ^ (B ^ i * Y ^ l)`. -/
def baseU (g : (ZMod p)ˣ) (B Y i l : ℕ) : ℕ :=
  liftedBase (g ^ (B ^ i)) Y l

/-- Standard representative of the shifted linear base raised to `Y ^ l`. -/
def baseV (B Y W k : ℕ) (C : ℤ) (l : ℕ) : ℕ :=
  liftedBase (linear g h B W k C) Y l

def liftedTerm (B Y W d : ℕ) (C : ℤ) (x : Fin k → ℤ) (y : ℕ → ℕ) : ℕ :=
  (∏ i : Fin k, ∏ l ∈ range d, baseU g B Y i.val l ^ (shifted W (x i) * y l)) *
    ∏ l ∈ range d, baseV g h B Y W k C l ^ y l

/-- Lift the entire ball, with each vector counted separately. -/
def liftedSum (B Y W d : ℕ) (C : ℤ) (k N : ℕ) : ℕ :=
  ∑ x ∈ ball k N, ∑ j ∈ range (p - 1), liftedTerm g h B Y W d C x (digit Y j)

/-- The shift and the second radix used for the search. -/
def lift (a B d : ℕ) (C : ℤ) (k N : ℕ) : ℕ :=
  liftedSum g h B (radix p d) (a * B) d C k N

theorem shift_cancel (B : ℕ) (C : ℤ) {x : Fin k → ℤ} (hx : ∀ i, (x i).natAbs ≤ W) :
    g ^ shiftedOffset B W x * linear g h B W k C = g ^ (C + offset B x) * h⁻¹ := by
  rw [linear, ← mul_assoc, ← zpow_natCast, ← zpow_add, shiftedOffset_cast B hx]
  congr 2
  ring

section Field

variable [Fact p.Prime]

theorem baseU_bounds (g : (ZMod p)ˣ) (B Y i l : ℕ) :
    0 < baseU g B Y i l ∧ baseU g B Y i l < p :=
  FiniteField.liftedBase_bounds _ _ _

theorem baseV_bounds (B Y W k : ℕ) (C : ℤ) (l : ℕ) :
    0 < baseV g h B Y W k C l ∧ baseV g h B Y W k C l < p :=
  FiniteField.liftedBase_bounds _ _ _

private theorem row_cast (u : (ZMod p)ˣ) (e : ℕ) {y : ℕ → ℕ}
    (hy : ∑ l ∈ range d, y l * Y ^ l = j) :
    ((∏ l ∈ range d, liftedBase u Y l ^ (e * y l) : ℕ) : ZMod p) =
      (u : ZMod p) ^ (e * j) := by
  have he : ∑ l ∈ range d, Y ^ l * (e * y l) = e * j := by
    rw [← hy, mul_sum]
    exact sum_congr rfl fun _ _ => by ac_rfl
  simp only [Nat.cast_prod, Nat.cast_pow, liftedBase, ZMod.natCast_zmod_val,
    ← pow_mul, prod_pow_eq_pow_sum, he]

/-- Reduction of one lifted summand gives the signed character to power `j`. -/
theorem liftedTerm_cast (B : ℕ) (C : ℤ) {x : Fin k → ℤ} {y : ℕ → ℕ}
    (hx : ∀ i, (x i).natAbs ≤ W) (hy : ∑ l ∈ range d, y l * Y ^ l = j) :
    (liftedTerm g h B Y W d C x y : ZMod p) =
      ((↑(g ^ (C + offset B x) * h⁻¹) : ZMod p) ^ j) := by
  have hu : ((∏ i : Fin k, ∏ l ∈ range d,
      baseU g B Y i.val l ^ (shifted W (x i) * y l) : ℕ) : ZMod p) =
      (g : ZMod p) ^ (shiftedOffset B W x * j) := by
    rw [Nat.cast_prod, shiftedOffset, sum_mul, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i _ => ?_
    unfold baseU
    rw [row_cast _ _ hy, Units.val_pow_eq_pow_val, ← pow_mul]
    congr 1
    ac_rfl
  have hv : ((∏ l ∈ range d, baseV g h B Y W k C l ^ y l : ℕ) : ZMod p) =
      (linear g h B W k C : ZMod p) ^ j := by
    simpa only [baseV, one_mul] using row_cast (linear g h B W k C) 1 hy
  rw [liftedTerm, Nat.cast_mul, hu, hv, pow_mul, ← mul_pow,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, shift_cancel g h B C hx]

theorem liftedTerm_pos (B Y W d : ℕ) (C : ℤ) (x : Fin k → ℤ) (y : ℕ → ℕ) :
    0 < liftedTerm g h B Y W d C x y :=
  mul_pos (prod_pos fun _ _ => prod_pos fun _ _ => pow_pos (baseU_bounds g _ _ _ _).1 _)
    (prod_pos fun _ _ => pow_pos (baseV_bounds g h _ _ _ _ _ _).1 _)

/-- Every integer ball contains zero and the filter contains the term `j = 0`. -/
theorem liftedSum_pos (B Y W d : ℕ) (C : ℤ) (k N : ℕ) :
    0 < liftedSum g h B Y W d C k N := by
  have hm : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : Nat.Prime p).one_lt
  refine sum_pos (fun x _ => sum_pos (fun j _ => liftedTerm_pos g h _ _ _ _ _ x _)
    ⟨0, mem_range.mpr hm⟩) ?_
  exact ⟨0, mem_ball.mpr (by simp [normSq])⟩

/-- The complete filter returns the group order for every matching vector. -/
theorem innerSum (B : ℕ) (C : ℤ) {x : Fin k → ℤ}
    (hx : ∀ i, (x i).natAbs ≤ W) (hY : p - 1 ≤ Y ^ d) :
    (∑ j ∈ range (p - 1), (liftedTerm g h B Y W d C x (digit Y j) : ZMod p)) =
      if g ^ (C + offset B x) = h then ((p - 1 : ℕ) : ZMod p) else 0 := by
  calc
    _ = ∑ j ∈ range (p - 1), (↑(g ^ (C + offset B x) * h⁻¹) : ZMod p) ^ j :=
      sum_congr rfl fun j hj => liftedTerm_cast g h B C hx
        (FiniteField.digit_expansion ((mem_range.mp hj).trans_le hY))
    _ = _ := by
      simpa only [one_mul, pow_one, Units.val_mul, mul_pow] using
        FiniteField.innerSum (g ^ (C + offset B x)) h 1

/-- The filter counts vectors with multiplicity. There is no uniqueness
assumption on their signed positional representations. -/
theorem liftedSum_normalized (B : ℕ) (C : ℤ)
    (hW : ∀ x ∈ ball k N, ∀ i, (x i).natAbs ≤ W) (hY : p - 1 ≤ Y ^ d) :
    ((p - 1 : ℕ) : ZMod p)⁻¹ * (liftedSum g h B Y W d C k N : ZMod p) =
      (BallSearch.count g B C k N h : ZMod p) := by
  rw [liftedSum, Nat.cast_sum, mul_sum, BallSearch.count, ← sum_boole]
  refine sum_congr rfl fun x hx => ?_
  rw [Nat.cast_sum, innerSum g h B C (hW x hx) hY]
  split
  · exact inv_mul_cancel₀ FiniteField.order_ne_zero
  · exact mul_zero _

theorem lift_normalized (C : ℤ) (hd : 0 < d) (hN : N ≤ a * B ^ 2) :
    ((p - 1 : ℕ) : ZMod p)⁻¹ * (lift g h a B d C k N : ZMod p) =
      (BallSearch.count g B C k N h : ZMod p) :=
  liftedSum_normalized g h B C
    (fun _ hx => coord_le ((mem_ball.mp hx).trans hN))
    ((Nat.sub_le _ _).trans (FiniteField.radix_covers p hd))

end Field

/-! ## Recovering the modular count and the least exponent -/

/-- A provider of the lifted integer or any nonnegative representative modulo `p`. -/
abbrev Residues (p : ℕ) := ℤ → ℕ → ℕ → (ZMod p)ˣ → ℕ

def fromResidues (f : Residues p) : BallSearch.ModCounter p :=
  fun C k N h => ((p - 1 : ℕ) : ZMod p)⁻¹ * ((f C k N h % p : ℕ) : ZMod p)

def counter (g : (ZMod p)ˣ) (a B d : ℕ) : BallSearch.ModCounter p :=
  fromResidues fun C k N h => lift g h a B d C k N

/-- Finite reference implementation using the lifted sum itself. -/
def solve (g h : (ZMod p)ˣ) (a B d : ℕ) : Option ℕ :=
  BallSearch.solveFromCounts g h a B (counter g a B d)

section Search

variable [Fact p.Prime]

theorem countsMod_of_residues (g : (ZMod p)ˣ) (hd : 0 < d) {f : Residues p}
    (hf : ∀ C k N h, k ≤ a → N ≤ a * B ^ 2 →
      f C k N h ≡ lift g h a B d C k N [MOD p]) :
    BallSearch.CountsMod g a B (fromResidues f) := by
  intro C k N h hk hN
  rw [fromResidues, ZMod.natCast_mod, (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (hf C k N h hk hN), lift_normalized g h C hd hN]

/-- No cardinality or injectivity bound is needed for the modular identity. -/
theorem countsMod (g : (ZMod p)ˣ) (a B : ℕ) (hd : 0 < d) :
    BallSearch.CountsMod g a B (counter g a B d) :=
  countsMod_of_residues g hd fun _ _ _ _ _ _ => Nat.ModEq.refl _

theorem counter_val (C : ℤ) (hd : 0 < d) (hB : 2 ≤ B) (hk : k ≤ a)
    (hN : N ≤ a * B ^ 2) (hp : (64 * B) ^ a < p) :
    (counter g a B d C k N h).val = BallSearch.count g B C k N h := by
  rw [countsMod g a B hd C k N h hk hN,
    ZMod.val_natCast_of_lt (BallSearch.count_lt hB hk hN hp g h C)]

theorem solveFromResidues_correct (ha : 0 < a) (hB : 2 ≤ B)
    (hp : (64 * B) ^ a < p) (hd : 0 < d) {f : Residues p}
    (hf : ∀ C k N h, k ≤ a → N ≤ a * B ^ 2 →
      f C k N h ≡ lift g h a B d C k N [MOD p]) :
    match BallSearch.solveFromCounts g h a B (fromResidues f) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallSearch.solveFromCounts_correct g h ha hB hp (countsMod_of_residues g hd hf)

theorem solve_correct (ha : 0 < a) (hB : 2 ≤ B) (hp : (64 * B) ^ a < p) (hd : 0 < d) :
    match solve g h a B d with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallSearch.solveFromCounts_correct g h ha hB hp (countsMod g a B hd)

end Search

/-! ## Bit bound for the integer lift -/

/-- The exponent `H_*`. The first term in the digit budget is bilinear
in the dimensions `k` and `d`. Only the filter side uses the large radix `Y`. -/
def height (n k d W Y : ℕ) : ℕ :=
  1 + 2 * n + n * (2 * k * d * W * Y + d * Y)

/-- A single bound for all smaller dimensions at the same input and digit size. -/
def uniformHeight (p a B d : ℕ) : ℕ :=
  height (Nat.clog 2 p) a d (a * B) (radix p d)

theorem height_mono (hk : k ≤ a) (n d W Y : ℕ) :
    height n k d W Y ≤ height n a d W Y := by
  unfold height
  gcongr

section Height

variable [Fact p.Prime]

theorem lift_pos (a B d : ℕ) (C : ℤ) (k N : ℕ) : 0 < lift g h a B d C k N :=
  liftedSum_pos g h _ _ _ _ _ _ _

theorem liftedTerm_le (B : ℕ) (C : ℤ) {x : Fin k → ℤ} {y : ℕ → ℕ}
    (hp : p ≤ 2 ^ n) (hx : ∀ i, (x i).natAbs ≤ W) (hy : ∀ l < d, y l < Y) :
    liftedTerm g h B Y W d C x y ≤ (2 ^ n) ^ (2 * k * d * W * Y + d * Y) := by
  have hprod {f : ℕ → ℕ} {t : ℕ} (hf : ∀ l < d, f l ≤ t) :
      ∏ l ∈ range d, f l ≤ t ^ d := by
    simpa only [card_range] using prod_le_pow_card (range d) f t
      (fun l hl => hf l (mem_range.mp hl))
  have hball {f : Fin k → ℕ} {t : ℕ} (hf : ∀ i, f i ≤ t) :
      ∏ i, f i ≤ t ^ k := by
    simpa only [card_univ, Fintype.card_fin] using prod_le_pow_card univ f t (fun i _ => hf i)
  have hpow {u e m : ℕ} (hu : u < p) (he : e ≤ m) : u ^ e ≤ (2 ^ n) ^ m :=
    (Nat.pow_le_pow_left (hu.le.trans hp) e).trans (Nat.pow_le_pow_right (by positivity) he)
  calc
    liftedTerm g h B Y W d C x y ≤
        (((2 ^ n) ^ (2 * W * Y)) ^ d) ^ k * ((2 ^ n) ^ Y) ^ d := by
      refine Nat.mul_le_mul (hball fun i => hprod fun l hl => ?_) (hprod fun l hl => ?_)
      · exact hpow (baseU_bounds g _ _ _ _).2 (Nat.mul_le_mul (shifted_le (hx i)) (hy l hl).le)
      · exact hpow (baseV_bounds g h _ _ _ _ _ _).2 (hy l hl).le
    _ = _ := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring

/-- The bound depends on the coordinate and cardinality estimates alone.
It does not require distinct offsets or any bound on the signed center. -/
theorem liftedSum_lt (B : ℕ) (C : ℤ) (d : ℕ) (hp : p ≤ 2 ^ n)
    (hcard : (ball k N).card ≤ 2 ^ n) (hW : ∀ x ∈ ball k N, ∀ i, (x i).natAbs ≤ W)
    (hY : 0 < Y) :
    liftedSum g h B Y W d C k N < 2 ^ height n k d W Y := by
  let e := 2 * k * d * W * Y + d * Y
  calc
    liftedSum g h B Y W d C k N ≤
        ∑ _x ∈ ball k N, ∑ _j ∈ range (p - 1), (2 ^ n) ^ e := by
      refine sum_le_sum fun x hx => sum_le_sum fun j _ => ?_
      exact liftedTerm_le g h B C hp (hW x hx) (fun l _ => FiniteField.digit_lt hY j l)
    _ = (ball k N).card * ((p - 1) * (2 ^ n) ^ e) := by simp
    _ ≤ 2 ^ n * (2 ^ n * (2 ^ n) ^ e) :=
      Nat.mul_le_mul hcard (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hp))
    _ = 2 ^ (2 * n + n * e) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    _ < 2 ^ height n k d W Y := by
      apply Nat.pow_lt_pow_right (by decide)
      change 2 * n + n * e < 1 + 2 * n + n * e
      omega

/-- The height bound with the actual dimension of this ball query. -/
theorem lift_lt (C : ℤ) (d : ℕ) (hB : 2 ≤ B) (hk : k ≤ a)
    (hN : N ≤ a * B ^ 2) (hp : (64 * B) ^ a < p) :
    lift g h a B d C k N <
      2 ^ height (Nat.clog 2 p) k d (a * B) (radix p d) := by
  have hn := Nat.le_pow_clog (by decide : 1 < 2) p
  exact liftedSum_lt g h B C d hn ((card_lt hB hk hN hp).le.trans hn)
    (fun _ hx => coord_le ((mem_ball.mp hx).trans hN)) (by unfold radix; positivity)

/-- The uniform choice works for every query, including dimension zero. -/
theorem lift_lt_uniform (C : ℤ) (d : ℕ) (hB : 2 ≤ B) (hk : k ≤ a)
    (hN : N ≤ a * B ^ 2) (hp : (64 * B) ^ a < p) :
    lift g h a B d C k N < 2 ^ uniformHeight p a B d :=
  (lift_lt g h C d hB hk hN hp).trans_le
    (Nat.pow_le_pow_right (by decide) (height_mono hk _ _ _ _))

end Height

/-! ## Search at the prescribed parameters -/

/-- The first component counts modular queries. The second is the answer.
For the second radix, `Cost.dimension n 4` uses the ratio `2n / ⌈log₂ n⌉`.
The small-input branch is the certified direct prefix search. -/
def run (g h : (ZMod p)ˣ) : ℕ × Option ℕ :=
  let n := Nat.clog 2 p
  BallSearch.run g h (counter g (BallSearch.axes n) (BallSearch.ballBase n) (Cost.dimension n 4))

/-- Correctness for every prime, with no given modular counter or digit parameters. -/
theorem run_correct [Fact p.Prime] (g h : (ZMod p)ˣ) :
    match (run g h).2 with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  have hn := Nat.clog_pos (by decide : 1 < 2) (Fact.out : Nat.Prime p).one_lt
  have hd : 0 < Cost.dimension (Nat.clog 2 p) 4 := by
    unfold Cost.dimension Cost.ceilDigits
    omega
  exact BallSearch.run_correct g h (fun _ => countsMod g _ _ hd)

end DLog.BallLift
