import DLog.ParityHeight
import DLog.ParityReducedHeight
import DLog.AdaptiveBits

/-!
# Preprocessing and query scans in an adaptive theta call

Count candidate-list entries visited when building a table and computing
the nearest candidate in each parity class at every site. Matrix heights
bound both kinds of targets. All bounds are in terms of the rank and
a bit bound on the input rational coordinates.
-/

namespace DLog.ParityCost

open Matrix Finset
open DLog.VoronoiDescent (Basis Coeff Class levels normSq)
open DLog.PairRows (Height Entries Coordinates)
open DLog.RationalGeometry (QMat QV castMatrix)
open DLog.DuplicationTable (Site)
open DLog.ClosestShell (basis halfBasis shift offset rep)
open DLog.DuplicationTail (denominator)

variable {d b : ℕ} {F : QMat d} {c : QV d}

/-- Exponent bounding the product of the rational denominators. -/
def denBits (d b : ℕ) := (b + 1) * d * d + b * d

def gridBits (d b : ℕ) := denBits d b + b

theorem denominator_bound (hF : Entries F b) (hc : Coordinates c b) :
    denominator F c ≤ 2 ^ denBits d b :=
  AdaptiveBits.denominator_le hF hc

private theorem scaled_int {q : ℚ} {r : ℤ} {Q m : ℕ} (hq : Height q b)
    (hQ : Q ≤ 2 ^ m) (hr : (r : ℝ) = Q * (q : ℝ)) :
    r.natAbs ≤ 2 ^ (m + b) := by
  have ha : |(q : ℝ)| ≤ (2 : ℝ) ^ b := by exact_mod_cast hq.abs_le
  have hh : (r.natAbs : ℝ) ≤ (2 : ℝ) ^ (m + b) := by
    rw [Nat.cast_natAbs, Int.cast_abs, hr, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_add]
    exact mul_le_mul (by exact_mod_cast hQ) ha (abs_nonneg _) (by positivity)
  exact_mod_cast hh

theorem basis_bound (hF : Entries F b) (hc : Coordinates c b) (i j : Fin d) :
    (basis F c i j).natAbs ≤ 2 ^ gridBits d b :=
  scaled_int (hF i j) (denominator_bound hF hc) (ClosestShell.basis_cast ..)

theorem half_bound (hF : Entries F b) (hc : Coordinates c b) (i j : Fin d) :
    (halfBasis F c i j).natAbs ≤ 2 ^ gridBits d b := by
  have h := basis_bound hF hc i j
  rw [basis, of_apply, Int.natAbs_mul] at h
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < (2 : ℤ).natAbs)).trans h

theorem shift_bound (hF : Entries F b) (hc : Coordinates c b) (s : Fin 2) (i : Fin d) :
    (shift F c s i).natAbs ≤ 2 ^ gridBits d b := by
  by_cases h : s = 0
  · simp [shift, h]
  refine scaled_int (hc i) (denominator_bound hF hc) ?_
  rw [ClosestShell.shift_cast, if_neg h]
  rfl

private theorem bits_mul {B : Basis d} {m : ℕ} (hB : ∀ i j, (B i j).natAbs ≤ 2 ^ m)
    {z : Coeff d} (h : ∀ i, (z i).natAbs ≤ 1) (i : Fin d) :
    ((B *ᵥ z) i).natAbs ≤ d * 2 ^ m := by
  refine (Int.natAbs_sum_le univ (fun j => B i j * z j)).trans ?_
  have he (j : Fin d) : (B i j * z j).natAbs ≤ 2 ^ m := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul (hB i j) (h j)).trans_eq (mul_one _)
  simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
    sum_le_card_nsmul univ (fun j => (B i j * z j).natAbs) _ (fun j _ => he j)

theorem coordinate (hF : Entries F b) (hc : Coordinates c b) (x : Site d)
    (r : Class d 2) (i : Fin d) :
    (ShiftShell.point (basis F c) (offset F c x) (rep r) i).natAbs ≤
      2 ^ (d + 1 + gridBits d b) := by
  have hr := bits_mul (basis_bound hF hc) (z := rep r)
    (fun j => by rw [rep, Int.natAbs_natCast]; exact Nat.le_of_lt_succ (ZMod.val_lt _)) i
  have hx := bits_mul (half_bound hF hc) (z := Duplication.lift x.2)
    (fun j => by rw [Duplication.lift, Int.natAbs_natCast]; exact Nat.le_of_lt_succ (x.2 j).isLt) i
  rw [ShiftShell.point, offset, Pi.add_apply, Pi.add_apply]
  refine (Int.natAbs_add_le _ _).trans (le_trans
    (Nat.add_le_add ((Int.natAbs_add_le _ _).trans (Nat.add_le_add (shift_bound hF hc x.1 i) hx)) hr) ?_)
  have hd : 1 + d + d ≤ 2 ^ (d+1) := by
    have hh : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  rw [pow_add]
  exact (show _ = (1 + d + d) * 2 ^ gridBits d b by ring).trans_le
    (Nat.mul_le_mul_right _ hd)

def queryBits (d b : ℕ) := d + (d + 1 + gridBits d b) + 1

theorem target_levels (hF : Entries F b) (hc : Coordinates c b) (x : Site d)
    (r : Class d 2) :
    levels (ClosestShell.target (basis F c) (offset F c x) r) ≤ queryBits d b := by
  let m := d + 1 + gridBits d b
  let y := ClosestShell.target (basis F c) (offset F c x) r
  have hi (i : Fin d) : y i * y i ≤ (4 : ℚ) ^ m := by
    have hj : |(ShiftShell.point (basis F c) (offset F c x) (rep r) i : ℚ)| ≤
        (2 : ℚ) ^ m := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast coordinate hF hc x r i
    rw [← sq, show (4 : ℚ) = 2 ^ 2 by norm_num, pow_right_comm _ 2 m,
      sq_le_sq, abs_of_nonneg (by positivity : (0 : ℚ) ≤ 2 ^ m)]
    unfold y
    rw [ClosestShell.target, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0 : ℚ) < 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans hj
  have hd : (d : ℚ) ≤ (4 : ℚ)^d := by
    exact_mod_cast (Nat.lt_two_pow_self (n := d)).le.trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) d)
  apply VoronoiDescent.levels_le (b := d + m)
  change (∑ i, y i * y i) ≤ _
  rw [pow_add]
  refine le_trans (sum_le_card_nsmul univ _ _ (fun i _ => hi i)) ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

/-- The actual parity list has already been transferred to the input basis. -/
def siteScans (F : QMat d) (c : QV d) : ℕ :=
  let L := ParityTable.prepare F
  ∑ x : Site d, ∑ r : Class d 2,
    (ParityBuild.measuredQuery (basis F c) L (ClosestShell.target (basis F c) (offset F c x) r)).2

theorem siteScans_le (hF : Entries F b) (hc : Coordinates c b) :
    siteScans F c ≤ 4 * 24 ^ d * queryBits d b := by
  have h (x : Site d) (r : Class d 2) :
      (ParityBuild.measuredQuery (basis F c) (ParityTable.prepare F)
        (ClosestShell.target (basis F c) (offset F c x) r)).2 ≤
        queryBits d b * 3 ^ d * (2 * 2 ^ d) := by
    rw [ParityBuild.measuredQuery_eq, ParityTable.prepare, ParityTable.table_length]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (target_levels hF hc x r) (Nat.sub_le _ _))
  unfold siteScans
  dsimp only
  refine (sum_le_sum fun x _ => sum_le_sum fun r _ => h x r).trans_eq ?_
  rw [sum_const, sum_const, card_univ, card_univ, DuplicationTable.site_count,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, smul_eq_mul, smul_eq_mul,
    show (24 : ℕ) = 2 * 2 * 2 * 3 by decide, mul_pow, mul_pow, mul_pow]
  ring

/-- Table-building scans and the final nearest-point scans, with no
external table or bound on reduced entries supplied by the caller. -/
def scans (F : QMat d) (c : QV d) :=
  ParityBuild.scanCount (ParityTable.family (basis F 0)) + siteScans F c

def buildBits (d b : ℕ) := ParityHeight.poly d (gridBits d b + d) + 3 * d

theorem scans_le (hf : F.det ≠ 0) (hF : Entries F b) (hc : Coordinates c b) :
    scans F c ≤ 6 * 48 ^ d * buildBits d b + 4 * 24 ^ d * queryBits d b := by
  have h0 : Coordinates (0 : QV d) b := by
    intro i
    simp [Height, Nat.one_le_two_pow]
  have hr : (castMatrix F).det ≠ 0 := by
    rw [← RationalGeometry.cast_det]
    exact Rat.cast_ne_zero.mpr hf
  have hd := ClosestShell.basis_nonsingular (0 : QV d) hr
  have hm := ParityReducedHeight.bound hd (basis_bound hF h0)
  have hh := ParityHeight.bound (ParityTransfer.reduce_det_ne_zero hd) hm
  exact Nat.add_le_add (ParityBuild.scanCount_le_exp hh) (siteScans_le hF hc)

/-- The exponent in the height of every cleared prefix can be expanded
as a polynomial using only the input dimensions and rational heights. -/
theorem height_formula (d b : ℕ) :
    ParityHeight.poly d b =
      (d ^ 2 + 1) * (b + 1 + d + (3*b+2)*d^2 + (8*b+8)*d^4 + (8*b+4)*d^6) := by
  unfold ParityHeight.poly ParityHeight.commonBits ParityHeight.columnBits
    ParityHeight.dualBits PairRows.detBits ParityHeight.gramBits
  ring

end DLog.ParityCost
