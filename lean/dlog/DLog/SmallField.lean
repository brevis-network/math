import DLog.ShortTheta

/-!
# A complete small-field prefix solver with an evaluated theta sum

The three exponents 0, 1 and 2 form the rank-one ball centered at 1.
Every prefix of length three or four uses its single shared numerical count.
Only the remaining individual exponents are compared directly. In particular
the algorithm never tests the equality g² = h directly. This separate solver
is for checking the numerical construction on a complete search.
-/

namespace DLog.SmallField

open Finset
open BallCRT (Query)
open ShortTheta (cachedCount)
open DLog.FiniteField (prefixCount)

abbrev U := (ZMod 5)ˣ

def primes : List ℕ := [7, 11, 13, 17]

def query (g h : U) : Query 5 := ⟨g, h, 1, 1, 3, 1, 1, 1⟩

set_option maxHeartbeats 2000000 in
/-- A common bound certified once over all 16 inputs. -/
theorem lift_le : ∀ g h : U, (query g h).lift ≤ 2010 := by
  decide +kernel

theorem gap (g h : U) : 4 * (query g h).lift < ∏ r ∈ primes.toFinset, r :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (lift_le g h)) (by decide)

theorem fits (g h : U) : (query g h).Fits := by
  exact ⟨ShortTheta.fits.digits, ShortTheta.fits.radius, ShortTheta.fits.card⟩

theorem valid (g h : U) : ∀ r ∈ primes, r.Prime ∧ (query g h).Valid r := by
  have aux : ∀ r ∈ primes, r.Prime ∧ 5 ≤ r := by
    intro r hr
    simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro r hr
  obtain ⟨hp,hb⟩ := aux r hr
  refine ⟨hp, fun i j => ?_, fun j => ?_⟩
  · obtain ⟨ha,ht⟩ := (query g h).u_bounds i j
    exact Nat.not_dvd_of_pos_of_lt ha (ht.trans_le hb)
  · obtain ⟨ha,ht⟩ := (query g h).v_bounds j
    exact Nat.not_dvd_of_pos_of_lt ha (ht.trans_le hb)

/-- Lattice evaluation, phase transform and CRT. The exact lift occurs only in proofs. -/
@[noinline] def three (g h : U) : ℕ := (cachedCount AdaptiveTheta.theta (query g h) primes).val

theorem three_count (g h : U) : three g h = BallSearch.count g 1 1 1 1 h := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [three, ShortTheta.cachedCount_eq, ShortTheta.count_eq AdaptiveTheta.theta_correct
    (query g h) (fits g h) rfl rfl (by decide) (valid g h) (gap g h)]
  exact ZMod.val_natCast_of_lt ((Finset.card_filter_le _ _).trans_lt (fits g h).card)

theorem three_prefix {p : ℕ} (g h : (ZMod p)ˣ) :
    BallSearch.count g 1 1 1 1 h = prefixCount g h 3 := by
  let f (x : Fin 1 → ℤ) := (x 0 + 1).toNat
  have eq (x : Fin 1 → ℤ) (hx : x ∈ IntegerBall.ball 1 1) :
      (f x : ℤ) = 1 + IntegerBall.offset 1 x := by
    have hb := IntegerBall.coord_le (a := 1) (B := 1) (IntegerBall.mem_ball.mp hx) 0
    simp only [f, IntegerBall.offset, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one]
    omega
  have ran : (IntegerBall.ball 1 1).image f = range 3 := by unfold f; decide
  rw [BallSearch.count, prefixCount, ← ran, Finset.filter_image]
  have he : ∀ x ∈ IntegerBall.ball 1 1, g ^ (1 + IntegerBall.offset 1 x) = h ↔ g ^ f x = h := by
    intro x hx
    rw [← eq x hx, zpow_natCast]
  rw [Finset.filter_congr he]
  exact (Finset.card_image_of_injOn (fun x hx y hy hxy => by
    have hx' := eq x (mem_filter.mp hx).1
    have hy' := eq y (mem_filter.mp hy).1
    rw [hxy] at hx'
    simp only [IntegerBall.offset, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one] at hx' hy'
    ext i
    fin_cases i
    change x 0 = y 0
    omega)).symm

def hit (g h : U) (j : ℕ) : ℕ := if g ^ j = h then 1 else 0

theorem prefix_succ (g h : U) (j : ℕ) :
    prefixCount g h (j+1) = prefixCount g h j + hit g h j := by
  rw [prefixCount, prefixCount, range_add_one, filter_insert, hit]
  split
  · rw [card_insert_of_notMem (by simp)]
  · simp

/-- Only the first two prefixes and the possible last term use single comparisons. -/
def fromThree (g h : U) (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => hit g h 0
  | 2 => hit g h 0 + hit g h 1
  | 3 => z
  | _ + 4 => z + hit g h 3

theorem fromThree_eq (g h : U) (z : ℕ) (hz : z = prefixCount g h 3) (u : ℕ) (hu : u < 5) :
    fromThree g h z u = prefixCount g h u := by
  have h0 : prefixCount g h 0 = 0 := by simp [prefixCount]
  interval_cases u
  · exact h0.symm
  · rw [fromThree, prefix_succ _ _ 0, h0, zero_add]
  · rw [fromThree, prefix_succ _ _ 1, prefix_succ _ _ 0, h0, zero_add]
  · rw [fromThree, hz]
  · change z + hit g h 3 = _
    rw [prefix_succ _ _ 3, hz]

theorem prefix_eq (g h : U) : ∀ u < 5, fromThree g h (three g h) u = prefixCount g h u :=
  fromThree_eq g h (three g h) ((three_count g h).trans (three_prefix g h))

/-- Bisection receives the computed three-point count by value. -/
@[noinline] def finish (g h : U) (z : ℕ) : Option ℕ := FiniteField.solve 5 (fromThree g h z)

theorem finish_correct (g h : U) (z : ℕ)
    (hc : ∀ u < 5, fromThree g h z u = prefixCount g h u) :
    match finish g h z with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact FiniteField.solve_correct g h hc

/-- Return the computed prefix count as well as the result of the search. -/
def run (g h : U) : ℕ × Option ℕ :=
  let z := three g h
  (z, finish g h z)

def solve (g h : U) : Option ℕ := (run g h).2

theorem run_count (g h : U) : (run g h).1 = prefixCount g h 3 :=
  (three_count g h).trans (three_prefix g h)

theorem solve_correct (g h : U) :
    match solve g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  finish_correct g h (three g h) (prefix_eq g h)

end DLog.SmallField
