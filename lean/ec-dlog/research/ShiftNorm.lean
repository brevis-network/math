import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
The integer valuations and readout for the translated norm equation.
The geometric input is that a nonzero odd subgroup point is unramified
under x, while the pole at the origin has order two.  The code below
checks the valuation table arising from the two products, its norm and
uniqueness on every orbit of odd length, and the reconstruction formulas.
-/

namespace ECIdentity.ShiftNorm

variable {r i j x : ℕ}

/-- The odd member of the opposite pair with representatives i and r-i. -/
def oddRep (r i : ℕ) := if i % 2 = 1 then i else r-i

theorem representative (hr : r % 2 = 1) (hi : 0 < i) (hi' : i < r) :
    0 < oddRep r i ∧ oddRep r i < r ∧ oddRep r i % 2 = 1 ∧
      oddRep r (r-i) = oddRep r i := by
  unfold oddRep
  split_ifs <;> omega

/-- Order at iP. The two products have odd indices 3 and 1 mod 4. -/
def mult (r i : ℕ) : ℤ :=
  if i = 0 then (if r % 4 = 3 then 2 else 0)
  else if oddRep r i % 4 = 3 then 1 else -1

theorem products (hr : r % 2 = 1) (hi : 0 < i) (hi' : i < r) :
    (mult r i = 1 ↔ ∃ k < r / 4, oddRep r i = 4*k+3) ∧
    (mult r i = -1 ↔ ∃ k < (r+1)/4, oddRep r i = 4*k+1) := by
  have h := representative hr hi hi'
  rw [mult, if_neg hi.ne']
  constructor
  · constructor
    · intro hp
      exact ⟨oddRep r i / 4, by split_ifs at hp; omega, by split_ifs at hp; omega⟩
    · rintro ⟨k, _, he⟩
      split_ifs <;> omega
  · constructor
    · intro hp
      exact ⟨oddRep r i / 4, by split_ifs at hp; omega, by split_ifs at hp; omega⟩
    · rintro ⟨k, _, he⟩
      split_ifs <;> omega

theorem at_origin (hr : r % 2 = 1) :
    mult r 0 = 2 * (↑((r+1)/4) - ↑(r/4) : ℤ) := by
  simp only [mult, if_true]
  split_ifs <;> omega

/-- Adjacent indices on the orbit. -/
def prev (r i : ℕ) := if i = 0 then r-1 else i-1
def nextIdx (r i : ℕ) := if i+1 < r then i+1 else 0

def rhsOrder (r i : ℕ) : ℤ :=
  if i = 0 then -2 else if i = 1 ∨ i+1 = r then 1 else 0

theorem norm_order (hr : r % 2 = 1) (hr' : 1 < r) (hi : i < r) :
    mult r (prev r i) + mult r (nextIdx r i) = rhsOrder r i := by
  by_cases hz : i = 0
  · subst i
    have hne : r-1 ≠ 0 := by omega
    simp only [prev, nextIdx, rhsOrder, if_true, Nat.zero_add, hr', mult, hne, if_false,
      oddRep, Nat.one_ne_zero]
    split_ifs <;> omega
  by_cases ht : i+1 = r
  · have hne : i-1 ≠ 0 := by omega
    simp only [prev, nextIdx, rhsOrder, ht, hz, if_false, lt_self_iff_false, or_true,
      if_true, mult, hne, oddRep]
    split_ifs <;> omega
  have he : i+1 < r := by omega
  by_cases ho : i = 1
  · subst i
    simp only [prev, nextIdx, rhsOrder, he, if_false, if_true,
      Nat.sub_self, true_or, mult, Nat.succ_ne_zero, oddRep,
      show ¬ (1+1)%2 = 1 by decide]
    split_ifs <;> omega
  have hne : i-1 ≠ 0 := by omega
  simp only [prev, nextIdx, rhsOrder, hz, ho, ht, he, if_true, if_false, or_self, mult,
    Nat.succ_ne_zero, hne, oddRep]
  split_ifs <;> omega

/-- On an odd period, even the homogeneous equation has no nonzero solution. -/
theorem homogeneous (f : ℕ → ℤ) (hr : r % 2 = 1)
    (period : ∀ n, f (n+r) = f n)
    (eqn : ∀ n, f n + f (n+2) = 0) (n : ℕ) : f n = 0 := by
  have step (i : ℕ) : f (i+4) = f i := by
    have h := eqn (i+2)
    have h' := eqn i
    change f (i+2) + f (i+4) = 0 at h
    omega
  have steps (k : ℕ) : f (n+2+4*k) = f (n+2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n+2+4*(k+1) = n+2+4*k+4 by omega, step, ih]
  have h := steps (r/2)
  rw [show n+2+4*(r/2) = n+r+r by omega, period, period] at h
  have := eqn n
  omega

/-- Index of [2]S - P on a nonzero input S = [j]P. -/
def readIdx (r j : ℕ) := if 2*j-1 < r then 2*j-1 else 2*j-1-r

theorem read_bound (hj : 0 < j) (hj' : j < r) :
    readIdx r j < r ∧ (readIdx r j = 0 ↔ 2*j-1 = r) := by
  unfold readIdx
  split_ifs <;> omega

theorem read_order (hr : r % 2 = 1) (hj : 0 < j) (hj' : j < r) :
    mult r (readIdx r j) =
      (if j % 2 = 0 then 1 else -1) + (if 2*j-1 = r then 1 else 0) := by
  unfold mult oddRep readIdx
  split_ifs <;> omega

theorem zero_iff (hr : r % 2 = 1) (hj : 0 < j) (hj' : j < r) :
    0 < mult r (readIdx r j) ↔ j % 2 = 0 := by
  rw [read_order hr hj hj']
  split_ifs <;> omega

def readBit (r j : ℕ) :=
  if j = 0 ∨ 0 < mult r (readIdx r j) then 0 else 1

theorem read_parity (hr : r % 2 = 1) (hj : j < r) :
    readBit r j = j % 2 := by
  by_cases hz : j = 0
  · simp [readBit, hz]
  simp only [readBit, zero_iff hr (by omega) hj]
  split_ifs <;> omega

/-- Prefix obtained by queries at [2]S through [2^L]S. -/
def bits (r x : ℕ) : ℕ → ℕ
  | 0 => 0
  | L+1 => 2*bits r x L + readBit r ((2^(L+1)*x)%r)

theorem twice (hr : r % 2 = 1) (hj : j < r) :
    2*j = r * readBit r (2*j%r) + 2*j%r := by
  rw [read_parity hr (Nat.mod_lt _ (by omega))]
  by_cases h : 2*j < r
  · rw [Nat.mod_eq_of_lt h, show 2*j%2 = 0 by omega]
    simp
  · have hl : r ≤ 2*j := by omega
    rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (show 2*j-r < r by omega)]
    rw [show (2*j-r)%2 = 1 by omega]
    omega

theorem prefix_identity (hr : r % 2 = 1) (hx : x < r) (L : ℕ) :
    2^L*x = r * bits r x L + 2^L*x%r := by
  induction L with
  | zero => simp [bits, Nat.mod_eq_of_lt hx]
  | succ L ih =>
    have ht := twice hr (Nat.mod_lt (2^L*x) (by omega : 0 < r))
    have hm : 2^(L+1)*x%r = 2*(2^L*x%r)%r := by
      rw [show 2^(L+1)*x = 2*(2^L*x) by ring]
      rw [Nat.mul_mod 2 (2^L*x) r, Nat.mul_mod 2 (2^L*x%r) r, Nat.mod_mod]
    rw [bits, hm]
    calc
      _ = 2*(2^L*x) := by ring
      _ = 2*(r * bits r x L + 2^L*x%r) := by rw [← ih]
      _ = 2*(r * bits r x L) + 2*(2^L*x%r) := by ring
      _ = _ := by conv_lhs => rw [ht]
                  ring

theorem prefix_eq_div (hr : r % 2 = 1) (hx : x < r) (L : ℕ) :
    bits r x L = 2^L*x/r := by
  have h := prefix_identity hr hx L
  have hm := Nat.mod_lt (2^L*x) (by omega : 0 < r)
  symm
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]
    omega
  · rw [Nat.mul_comm (bits r x L + 1), Nat.mul_add, Nat.mul_one]
    omega

theorem order_recovered (hr : r % 2 = 1) (hr' : 1 < r)
    (L : ℕ) (hL : r*r < 2^L) :
    2^L / bits r 1 L = r := by
  have ht := prefix_identity hr hr' L
  rw [Nat.mul_one] at ht
  have hbig : r ≤ bits r 1 L := by
    rw [prefix_eq_div hr hr' L, Nat.mul_one]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr hL.le
  have hm := Nat.mod_lt (2^L) (by omega : 0 < r)
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

theorem position_recovered (hr : r % 2 = 1) (hx : x < r)
    (L : ℕ) (hL : r ≤ 2^L) :
    (bits r x L * r + 2^L - 1) / 2^L = x := by
  have ht := prefix_identity hr hx L
  have hm := Nat.mod_lt (2^L*x) (by omega : 0 < r)
  rw [Nat.mul_comm (bits r x L)]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm x]
    omega
  · rw [Nat.mul_comm (x+1), Nat.mul_add, Nat.mul_one]
    omega

#print axioms representative
#print axioms products
#print axioms at_origin
#print axioms norm_order
#print axioms homogeneous
#print axioms read_bound
#print axioms read_order
#print axioms zero_iff
#print axioms read_parity
#print axioms twice
#print axioms prefix_identity
#print axioms prefix_eq_div
#print axioms order_recovered
#print axioms position_recovered

end ECIdentity.ShiftNorm
