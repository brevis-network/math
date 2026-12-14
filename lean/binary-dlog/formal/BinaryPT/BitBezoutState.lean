import BinaryPT.NatBounds
import BinaryPT.Pack

/-!
# A fixed-length trace for the extended Euclidean algorithm

The state contains two rows. A zero first remainder freezes the state.
Two transitions decrease the bit length of a positive first remainder,
so twice its original bit length suffices for the whole computation.
-/

namespace BinaryPT.BitBezout

abbrev Row := ℕ × ℤ × ℤ
abbrev State := Row × Row

def start (x y : ℕ) : State := ((x, 1, 0), (y, 0, 1))

def step (u : State) : State :=
  if u.1.1 = 0 then u else
    let q := (u.2.1 : ℤ) / u.1.1
    ((u.2.1 % u.1.1, u.2.2.1 - q * u.1.2.1, u.2.2.2 - q * u.1.2.2), u.1)

def trace (x y j : ℕ) : State := step^[j] (start x y)

theorem trace_succ (x y j : ℕ) : trace x y (j + 1) = step (trace x y j) :=
  Function.iterate_succ_apply' _ _ _

private def result (u : State) : Row :=
  Nat.xgcdAux u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2.1 u.2.2.2

private theorem result_step (u : State) : result (step u) = result u := by
  rcases Nat.eq_zero_or_pos u.1.1 with h | h
  · rw [step, if_pos h]
  rw [step, if_neg h.ne']
  exact (Nat.xgcdAux_rec h).symm

private theorem remainder_step (u : State) :
    (step u).1.1 = if u.1.1 = 0 then 0 else u.2.1 % u.1.1 := by
  unfold step
  split <;> simp_all

private theorem half {x r : ℕ} (hr : 0 < r) (hx : r < x) : 2 * (x % r) < x := by
  have hmod := Nat.mod_lt x hr
  have hmul := Nat.le_mul_of_pos_right r (Nat.div_pos hx.le hr)
  have hdiv := Nat.mod_add_div x r
  omega

private theorem two_steps {k : ℕ} {u : State} (h : u.1.1 < 2 ^ (k + 1)) :
    (step (step u)).1.1 < 2 ^ k := by
  rw [remainder_step, remainder_step]
  rcases Nat.eq_zero_or_pos u.1.1 with hx | hx
  · simp [hx]
  rw [if_neg hx.ne']
  rcases Nat.eq_zero_or_pos (u.2.1 % u.1.1) with hr | hr
  · simp [hr]
  rw [if_neg hr.ne', step, if_neg hx.ne']
  have hh := half hr (Nat.mod_lt _ hx)
  rw [pow_succ] at h
  change u.1.1 % (u.2.1 % u.1.1) < 2 ^ k
  omega

private theorem finish (u : State) (k : ℕ) (h : u.1.1 < 2 ^ k) :
    (step^[2 * k] u).2 = result u := by
  induction k generalizing u with
  | zero =>
    have h0 : u.1.1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    simp only [Nat.mul_zero, Function.iterate_zero_apply, result, h0, Nat.xgcd_zero_left]
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih _ (two_steps h), result_step, result_step]

theorem correct (x y : ℕ) :
    (trace x y (2 * x.size)).2 = (x.gcd y, x.gcdA y, x.gcdB y) := by
  rw [trace, finish _ _ (Nat.lt_size_self x)]
  exact (Nat.xgcdAux_val x y).trans (congrArg (Prod.mk (x.gcd y)) (Nat.xgcd_val x y))

private def Inv (m : ℕ) (u : State) : Prop :=
  u.1.1 ≤ m ∧ u.2.1 ≤ m ∧
  BezoutColumn m u.1.1 u.2.1 u.1.2.1 u.2.2.1 ∧
  BezoutColumn m u.1.1 u.2.1 u.1.2.2 u.2.2.2

private theorem Inv.step {m : ℕ} {u : State} (h : Inv m u) :
    Inv m (BitBezout.step u) := by
  rcases Nat.eq_zero_or_pos u.1.1 with hx | hx
  · rwa [BitBezout.step, if_pos hx]
  rw [BitBezout.step, if_neg hx.ne']
  exact ⟨(Nat.mod_lt _ hx).le.trans h.1, h.1, h.2.2.1.step hx, h.2.2.2.step hx⟩

private theorem initial {x y m : ℕ} (hm : 1 ≤ m) (hx : x ≤ m) (hy : y ≤ m) :
    Inv m (start x y) := by
  simp [Inv, start, BezoutColumn, hm, hx, hy]

private theorem row_width {u : Row} {m : ℕ}
    (hr : u.1 ≤ m) (hs : u.2.1.natAbs ≤ m) (ht : u.2.2.natAbs ≤ m) :
    (encode u).width ≤ 3 * m.size + 11 := by
  simp only [width_encode_prod, width_encode_nat, width_encode_int]
  have h₁ := Nat.size_le_size hr
  have h₂ := Nat.size_le_size hs
  have h₃ := Nat.size_le_size ht
  have h₄ := Bool.toNat_le (decide (u.2.1 < 0))
  have h₅ := Bool.toNat_le (decide (u.2.2 < 0))
  omega

private theorem Inv.width {m : ℕ} {u : State} (h : Inv m u) :
    (encode u).width ≤ 6 * m.size + 23 := by
  obtain ⟨hx, hy, ha, hb⟩ := h
  have h₁ := row_width (u := u.1) hx ha.1 hb.1
  have h₂ := row_width (u := u.2) hy ha.2.1 hb.2.1
  rw [width_encode_prod]
  omega

/-- The state width bound holds at every iteration, including after termination. -/
theorem trace_width (x y j : ℕ) :
    (encode (trace x y j)).width ≤ 6 * (x.size + y.size) + 29 := by
  have h : Inv (2 ^ (x.size + y.size)) (trace x y j) := by
    induction j with
    | zero =>
      exact initial Nat.one_le_two_pow (Nat.size_le.mp (Nat.le_add_right _ _)).le
        (Nat.size_le.mp (Nat.le_add_left _ _)).le
    | succ j ih => rw [trace_succ]; exact ih.step
  have hw := h.width
  rw [Nat.size_pow] at hw
  omega

end BinaryPT.BitBezout
