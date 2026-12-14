import BinaryPT.Syntax

/-!
# Bit lengths for binary arithmetic

The extended Euclidean algorithm maintains a weighted bound separately
for each column. This gives a linear bit bound even for signed coefficients.
The bound for exponentiation depends on the *value* of the exponent.
-/

namespace BinaryPT

theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  have ha : a < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_left _ _)
  have hb : b < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_right _ _)
  rw [Nat.size_le, pow_succ, Nat.mul_two]
  exact Nat.add_lt_add ha hb

theorem size_sub_le (a b : ℕ) : (a - b).size ≤ a.size :=
  Nat.size_le_size (Nat.sub_le _ _)

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem size_div_le (a b : ℕ) : (a / b).size ≤ a.size :=
  Nat.size_le_size (Nat.div_le_self _ _)

theorem size_mod_le (a b : ℕ) : (a % b).size ≤ a.size :=
  Nat.size_le_size (Nat.mod_le _ _)

theorem size_pow_le (a b : ℕ) : (a ^ b).size ≤ a.size * b + 1 := by
  have h := Nat.size_le_size (Nat.pow_le_pow_left (Nat.lt_size_self a).le b)
  rwa [← pow_mul, Nat.size_pow] at h

theorem size_toNat_le (b : Bool) : b.toNat.size ≤ 1 := by
  cases b <;> decide

theorem size_size_le (a : ℕ) : a.size.size ≤ a.size :=
  Nat.size_le_size (Nat.size_le.mpr Nat.lt_two_pow_self)

theorem log2_le_size (a : ℕ) : a.log2 ≤ a.size := by
  by_cases ha : a = 0
  · simp [ha]
  exact (Nat.lt_size.mpr (Nat.log2_self_le ha)).le

theorem size_log2_le (a : ℕ) : a.log2.size ≤ a.size :=
  Nat.size_le_size (Nat.log2_le_self a)

theorem clog_two_eq_size_pred (a : ℕ) : Nat.clog 2 a = a.pred.size := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two, Nat.size_le, Nat.pred_eq_sub_one]
  have : 0 < (2 : ℕ) ^ k := Nat.pow_pos (by decide)
  omega

theorem size_gcd_le (a b : ℕ) : (a.gcd b).size ≤ max a.size b.size := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  exact (Nat.size_le_size (Nat.gcd_le_left b ha)).trans (le_max_left _ _)

/-- The last inequality bounds a full update, including the quotient product. -/
def BezoutColumn (m x y : ℕ) (s t : ℤ) : Prop :=
  s.natAbs ≤ m ∧ t.natAbs ≤ m ∧ x * t.natAbs + y * s.natAbs ≤ m

theorem BezoutColumn.step {m x y : ℕ} {s t : ℤ} (h : BezoutColumn m x y s t) (hx : 0 < x) :
    BezoutColumn m (y % x) x (t - (y : ℤ) / x * s) s := by
  let z := (y : ℤ) / x * s
  have hz : z.natAbs = (y / x) * s.natAbs := by
    unfold z
    rw [Int.natAbs_mul, ← Int.natCast_ediv, Int.natAbs_natCast]
  have hw : x * (t.natAbs + z.natAbs) + (y % x) * s.natAbs ≤ m := by
    rw [hz, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul,
      Nat.add_comm (x * (y / x)), Nat.mod_add_div]
    exact h.2.2
  have hn := Int.natAbs_sub_le t z
  have hsum := (Nat.le_mul_of_pos_left _ hx).trans ((Nat.le_add_right _ _).trans hw)
  refine ⟨hn.trans hsum, h.1, ?_⟩
  rw [Nat.add_comm]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ hn) le_rfl).trans hw

private theorem xgcdAux_bound {x y m n : ℕ} {s t s' t' : ℤ}
    (hs : BezoutColumn m x y s s') (ht : BezoutColumn n x y t t') :
    (Nat.xgcdAux x s t y s' t').2.1.natAbs ≤ m ∧
    (Nat.xgcdAux x s t y s' t').2.2.natAbs ≤ n := by
  induction x, y using Nat.gcd.induction generalizing s t s' t' with
  | H0 =>
    rw [Nat.xgcd_zero_left]
    exact ⟨hs.2.1, ht.2.1⟩
  | H1 x y hx ih =>
    rw [Nat.xgcdAux_rec hx]
    exact ih (hs.step hx) (ht.step hx)

/-- Each coefficient fits within the opposite input or 1, including at (0,0). -/
theorem bezout_abs_le (a b : ℕ) :
    (a.gcdA b).natAbs ≤ max 1 b ∧ (a.gcdB b).natAbs ≤ max 1 a := by
  have ha : BezoutColumn (max 1 b) a b 1 0 := by simp [BezoutColumn]
  have hb : BezoutColumn (max 1 a) a b 0 1 := by simp [BezoutColumn]
  have h := xgcdAux_bound ha hb
  rwa [Nat.xgcdAux_val, Nat.xgcd_val] at h

private theorem size_max_one_le (a : ℕ) : (max 1 a).size ≤ max 1 a.size := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rw [max_eq_right ha]
  exact le_max_right _ _

theorem size_gcdA_le (a b : ℕ) : (a.gcdA b).natAbs.size ≤ max 1 b.size :=
  (Nat.size_le_size (bezout_abs_le a b).1).trans (size_max_one_le b)

theorem size_gcdB_le (a b : ℕ) : (a.gcdB b).natAbs.size ≤ max 1 a.size :=
  (Nat.size_le_size (bezout_abs_le a b).2).trans (size_max_one_le a)

end BinaryPT
