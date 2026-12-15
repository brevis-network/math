import DLog.Polyspace.MomentTable

/-!
# Exact evaluation by binary splitting

A decoded row zⱼ is the Gaussian integer D S^j j! Iⱼ. At an argument
a/b, combine adjacent segments without forming a rational number at
every order. The exponent of two in b can be applied by shifts. The
Python vector implementation uses this evaluation order.
-/

namespace DLog.MomentSplit

open ModularIntegral FaceMoments Finset IntegralError

structure Segment where
  num : Whole
  gain : ℤ
  align : ℕ

def empty : Segment := ⟨0, 1, 1⟩

def join (l r : Segment) : Segment :=
  ⟨l.num * (r.align : Whole) + r.num * (l.gain : Whole),
    l.gain * r.gain, l.align * r.align⟩

theorem join_empty (l : Segment) : join l empty = l := by
  cases l
  simp [join, empty]

theorem join_assoc (l m r : Segment) : join (join l m) r = join l (join m r) := by
  simp only [join, Segment.mk.injEq, Int.cast_mul, Nat.cast_mul, mul_assoc, and_true]
  ring

/-- A linear fold is used as the specification of the balanced tree. -/
def linear (t : ℕ → Segment) (lo : ℕ) : ℕ → Segment
  | 0 => empty
  | n+1 => join (linear t lo n) (t (lo+n))

theorem linear_add (t : ℕ → Segment) (lo m n : ℕ) :
    linear t lo (m+n) = join (linear t lo m) (linear t (lo+m) n) := by
  induction n with
  | zero => rw [Nat.add_zero, linear, join_empty]
  | succ n ih =>
    rw [← Nat.add_assoc, linear, linear, ih, join_assoc, Nat.add_assoc lo m n]

def split (t : ℕ → Segment) (lo n : ℕ) : Segment :=
  if n < 2 then linear t lo n else
    let k := n/2
    join (split t lo k) (split t (lo+k) (n-k))
termination_by n
decreasing_by all_goals omega

/-- Covers odd lengths and the empty segment. -/
theorem split_eq (t : ℕ → Segment) (lo n : ℕ) : split t lo n = linear t lo n := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    rw [split]
    split_ifs with hn
    · rfl
    · dsimp only
      rw [ih _ (by omega) lo, ih _ (by omega) (lo+n/2), ← linear_add,
        Nat.add_sub_of_le (by omega)]

def entry (z : ℕ → Whole) (a : ℤ) (b S i : ℕ) : Segment :=
  ⟨z i, a, i*S*b⟩

theorem linear_gain (z : ℕ → Whole) (a : ℤ) (b S n : ℕ) :
    (linear (entry z a b S) 0 n).gain = a^n := by
  induction n with
  | zero => simp [linear, empty]
  | succ n ih => simp only [linear, join, entry, ih, pow_succ]

def exactValue (z : ℕ → Whole) (a : ℤ) (b S D n : ℕ) : Exact :=
  whole (split (entry z a b S) 0 (n+1)).num /
    ((D : Exact) * S^n * n.factorial * b^n)

/-- The split integer numerator represents the same polynomial as the
sum of separately normalized moments at any rational argument. -/
theorem aligned (z : ℕ → Whole) (a : ℤ) (b S D n : ℕ) (hb : 0 < b)
    (v : ℕ → Exact)
    (hv : ∀ j ≤ n, whole (z j) = (D : Exact) * S^j * j.factorial * v j) :
    whole (linear (entry z a b S) 0 (n+1)).num =
      (D : Exact) * S^n * n.factorial * b^n * ∑ j ∈ range (n+1), ((a : Exact)/b)^j * v j := by
  induction n with
  | zero => simp [linear, entry, join, empty, hv 0 le_rfl]
  | succ n ih =>
    have prev := ih (fun j hj => hv j (hj.trans (Nat.le_succ n)))
    rw [linear, join, linear_gain, map_add, map_mul, map_mul, prev, map_intCast,
      Nat.zero_add, entry, hv _ le_rfl, sum_range_succ (n := n+1), map_natCast]
    have hb' : (b : Exact) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    simp only [Int.cast_pow, Nat.cast_mul, Nat.factorial_succ, Nat.cast_add,
      Nat.cast_one, div_pow]
    field_simp
    ring

theorem exactValue_eq (z : ℕ → Whole) (a : ℤ) (b S D n : ℕ)
    (hb : 0 < b) (hs : 0 < S) (hd : 0 < D) (v : ℕ → Exact)
    (hv : ∀ j ≤ n, whole (z j) = (D : Exact) * S^j * j.factorial * v j) :
    exactValue z a b S D n = ∑ j ∈ range (n+1), ((a : Exact)/b)^j * v j := by
  have h : (D : Exact) * S^n * n.factorial * b^n ≠ 0 := by
    have h₁ : (D : Exact) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h₂ : (S : Exact) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    have h₃ : (b : Exact) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have h₄ : (n.factorial : Exact) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ (pow_ne_zero _ h₂)) h₄) (pow_ne_zero _ h₃)
  rw [exactValue, split_eq, aligned z a b S D n hb v hv, mul_div_cancel_left₀ _ h]

/-- The scaled row is integral, so taking floors simply extracts its
signed numerator pair. The total function also covers unused indices. -/
def integers (x : Exact) : Whole := ⟨⌊x.re⌋, ⌊x.im⌋⟩

theorem integers_eq {x : Exact} (hx : x ∈ whole.range) : whole (integers x) = x := by
  obtain ⟨z, rfl⟩ := RingHom.mem_range.mp hx
  have h : integers (whole z) = z := by
    ext <;> simp [integers, whole, onPair]
  rw [h]

def rows {n : ℕ} (v : Vector Exact n) (S D j : ℕ) : Whole :=
  if h : j < n then integers ((D : Exact) * S^j * j.factorial * v.get ⟨j,h⟩) else 0

theorem rows_eq (p : Leaf) {S D j : ℕ}
    (hS : MomentDenominator.coefficientDen p ∣ S)
    (hD : MomentDenominator.axisDen p.degree ^ p.dim ∣ D) (hj : j ≤ p.degree) :
    whole (rows (MomentTable.compute p) S D j) =
      (D : Exact) * S^j * j.factorial * moment (polynomial p.A p.u p.c) j := by
  rw [rows, dif_pos (Nat.lt_succ_of_le hj), MomentTable.compute_eq]
  apply integers_eq
  simpa only [Nat.cast_mul, Nat.cast_pow] using MomentDenominator.row_clears p hS hD hj

/-- The caller may include a common additional binary shift in D. -/
def evaluateWith (p : Leaf) (a : ℤ) (b S D : ℕ) : Exact :=
  let v := MomentTable.compute p
  exactValue (rows v S D) a b S D p.degree

theorem compatible (p : Leaf) (a : ℤ) {b S D : ℕ} (hb : 0 < b) (hs : 0 < S) (hd : 0 < D)
    (hS : MomentDenominator.coefficientDen p ∣ S)
    (hD : MomentDenominator.axisDen p.degree ^ p.dim ∣ D) :
    evaluateWith p a b S D = MomentTable.evaluateAt p ((a : Exact)/b) := by
  let v := moment (polynomial p.A p.u p.c)
  rw [evaluateWith, exactValue_eq _ a b S D p.degree hb hs hd v
    (fun _ hj => rows_eq p hS hD hj), MomentTable.evaluateAt, MomentTable.horner_eq]
  simp only [MomentTable.compute_eq]
  exact (Fin.sum_univ_eq_sum_range (fun j => ((a : Exact)/b)^j * v j) _).symm

/-- A fully specified evaluator using the least common multiples. -/
def evaluate (p : Leaf) (r : ℚ) : Exact :=
  evaluateWith p r.num r.den (MomentDenominator.coefficientDen p)
    (MomentDenominator.axisDen p.degree ^ p.dim)

theorem evaluate_eq (p : Leaf) (r : ℚ) :
    evaluate p r = MomentTable.evaluateAt p (r : Exact) := by
  rw [evaluate, compatible p r.num (Rat.pos r) (MomentDenominator.coefficientDen_pos p)
    (pow_pos (MomentDenominator.axisDen_pos _) _) (dvd_refl _) (dvd_refl _), Rat.cast_def]

theorem moments_eq {p : Leaf} {ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Valid ℓ) :
    evaluate p (dyadicPi ℓ) = p.moments ℓ :=
  (evaluate_eq p _).trans (MomentTable.moments_eq hℓ hp)

end DLog.MomentSplit
