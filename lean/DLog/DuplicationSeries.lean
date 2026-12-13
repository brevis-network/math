import DLog.DuplicationDyadic

/-!
# Small arguments and rounded Horner evaluation

Divide the argument by a power of two. The small-argument polynomial is
evaluated from the highest term down with a dyadic rounding after every
step. Rounded squarings restore the original scale. Thus intermediate
denominators do not contain large powers of an approximation to π.
-/

namespace DLog.DuplicationTable

open DLog.Exponentials (mul divNat value_add value_mul value_divNat)
open DLog.Precision (eps eps_pos eps_anti)
open DLog.RationalInput (value)

/-- The variable `m` counts the factors of the factorial already removed. -/
def horner (z : Pair) (p : ℕ) : ℕ → ℕ → Pair
  | _, 0 => (1, 0)
  | m, n + 1 => roundPair p ((1, 0) + divNat (mul z (horner z p (m+1) n)) (m+1))

private noncomputable def polynomial (z : ℂ) : ℕ → ℕ → ℂ
  | _, 0 => 1
  | m, n + 1 => 1 + z * polynomial z (m+1) n / ((m+1 : ℕ) : ℂ)

private theorem polynomial_spec (z : ℂ) (m n : ℕ) :
    z ^ m / m.factorial * polynomial z m n =
      ∑ i ∈ Finset.range (n+1), z ^ (m+i) / (m+i).factorial := by
  induction n generalizing m with
  | zero => simp [polynomial]
  | succ n ih =>
    calc
      _ = z ^ m / m.factorial +
          z ^ (m+1) / (m+1).factorial * polynomial z (m+1) n := by
        rw [polynomial, Nat.factorial_succ, Nat.cast_mul, pow_succ, div_mul_eq_div_div]
        ring
      _ = _ := by
        rw [Finset.sum_range_succ', ih, add_comm]
        simp only [Nat.add_zero, Nat.add_succ, Nat.succ_add]

private theorem polynomial_zero (z : Pair) (g : ℕ) :
    polynomial (value z) 0 (g+5) = value (Exponentials.taylor z 1 g) := by
  rw [Exponentials.taylor, (Exponentials.series_spec _ _).1]
  have he : Exponentials.terms 1 g = g + 5 + 1 := by unfold Exponentials.terms; omega
  rw [he]
  simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.zero_add]
    using polynomial_spec (value z) 0 (g+5)

private theorem value_one : value (1, 0) = 1 := by
  apply Complex.ext <;> simp [value]

private theorem horner_error (z : Pair) (hz : ‖value z‖ ≤ 1 / 2) (p m n : ℕ) :
    ‖polynomial (value z) m n - value (horner z p m n)‖ ≤ 2 * eps p := by
  induction n generalizing m with
  | zero => simp only [polynomial, horner, value_one, sub_self, norm_zero]; linarith [eps_pos p]
  | succ n ih =>
    let y := (1, 0) + divNat (mul z (horner z p (m+1) n)) (m+1)
    have h : ‖polynomial (value z) m (n+1) - value y‖ ≤ eps p := by
      rw [polynomial, show y = _ from rfl, value_add, value_one, value_divNat, value_mul,
        add_sub_add_left_eq_sub, div_sub_div_same, ← mul_sub, norm_div, norm_mul,
        Complex.norm_natCast]
      refine (div_le_self (by positivity) (by norm_cast; omega)).trans ?_
      exact (mul_le_mul hz (ih (m+1)) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    rw [horner]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (value y) _).trans
      ((add_le_add h (roundPair_error p y)).trans ?_)
    linarith [eps_pos p]

/-! ## Integer implementation of the same rounded polynomial -/

private abbrev IPair := ℤ × ℤ

private def nearestDiv (x b : ℤ) : ℤ := (2 * x + b) / (2 * b)

private theorem nearestDiv_eq (x : ℤ) {b : ℤ} (hb : 0 < b) :
    nearestDiv x b = round ((x : ℚ) / b) := by
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  have ht : 0 < 2 * b := by omega
  have ht' : 0 < ((2 * b : ℤ) : ℚ) := by exact_mod_cast ht
  have he : (x : ℚ) / b + 1 / 2 = ((2 * x + b : ℤ) : ℚ) / ((2 * b : ℤ) : ℚ) := by
    push_cast
    field_simp
  rw [round_eq, he, eq_comm, Int.floor_eq_iff, le_div_iff₀ ht', div_lt_iff₀ ht', nearestDiv]
  exact ⟨by exact_mod_cast Int.ediv_mul_le (2 * x + b) ht.ne',
    by exact_mod_cast Int.lt_ediv_add_one_mul_self (2 * x + b) ht⟩

private def withDen (b : ℤ) (z : IPair) : Pair :=
  ((z.1 : ℚ) / b, (z.2 : ℚ) / b)

private def commonDen (z : Pair) : ℤ := (z.1.den : ℤ) * z.2.den

private def commonNum (z : Pair) : IPair :=
  (z.1.num * z.2.den, z.2.num * z.1.den)

private theorem commonDen_pos (z : Pair) : 0 < commonDen z :=
  mul_pos (by exact_mod_cast z.1.den_pos) (by exact_mod_cast z.2.den_pos)

private theorem common_eq (z : Pair) : withDen (commonDen z) (commonNum z) = z := by
  have hx : (z.1.den : ℚ) ≠ 0 := by exact_mod_cast z.1.den_ne_zero
  have hy : (z.2.den : ℚ) ≠ 0 := by exact_mod_cast z.2.den_ne_zero
  apply Prod.ext <;> simp only [withDen, commonDen, commonNum, Int.cast_mul, Int.cast_natCast]
  · rw [mul_div_mul_right _ _ hy, Rat.num_div_den]
  · rw [mul_comm (z.1.den : ℚ), mul_div_mul_right _ _ hx, Rat.num_div_den]

/-- The accumulator has fixed denominator `s`. Its next rounded numerator
uses only integer products, sums and two Euclidean divisions. -/
private def integerStep (z : IPair) (b s : ℤ) (j : ℕ) (v : IPair) : IPair :=
  let w := b * j
  (nearestDiv (s * w + (z.1 * v.1 - z.2 * v.2)) w,
   nearestDiv (z.1 * v.2 + z.2 * v.1) w)

private theorem integerStep_eq (z : IPair) {b : ℤ} (hb : 0 < b) (p j : ℕ) (hj : 0 < j)
    (v : IPair) :
    withDen (2 ^ p) (integerStep z b (2 ^ p) j v) =
      roundPair p ((1, 0) + divNat (mul (withDen b z) (withDen (2 ^ p) v)) j) := by
  have hw : 0 < b * (j : ℤ) := mul_pos hb (by exact_mod_cast hj)
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  have hj' : 0 < (j : ℚ) := by exact_mod_cast hj
  apply Prod.ext <;>
    simp only [withDen, integerStep, nearestDiv_eq _ hw, roundPair, grid, Prod.fst_add,
      Prod.snd_add, divNat, Exponentials.mul] <;>
    push_cast <;> congr 3 <;> field_simp
  ring

private def integerLoop (z : IPair) (b s : ℤ) (m n : ℕ) : IPair :=
  n.fold (fun i _ v => integerStep z b s (m + n - i) v) (s, 0)

private theorem integerLoop_succ (z : IPair) (b s : ℤ) (m n : ℕ) :
    integerLoop z b s m (n+1) =
      integerStep z b s (m+1) (integerLoop z b s (m+1) n) := by
  rw [integerLoop, Nat.fold_succ, show m + (n+1) - n = m+1 by omega,
    show m + (n+1) = m+1+n by omega]
  rfl

@[noinline] private def fixedHorner (z : Pair) (p m n : ℕ) : Pair :=
  withDen (2 ^ p) (integerLoop (commonNum z) (commonDen z) (2 ^ p) m n)

private theorem fixedHorner_eq (z : Pair) (p m n : ℕ) :
    fixedHorner z p m n = horner z p m n := by
  induction n generalizing m with
  | zero =>
    simp [fixedHorner, integerLoop, withDen, horner]
  | succ n ih =>
    rw [fixedHorner, integerLoop_succ, integerStep_eq _ (commonDen_pos z) _ _ (Nat.succ_pos _),
      common_eq, horner, ← ih]
    rfl

/-- Square a complex dyadic, projecting back to the same grid at each step. -/
def squares (p : ℕ) (z : Pair) : ℕ → Pair
  | 0 => z
  | k + 1 =>
    let y := squares p z k
    roundPair p (mul y y)

private theorem square_error {x : ℂ} {z : Pair} {e : ℝ} {p : ℕ}
    (hx : ‖x‖ ≤ 1) (he : ‖x - value z‖ ≤ e) (he₁ : e ≤ 1) (hp : eps p ≤ e) :
    ‖x ^ 2 - value (roundPair p (mul z z))‖ ≤ 4 * e := by
  have h := Precision.mul_error hx (Precision.approx_unit_le_two hx he he₁) he he
  rw [sq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (value (mul z z)) _).trans ?_
  rw [← value_mul] at h
  exact (add_le_add h (roundPair_error p (mul z z))).trans (by linarith [eps_pos p])

def guard (p k : ℕ) : ℕ := p + 2 * k + 3

private theorem budget (p k : ℕ) :
    (4 : ℝ) ^ k * (2 * eps (guard p k)) = eps (p + 2) := by
  rw [← mul_assoc, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ]
  exact Precision.scale_eps (by unfold guard; omega)

private theorem squares_error {p k : ℕ} {x : ℂ} {z : Pair}
    (hx : x.re ≤ 0) (hz : ‖Complex.exp x - value z‖ ≤ 2 * eps (guard p k))
    (n : ℕ) (hn : n ≤ k) :
    ‖Complex.exp (2 ^ n * x) - value (squares (guard p k + 2) z n)‖ ≤
      (4 : ℝ) ^ n * (2 * eps (guard p k)) := by
  induction n with
  | zero => simpa only [squares, pow_zero, one_mul] using hz
  | succ n ih =>
    have h := ih (Nat.le_of_succ_le hn)
    have hnorm : ‖Complex.exp (2 ^ n * x)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      rw [show (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hx
    have hsmall : (4 : ℝ) ^ n * (2 * eps (guard p k)) ≤ 1 := by
      apply le_trans _ ((budget p k).trans_le (Precision.eps_le_one _))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
        (by linarith [eps_pos (guard p k)])
    have hgrid : eps (guard p k + 2) ≤ (4 : ℝ) ^ n * (2 * eps (guard p k)) := by
      calc
        _ ≤ eps (guard p k) := eps_anti (Nat.le_add_right _ _)
        _ ≤ 2 * eps (guard p k) := by linarith [eps_pos (guard p k)]
        _ ≤ _ := le_mul_of_one_le_left (by linarith [eps_pos (guard p k)])
          (one_le_pow₀ (by norm_num))
    rw [squares, pow_succ' (2 : ℂ), mul_assoc, two_mul, Complex.exp_add,
      ← sq, pow_succ' (4 : ℝ), mul_assoc]
    exact square_error hnorm h hsmall hgrid

/-- Approximate `exp(2^k * x)` when `z` is close to the small argument `x`. -/
def scaledExp (p k : ℕ) (z : Pair) : Pair :=
  let g := guard p k
  let start := fixedHorner z (g + 2) 0 (g + 5)
  roundPair p (squares (g + 2) start k)

theorem scaledExp_error (p k : ℕ) {z : Pair} {x : ℂ}
    (hz : ‖value z‖ ≤ 1 / 2) (hx : x.re ≤ 0)
    (hδ : ‖value z - x‖ ≤ eps (guard p k + 2)) :
    ‖Complex.exp (2 ^ k * x) - value (scaledExp p k z)‖ ≤ eps p := by
  simp only [scaledExp, fixedHorner_eq]
  let g := guard p k
  let start := horner z (g+2) 0 (g+5)
  have hstart : ‖Complex.exp x - value start‖ ≤ 2 * eps g := by
    have hp : ‖Complex.exp x - polynomial (value z) 0 (g+5)‖ ≤ eps g := by
      rw [polynomial_zero, norm_sub_rev]
      exact Exponentials.taylor_error (hz.trans (by norm_num)) hx hδ
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add hp (horner_error z hz (g+2) 0 (g+5))).trans ?_)
    rw [eps_add]
    linarith [eps_pos g]
  have he := (squares_error hx hstart k le_rfl).trans_eq (budget p k)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he (roundPair_error p _)).trans ?_)
  rw [eps_add]
  linarith

end DLog.DuplicationTable
