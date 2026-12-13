import DLog.Poisson
import DLog.ExactBall

/-!
# Integer balls for signed positional representations

A Gaussian majorant counts points without assuming uniqueness of their
represented integers. The coefficient and offset estimates are independent
of the counting argument.
-/

namespace DLog.IntegerBall

open Finset

variable {a B k N p : ℕ}

/-- Squared Euclidean length, using natural numbers for the budget. -/
def normSq (x : Fin k → ℤ) : ℕ := ∑ i, (x i).natAbs ^ 2

/-- Signed positional offset, with the least significant coordinate first. -/
def offset (B : ℕ) {k : ℕ} (x : Fin k → ℤ) : ℤ := ∑ i, x i * (B : ℤ) ^ i.val

/-- A finite integer ball with its boundary included. -/
def ball (k N : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ : Fin k =>
    ExactBall.integerInterval (-(Nat.sqrt N : ℤ)) (Nat.sqrt N)).filter fun x => normSq x ≤ N

theorem coord_sq_le (x : Fin k → ℤ) (i : Fin k) : (x i).natAbs ^ 2 ≤ normSq x :=
  Finset.single_le_sum (f := fun j => (x j).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ i)

@[simp] theorem mem_ball {x : Fin k → ℤ} : x ∈ ball k N ↔ normSq x ≤ N := by
  rw [ball, mem_filter, Fintype.mem_piFinset]
  refine and_iff_right_of_imp fun hx i => ?_
  rw [ExactBall.integerInterval_eq, mem_Icc, ← abs_le, ← Int.natCast_natAbs,
    Int.ofNat_le, Nat.le_sqrt, ← sq]
  exact (coord_sq_le x i).trans hx

theorem coord_le {x : Fin k → ℤ} (hx : normSq x ≤ a * B ^ 2) (i : Fin k) :
    (x i).natAbs ≤ a * B := by
  apply (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
  rw [mul_pow]
  exact ((coord_sq_le x i).trans hx).trans
    (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) a))

/-- Ordinary base-`B` digits in any shorter dimension fit the full budget. -/
theorem normSq_le_of_coord (hk : k ≤ a) {x : Fin k → ℤ} (hx : ∀ i, (x i).natAbs ≤ B) :
    normSq x ≤ a * B ^ 2 := by
  calc
    normSq x ≤ ∑ _ : Fin k, B ^ 2 := sum_le_sum fun i _ => Nat.pow_le_pow_left (hx i) _
    _ = k * B ^ 2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hk

theorem normSq_lt_of_coord (hk : 0 < k) {x : Fin k → ℤ} (hx : ∀ i, (x i).natAbs < B) :
    normSq x < k * B ^ 2 := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  calc
    normSq x < ∑ _ : Fin k, B ^ 2 :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
        pow_lt_pow_left₀ (hx i) (Nat.zero_le _) (by decide)
    _ = _ := by simp

private theorem geom_lt (hB : 2 ≤ B) (k : ℕ) :
    (B : ℤ) * (∑ i ∈ range k, (B : ℤ) ^ i) < 2 * (B : ℤ) ^ k := by
  have h : (2 : ℤ) ≤ B := by exact_mod_cast hB
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ← pow_succ']
    have hmul := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (B : ℤ) ^ k)
    rw [← pow_succ'] at hmul
    linarith only [ih, hmul]

/-- All signed offsets satisfy the strict bound used in the order query. -/
theorem offset_lt (ha : 0 < a) (hB : 2 ≤ B) {x : Fin k → ℤ} (hx : normSq x ≤ a * B ^ 2) :
    |offset B x| < 2 * (a : ℤ) * (B : ℤ) ^ k := by
  calc
    |offset B x| ≤ ∑ i, |x i * (B : ℤ) ^ i.val| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, ((a : ℤ) * B) * (B : ℤ) ^ i.val := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (B : ℤ) ^ i.val)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Int.natCast_natAbs]
      exact_mod_cast coord_le hx i
    _ = (a : ℤ) * (B * ∑ i ∈ range k, (B : ℤ) ^ i) := by
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => (B : ℤ) ^ i), mul_assoc]
    _ < (a : ℤ) * (2 * B ^ k : ℤ) := mul_lt_mul_of_pos_left (geom_lt hB k) (by positivity)
    _ = 2 * (a : ℤ) * (B : ℤ) ^ k := by ring

open Real

theorem normSq_cast (x : Fin k → ℤ) :
    (normSq x : ℝ) = ∑ i, (x i : ℝ) ^ 2 := by
  simp only [normSq, Nat.cast_sum, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]

private theorem gaussian_majorant (hB : 0 < B) {x : Fin k → ℤ}
    (hx : normSq x ≤ a * B ^ 2) :
    1 ≤ exp (π * a) * Poisson.sample (fun _ : Fin k => (B : ℝ)) 0 x := by
  have hr : (normSq x : ℝ) / (B : ℝ) ^ 2 ≤ a := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hx
  simp only [Poisson.sample, Poisson.gauss, Pi.zero_apply, sub_zero, div_pow,
    ← Finset.sum_div, ← normSq_cast, ← Real.exp_add, Real.one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_left hr Real.pi_pos.le]

/-- Gaussian majorization in the actual dimension `k`. This applies equally
to the whole ball or to a subset selected by an additional predicate. -/
theorem card_le_gaussian (hB : 0 < B) {s : Finset (Fin k → ℤ)}
    (hs : ∀ x ∈ s, normSq x ≤ a * B ^ 2) :
    (s.card : ℝ) ≤ exp (π * a) * (1 + (B : ℝ)) ^ k := by
  let T : Fin k → ℝ := fun _ => B
  have hT : ∀ i, 0 < T i := fun _ => by unfold T; exact_mod_cast hB
  have hsum := (Poisson.hasSum_sample hT 0).summable
  have hmass : ∑ x ∈ s, Poisson.sample T 0 x ≤ (1 + (B : ℝ)) ^ k := by
    apply (hsum.sum_le_tsum s (fun _ _ => (Poisson.sample_pos _ _ _).le)).trans
    simpa [T] using Poisson.mass_sample hT 0
  calc
    (s.card : ℝ) = ∑ _x ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ s, exp (π * a) * Poisson.sample T 0 x :=
      sum_le_sum fun x hx => gaussian_majorant hB (hs x hx)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hmass (exp_pos _).le

private theorem exp_pi_le : exp π ≤ 32 := by
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by norm_num)
  rw [← exp_nat_mul]
  calc
    _ ≤ exp (((10 : ℕ) : ℝ) * 1) := exp_le_exp.mpr (by push_cast; linarith [pi_lt_d2])
    _ ≤ (11 / 4 : ℝ) ^ 10 := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
    _ ≤ _ := by norm_num

theorem gaussian_le (hB : 0 < B) (hk : k ≤ a) :
    exp (π * a) * (1 + (B : ℝ)) ^ k ≤ (64 * (B : ℝ)) ^ a := by
  calc
    _ ≤ exp (π * a) * (1 + (B : ℝ)) ^ a :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) hk) (exp_pos _).le
    _ = (exp π * (1 + (B : ℝ))) ^ a := by rw [mul_comm π, exp_nat_mul, mul_pow]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      apply (mul_le_mul_of_nonneg_right exp_pi_le (by positivity : 0 ≤ 1 + (B : ℝ))).trans
      linarith [show (1 : ℝ) ≤ B by exact_mod_cast hB]

/-- The uniform count bound includes the zero-dimensional ball. -/
theorem card_le (hB : 0 < B) (hk : k ≤ a) (hN : N ≤ a * B ^ 2) :
    (ball k N).card ≤ (64 * B) ^ a := by
  have h := card_le_gaussian (a := a) hB (s := ball k N)
    (fun _ hx => (mem_ball.mp hx).trans hN)
  exact_mod_cast h.trans (gaussian_le hB hk)

theorem card_lt (hB : 2 ≤ B) (hk : k ≤ a) (hN : N ≤ a * B ^ 2)
    (hp : (64 * B) ^ a < p) : (ball k N).card < p :=
  (card_le (by omega : 0 < B) hk hN).trans_lt hp

end DLog.IntegerBall
