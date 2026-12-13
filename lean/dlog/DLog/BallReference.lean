import DLog.BallFourier

/-!
# Finite rational reference evaluator for the two ball solvers

For small test instances each lattice point can be evaluated directly.
This implementation materializes the finite domain. Its correctness is
independent of the fast evaluator and gives no fast running-time bound.
-/

namespace DLog.BallReference

open Finset DLog.BallPhase DLog.BallFourier DLog.RationalInput

/-- The factor `2^(2*b)` in the domain size costs two extra bits per unit
of `b` in the pointwise error bound. -/
def direct (T : Task) : ℚ × ℚ :=
  ∑ z ∈ T.domain, Exponentials.unitRoot (turn T.A T.c z.1 z.2) (22 * T.b)

theorem value_sum {α : Type*} (s : Finset α) (f : α → ℚ × ℚ) :
    value (∑ z ∈ s, f z) = ∑ z ∈ s, value (f z) := by
  apply Complex.ext <;> simp [value, Prod.fst_sum, Prod.snd_sum, Complex.re_sum, Complex.im_sum]

theorem error (T : Task) (hcard : T.domain.card ≤ 2 ^ (2 * T.b)) :
    Close (interpret direct) T := by
  rw [Close, interpret, direct, value_sum, Task.target, ← sum_sub_distrib]
  have h := norm_sum_le_of_le T.domain
    (f := fun z => value (Exponentials.unitRoot (turn T.A T.c z.1 z.2) (22 * T.b)) -
      Complex.exp (2 * Real.pi * Complex.I * (turn T.A T.c z.1 z.2 : ℂ)))
    (n := fun _ => (1 / 2 : ℝ) ^ (22 * T.b)) (fun _ _ => Exponentials.unitRoot_error _ _)
  refine h.trans ?_
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ (2 : ℝ) ^ (2 * T.b) * (1 / 2 : ℝ) ^ (22 * T.b) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by
      rw [show 22 * T.b = 2 * T.b + 20 * T.b by omega, pow_add, ← mul_assoc,
        ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul]

variable {p r d : ℕ}

theorem direct_local [Fact p.Prime] [Fact r.Prime] (Q : BallCRT.Query p)
    (hf : Q.Fits) : Local Q r (interpret direct) := by
  intro j _ t _
  apply error
  rw [Task.domain, card_product, Data.card_filterBox]
  have h := card_points (r := r) Q hf j
  rw [points, card_product] at h
  exact h

theorem count_eq [Fact p.Prime] (Q : BallCRT.Query p) (hf : Q.Fits) :
    BallFourier.count direct Q =
      (BallSearch.count Q.g Q.B Q.C Q.k Q.N Q.h : ZMod p) := by
  refine BallFourier.count_eq Q hf fun _ _ r hr => ?_
  have : Fact r.Prime := ⟨(Q.prime_spec hr).1⟩
  exact direct_local Q hf

theorem accurate [Fact p.Prime] (g h : (ZMod p)ˣ) (hd : 0 < d) :
    Accurate g h d (interpret direct) :=
  accurate_of_valid hd (fun T hv => error T hv.size)

theorem solve_correct [Fact p.Prime] (g h : (ZMod p)ˣ) (hd : 0 < d) :
    match BallFourier.solve g h d direct with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallFourier.solve_correct hd (accurate g h hd)

theorem solveBall_correct [Fact p.Prime] (g h : (ZMod p)ˣ) :
    match BallFourier.solveBall g h direct with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallFourier.solveBall_correct (accurate g h (ball_digits_pos p))

theorem solvePair_correct [Fact p.Prime] (g h : (ZMod p)ˣ) :
    match BallFourier.solvePair g h direct with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallFourier.solvePair_correct (accurate g h (pair_digits_pos p))

end DLog.BallReference
