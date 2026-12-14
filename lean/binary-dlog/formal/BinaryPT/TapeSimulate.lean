import BinaryPT.TapeSweep

/-!
# Quadratic simulation by a standard single-tape machine

One stack transition costs six steps plus three times the output width.
The width grows by at most two per transition. Summing this progression
bounds the number of successful TM0 steps through the first halt.
-/

namespace BinaryPT.SingleTape

open StackVM Turing

private theorem duration_step {w w' j n : ℕ} (hw : w' ≤ w + 2)
    (hj : j ≤ 3 * n * (w' + n + 3)) :
    6 + 3 * w' + j ≤ 3 * (n + 1) * (w + (n + 1) + 3) := by
  calc
    _ ≤ 6 + 3 * (w + 2) + 3 * n * (w + 2 + n + 3) :=
      Nat.add_le_add (by omega) (hj.trans (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega

variable {m : Machine} {n : ℕ}

/-- The bound also covers halted initial configurations and unused stack time. -/
theorem simulate_executes {c : m.State} {t : Store} (h : m.Executes c t n) :
    ∃ j, j ≤ 3 * n * (width c.2 + n + 3) ∧
      Steps m j ⟨.ready c.1, Tape.mk₁ (columns c.2)⟩ ⟨.ready none, Tape.mk₁ (columns t)⟩ := by
  induction h with
  | done => exact ⟨0, Nat.zero_le _, .refl⟩
  | @next q s t n _ ih =>
    obtain ⟨j, hj, hr⟩ := ih
    have hw : width (m.step (some q, s)).2 ≤ width s + 2 :=
      width_perform s (m.trans q (observe s)).2
    exact ⟨_, duration_step hw hj, (simulate_step m q s).trans hr⟩

variable {x y : Word}

/-- The standard initial and final tapes use only the two embedded symbols.
The entire tape, including all auxiliary tracks, is restored at the halt. -/
theorem simulate_tight (h : m.Runs (io x []) (io y []) n) :
    ∃ j, j ≤ 3 * n * (x.length + n + 3) ∧
      Steps m j (TM0.init (x.map embed)) ⟨.ready none, Tape.mk₁ (y.map embed)⟩ ∧
      TM0.step (machine m) ⟨.ready none, Tape.mk₁ (y.map embed)⟩ = none := by
  obtain ⟨j, hj, hr⟩ := simulate_executes h
  simp only [width_io, columns_io] at hj hr
  exact ⟨j, hj, hr, halt_step _ _⟩

theorem simulate (h : m.Runs (io x []) (io y []) n) :
    ∃ j, j ≤ 16 * n * (x.length + n + 1) ∧
      Steps m j (TM0.init (x.map embed)) ⟨.ready none, Tape.mk₁ (y.map embed)⟩ ∧
      TM0.step (machine m) ⟨.ready none, Tape.mk₁ (y.map embed)⟩ = none := by
  obtain ⟨j, hj, hr⟩ := simulate_tight h
  refine ⟨j, hj.trans ?_, hr⟩
  rw [Nat.mul_right_comm 3 n, Nat.mul_right_comm 16 n]
  exact Nat.mul_le_mul_right n (by omega)

/-- Mathlib's partial evaluator returns precisely the embedded output word. -/
theorem eval_eq (h : m.Runs (io x []) (io y []) n) :
    TM0.eval (machine m) (x.map embed) = Part.some (ListBlank.mk (y.map embed)) := by
  obtain ⟨_, _, hr, hh⟩ := simulate h
  have he : StateTransition.eval (TM0.step (machine m)) (TM0.init (x.map embed)) =
      Part.some ⟨.ready none, Tape.mk₁ (y.map embed)⟩ :=
    Part.eq_some_iff.mpr (StateTransition.mem_eval.mpr ⟨hr.reaches, hh⟩)
  rw [TM0.eval, he, Part.map_some]
  exact congrArg Part.some (Tape.mk'_right₀ _ _)

end BinaryPT.SingleTape
