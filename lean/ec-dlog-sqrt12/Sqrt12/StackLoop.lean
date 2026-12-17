import ECSolve.TraceCRTTape
import ECSolve.TraceCRTRelabel

/-!
# Space-bounded `StackVM` execution and loop combinators

Upgrades `BinaryPT.StackVM.Machine.Executes` / `Runs` with an explicit peak
space bound `W` (`SingleTape.width ≤ W` at every intermediate store):

1. `SpaceExecutes` / `SpaceRuns` with composition (`seq`, `branch`, `loop_series`).
2. Every `m.Runs s t n` automatically satisfies `SpaceRuns m s t n (width s + 2 * n)`.
3. Every `BinaryPT.P X v` compiles to a suffix-preserving `StackVM.Machine`
   running in `T = ((X i).width + 2)^k` steps with peak space
   `≤ max (2 * (X i).width + s.length) a.length + 2 * T`.
4. `SingleTape.space_simulate_executes`: simulating `SpaceRuns m s t n W` on
   `BinaryPT.SingleTape.machine m` takes at most `n * (6 + 3 * W)` TM0 steps
   (linear in `n * W`, NOT quadratic `n^2`!).
-/

namespace Sqrt12.StackLoop

open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape Turing

/-- Execution of `m` in at most `n` stack transitions where every intermediate
store has `SingleTape.width ≤ W`. -/
inductive SpaceExecutes (m : Machine) : m.State → Store → ℕ → ℕ → Prop where
  | done (t : Store) (n W : ℕ) (hw : SingleTape.width t ≤ W) :
      SpaceExecutes m (none, t) t n W
  | next {q : m.Q} {s t : Store} {n W : ℕ} (hw : SingleTape.width s ≤ W) :
      SpaceExecutes m (m.step (some q, s)) t n W →
      SpaceExecutes m (some q, s) t (n + 1) W

/-- Full run of `m` from `s` to `t` in at most `n` steps and peak space `≤ W`. -/
def SpaceRuns (m : Machine) (s t : Store) (n W : ℕ) : Prop :=
  SpaceExecutes m (some m.start, s) t n W

namespace SpaceExecutes

variable {m : Machine} {c : m.State} {s t u : Store} {i j n W W' : ℕ}

theorem to_executes (h : SpaceExecutes m c t n W) : m.Executes c t n := by
  induction h with
  | done t n _ _ => exact .done t n
  | next _ _ ih => exact .next ih

theorem mono_time (h : SpaceExecutes m c t i W) (hij : i ≤ j) :
    SpaceExecutes m c t j W := by
  induction h generalizing j with
  | done t _ W hw => exact .done t j W hw
  | @next q s t n W hw _ ih =>
      cases j with
      | zero => omega
      | succ j => exact .next hw (ih (Nat.le_of_succ_le_succ hij))

theorem mono_space (h : SpaceExecutes m c t n W) (hW : W ≤ W') :
    SpaceExecutes m c t n W' := by
  induction h with
  | done t n _ hw => exact .done t n W' (hw.trans hW)
  | next hw _ ih => exact .next (hw.trans hW) (ih hW)

theorem init_width (h : SpaceExecutes m c t n W) : SingleTape.width c.2 ≤ W := by
  cases h with
  | done _ _ _ hw => exact hw
  | next hw _ => exact hw

theorem final_width (h : SpaceExecutes m c t n W) : SingleTape.width t ≤ W := by
  induction h with
  | done _ _ _ hw => exact hw
  | next _ _ ih => exact ih

/-- Any ordinary `Executes` satisfies `SpaceExecutes` with peak space
`width c.2 + 2 * n`, because each transition grows width by at most 2. -/
theorem of_executes (h : m.Executes c t n) :
    SpaceExecutes m c t n (SingleTape.width c.2 + 2 * n) := by
  induction h with
  | done t n => exact .done t n _ (Nat.le_add_right _ _)
  | @next q s t n _ ih =>
      have hw : SingleTape.width (m.step (some q, s)).2 ≤ SingleTape.width s + 2 :=
        width_perform s (m.trans q (observe s)).2
      exact .next (Nat.le_add_right _ _) (ih.mono_space (show SingleTape.width (m.step (some q, s)).2 + 2 * n ≤ SingleTape.width s + 2 * (n + 1) by omega))

theorem redirect_to {m' : Machine} (h : SpaceExecutes m c t i W)
    (f : m.Q → m'.Q) (k : Option m'.Q)
    (sim : ∀ q v, m'.trans (f q) v = Machine.redirect f k (m.trans q v))
    (tail : SpaceExecutes m' (k, t) u j W) :
    SpaceExecutes m' (Machine.redirect f k c) u (i + j) W := by
  induction h with
  | done => exact tail.mono_time (Nat.le_add_left _ _)
  | @next q s t n W hw _ ih =>
      rw [Nat.succ_add]
      apply SpaceExecutes.next hw
      rw [Machine.step, sim]
      exact ih tail

end SpaceExecutes

namespace SpaceRuns

variable {a b : Machine} {g : View → Bool} {s t u : Store} {i j W W' : ℕ}

theorem of_runs (h : a.Runs s t i) : SpaceRuns a s t i (SingleTape.width s + 2 * i) :=
  SpaceExecutes.of_executes h

theorem mono (h : SpaceRuns a s t i W) (hij : i ≤ j) (hW : W ≤ W') :
    SpaceRuns a s t j W' :=
  (h.mono_time hij).mono_space hW

theorem seq (ha : SpaceRuns a s t i W) (hb : SpaceRuns b t u j W) :
    SpaceRuns (a.seq b) s u (i + j) W := by
  have hb' := SpaceExecutes.redirect_to (m' := a.seq b) hb Sum.inr none
    (fun _ _ => rfl) (.done u 0 W hb.final_width)
  rw [Nat.add_zero] at hb'
  exact SpaceExecutes.redirect_to (m' := a.seq b) ha Sum.inl (some (.inr b.start))
    (fun _ _ => rfl) hb'

theorem yes (hg : g (observe s) = true) (ha : SpaceRuns a s t i W) :
    SpaceRuns (Machine.branch g a b) s t (i + 1) W := by
  have ha' := SpaceExecutes.redirect_to (m' := Machine.branch g a b) ha
    (fun p => some (.inl p)) none (fun _ _ => rfl) (.done t 0 W ha.final_width)
  rw [Nat.add_zero] at ha'
  apply SpaceExecutes.next ha.init_width
  simp only [Machine.step, Machine.branch, hg, if_true, perform_idle]
  exact ha'

theorem no (hg : g (observe s) = false) (hb : SpaceRuns b s t i W) :
    SpaceRuns (Machine.branch g a b) s t (i + 1) W := by
  have hb' := SpaceExecutes.redirect_to (m' := Machine.branch g a b) hb
    (fun p => some (.inr p)) none (fun _ _ => rfl) (.done t 0 W hb.final_width)
  rw [Nat.add_zero] at hb'
  apply SpaceExecutes.next hb.init_width
  simp only [Machine.step, Machine.branch, hg, Bool.false_eq_true, if_false, perform_idle]
  exact hb'

theorem loop_stop (hg : g (observe s) = false) (hw : SingleTape.width s ≤ W) (a : Machine) :
    SpaceRuns (Machine.loop g a) s s 1 W := by
  apply SpaceExecutes.next hw
  simp only [Machine.step, Machine.loop, hg, Bool.false_eq_true, if_false, perform_idle]
  exact .done s 0 W hw

theorem loop_go (hg : g (observe s) = true) (ha : SpaceRuns a s t i W)
    (hl : SpaceRuns (Machine.loop g a) t u j W) :
    SpaceRuns (Machine.loop g a) s u (i + j + 1) W := by
  have ha' := SpaceExecutes.redirect_to (m' := Machine.loop g a) ha some (some none)
    (fun _ _ => rfl) hl
  apply SpaceExecutes.next ha.init_width
  simp only [Machine.step, Machine.loop, hg, if_true, perform_idle]
  exact ha'

/-- Iterating a space-bounded loop `n` times keeps peak space `W` completely
independent of `n`! -/
theorem loop_series (states : ℕ → Store) (n stepTime W : ℕ)
    (hgo : ∀ j < n, g (observe (states j)) = true)
    (hstep : ∀ j < n, SpaceRuns a (states j) (states (j + 1)) stepTime W)
    (hend : g (observe (states n)) = false)
    (hwend : SingleTape.width (states n) ≤ W) :
    SpaceRuns (Machine.loop g a) (states 0) (states n) (n * (stepTime + 1) + 1) W := by
  induction n generalizing states with
  | zero =>
      simpa using loop_stop hend hwend a
  | succ n ih =>
      have hrest := ih (fun j => states (j + 1))
        (fun j hj => hgo (j + 1) (Nat.succ_lt_succ hj))
        (fun j hj => hstep (j + 1) (Nat.succ_lt_succ hj))
        hend hwend
      have h1 := loop_go (hgo 0 (Nat.succ_pos n)) (hstep 0 (Nat.succ_pos n)) hrest
      have htime : stepTime + (n * (stepTime + 1) + 1) + 1 = (n + 1) * (stepTime + 1) + 1 := by
        ring
      rwa [htime] at h1

end SpaceRuns

/-- Space-bounded single-tape simulation of `SingleTape.machine m`:
running `SpaceExecutes m c t n W` takes at most `n * (6 + 3 * W)` TM0 steps
(linear in `n * W`, NOT `n^2`!). -/
theorem space_simulate_executes {m : Machine} {c : m.State} {t : Store} {n W : ℕ}
    (h : SpaceExecutes m c t n W) :
    ∃ j, j ≤ n * (6 + 3 * W) ∧
      SingleTape.Steps m j ⟨.ready c.1, Tape.mk₁ (columns c.2)⟩
        ⟨.ready none, Tape.mk₁ (columns t)⟩ := by
  induction h with
  | done t n W _ =>
      exact ⟨0, Nat.zero_le _, .refl⟩
  | @next q s t n W _ hrest ih =>
      obtain ⟨j, hj, hr⟩ := ih
      have hw' : SingleTape.width (m.step (some q, s)).2 ≤ W := hrest.init_width
      have h1 := SingleTape.simulate_step m q s
      refine ⟨6 + 3 * SingleTape.width (m.step (some q, s)).2 + j, ?_, h1.trans hr⟩
      have : 6 + 3 * SingleTape.width (m.step (some q, s)).2 ≤ 6 + 3 * W := by omega
      calc
        6 + 3 * SingleTape.width (m.step (some q, s)).2 + j
          ≤ (6 + 3 * W) + n * (6 + 3 * W) := Nat.add_le_add this hj
        _ = (n + 1) * (6 + 3 * W) := by ring

/-- Space-bounded simulation on standard input/output words. -/
theorem space_simulate_tight {m : Machine} {x y : Word} {n W : ℕ}
    (h : SpaceRuns m (io x []) (io y []) n W) :
    ∃ j, j ≤ n * (6 + 3 * W) ∧
      SingleTape.Steps m j (TM0.init (x.map embed)) ⟨.ready none, Tape.mk₁ (y.map embed)⟩ ∧
      TM0.step (SingleTape.machine m) ⟨.ready none, Tape.mk₁ (y.map embed)⟩ = none := by
  obtain ⟨j, hj, hr⟩ := space_simulate_executes h
  have hcol (w : Word) : columns (io w []) = w.map embed := by
    apply List.ext_getElem
    · simp [columns, width, io]
    · intro i _ h2
      have hi : i < w.length := by simpa using h2
      simp [columns, column_io, List.getElem?_eq_getElem hi]
  dsimp only at hr
  rw [hcol x, hcol y] at hr
  exact ⟨j, hj, hr, SingleTape.halt_step m _⟩

/-- Space-bounded compilation of ANY `BinaryPT.P X v` preserving arbitrary
caller suffixes `s` and auxiliary stack `a`. -/
theorem P_spaceMachineSuffix {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
    {v : ∀ i, A i} (h : P X v) (har : Arithmetic) :
    ∃ m : Machine, ∃ k : ℕ, ∀ i, ∀ s a : Word,
      SpaceRuns m (io ((X i).bits ++ s) a) (io ((encode (v i)).bits ++ s) a)
        (((X i).width + 2) ^ k)
        (max (2 * (X i).width + s.length) a.length + 2 * ((X i).width + 2) ^ k) := by
  obtain ⟨m, k, hm⟩ := h.stackMachineSuffix har
  refine ⟨m, k, fun i s a => ?_⟩
  have hrun := SpaceRuns.of_runs (hm i s a)
  refine hrun.mono le_rfl ?_
  have hw : SingleTape.width (io ((X i).bits ++ s) a) =
      max (2 * (X i).width + s.length) a.length := by
    simp [SingleTape.width, io, List.length_append, Tree.bits_length]
  omega

end Sqrt12.StackLoop

#print axioms Sqrt12.StackLoop.SpaceExecutes.of_executes
#print axioms Sqrt12.StackLoop.SpaceRuns.seq
#print axioms Sqrt12.StackLoop.SpaceRuns.loop_series
#print axioms Sqrt12.StackLoop.space_simulate_executes
#print axioms Sqrt12.StackLoop.space_simulate_tight
#print axioms Sqrt12.StackLoop.P_spaceMachineSuffix
