import BitDLPTape

/-!
# Recovering a TM0 computation from absolute tape coordinates

The two instruction translations are inverse. Equality of all tape cells
relative to the head determines both halves of a TM0 tape, including the
blank tails. This lets us read each transported step and run in reverse.
-/

namespace BitDLP

open Turing

variable {a s : ℕ}

/-- Convert a finite table back to a TM0 machine with the same symbols and labels. -/
def toTM0 (M : Table a s) : TM0.Machine (Fin (a+3)) (Fin (s+1)) :=
  fun q c => (M q c).map fun (r, op) => (r, match op with
    | .left => .move .left
    | .right => .move .right
    | .write b => .write b)

@[simp] theorem table_toTM0 (M : Table a s) : table (toTM0 M) = M := by
  funext q c
  unfold table toTM0
  rcases M q c with _ | ⟨r, op⟩
  · rfl
  · cases op <;> rfl

@[simp] theorem toTM0_table (M : TM0.Machine (Fin (a+3)) (Fin (s+1))) :
    toTM0 (table M) = M := by
  funext q c
  unfold toTM0 table
  rcases M q c with _ | ⟨r, (d | b)⟩
  · rfl
  · cases d <;> rfl
  · rfl

private theorem tape_eq {Γ : Type} [Inhabited Γ] {T U : Tape Γ}
    (h : ∀ k, T.nth k = U.nth k) : T = U := by
  obtain ⟨c, L, R⟩ := T
  obtain ⟨d, L', R'⟩ := U
  have hc : c = d := h 0
  have hl : L = L' := ListBlank.ext fun n => h (.negSucc n)
  have hr : R = R' := ListBlank.ext fun n => h (.ofNat (n+1))
  rw [hc, hl, hr]

/-- A realized state determines its absolute position and its complete
relative configuration. -/
theorem atHead_eq_iff {i j : ℤ} {c d : TM0.Cfg (Fin (a+3)) (Fin (s+1))} :
    atHead i c = atHead j d ↔ i = j ∧ c = d := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hij : i = j := congrArg (fun z => z.2.1) h
  subst j
  obtain ⟨p, T⟩ := c
  obtain ⟨q, U⟩ := d
  have hp : p = q := congrArg Prod.fst h
  have ht : T = U := by
    apply tape_eq
    intro k
    have hk : T.nth (k+i-i) = U.nth (k+i-i) := congrArg (fun z => z.2.2 (k+i)) h
    rwa [add_sub_cancel_right] at hk
  exact ⟨rfl, by rw [hp, ht]⟩

private theorem transported_some_iff {z : Option (State a s)}
    {c : Option (TM0.Cfg (Fin (a+3)) (Fin (s+1)))}
    (h : ∃ i, z = c.map (atHead i)) (d : TM0.Cfg (Fin (a+3)) (Fin (s+1))) :
    c = some d ↔ ∃ i, z = some (atHead i d) := by
  obtain ⟨i, rfl⟩ := h
  cases c <;> simp [atHead_eq_iff]

/-- Each successful absolute step and its relative counterpart determine
the same new configuration. -/
theorem step_iff (M : Table a s) (i : ℤ) (c d : TM0.Cfg (Fin (a+3)) (Fin (s+1))) :
    TM0.step (toTM0 M) c = some d ↔ ∃ j, step M (atHead i c) = some (atHead j d) := by
  have h := step_transport (toTM0 M) c i
  rw [table_toTM0] at h
  exact transported_some_iff h d

theorem halt_iff (M : Table a s) (i : ℤ) (c : TM0.Cfg (Fin (a+3)) (Fin (s+1))) :
    TM0.step (toTM0 M) c = none ↔ step M (atHead i c) = none := by
  obtain ⟨j, hj⟩ := step_transport (toTM0 M) c i
  rw [table_toTM0] at hj
  simp only [hj, Option.map_eq_none_iff]

/-- Correspondence at exactly the same step count, starting from a finite word. -/
theorem run_iff (M : Table a s) (w : Word) (n : ℕ)
    (c : TM0.Cfg (Fin (a+3)) (Fin (s+1))) :
    (fun z : Option (TM0.Cfg (Fin (a+3)) (Fin (s+1))) =>
      z.bind (TM0.step (toTM0 M)))^[n] (some ⟨0, BinaryDLP.tape w⟩) = some c ↔
      ∃ i, run M w n = some (atHead i c) := by
  have h := run_transport (toTM0 M) w n
  rw [table_toTM0] at h
  exact transported_some_iff h c

/-- The time exponent and the successful step count are unchanged. -/
theorem machine_reverse (pt : BitDLP.PolynomialTime)
    (correct : ∀ w out, BitDLP.Correct w out → BinaryDLP.Correct w out) :
    BinaryDLP.PolynomialTime := by
  obtain ⟨a, s, k, M, hM⟩ := pt
  refine ⟨a, s, k, toTM0 M, fun w => ?_⟩
  obtain ⟨j, hj, q, i, out, hr, hh, hc⟩ := hM w
  refine ⟨j, hj, q, out, (run_iff M w j _).mpr ⟨i, ?_⟩, (halt_iff M i _).mpr ?_,
    correct w out hc⟩
  · rwa [atHead_tape]
  · rwa [atHead_tape]

end BitDLP
