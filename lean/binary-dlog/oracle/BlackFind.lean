import BlackCalls

/-!
# Finding the first return under repeated squaring

Each round squares both labels and tests the first one. The second
equality test is made only when the first label returns to its start.
The search itself requires no operations on the label type.
-/

namespace BlackDLP

private def scanOrbit {K : Type} (g h x y : K) (i : ℕ) : ℕ → Calls K (ℕ × Bool)
  | 0 => pure (0, false)
  | n + 1 => do
      let u ← Calls.mul x x
      let v ← Calls.mul y y
      if ← Calls.test u g then
        return (i + 1, ← Calls.test v h)
      else
        scanOrbit g h u v (i + 1) n

/-- Look for the first positive return of `g` within `n` rounds. The
boolean tests whether the same number of squarings fixes `h`. -/
def findOrbit {K : Type} (g h : K) (n : ℕ) : Calls K (ℕ × Bool) :=
  scanOrbit g h g h 0 n

section Search

variable {K : Type} [Field K] {g : K} {d : ℕ}

private theorem orb_square (x : K) (i : ℕ) : orb x i * orb x i = orb x (i + 1) := by
  rw [orb, orb, pow_succ (2 : ℕ), pow_mul, sq]

variable [DecidableEq K]

/-- After `i` unsuccessful rounds, either the remaining fuel reaches
the first return or all remaining rounds run without a match. -/
private theorem scan_spec (h : K) (o : Orbit g d) (n i : ℕ) (hi : i < d) :
    let p := scanOrbit g h (orb g i) (orb h i) i n
    if d ≤ i + n then
      p.value = (d, decide (orb h d = h)) ∧ p.cost = 3 * (d - i) + 1
    else
      p.value = (0, false) ∧ p.cost = 3 * n := by
  induction n generalizing i with
  | zero =>
    simp [scanOrbit, Nat.not_le.mpr hi]
  | succ n ih =>
    simp only [scanOrbit, Calls.value_bind, Calls.cost_bind, Calls.value_mul, Calls.cost_mul,
      Calls.value_test, Calls.cost_test, orb_square, decide_eq_true_eq]
    by_cases he : i + 1 = d
    · subst d
      simp [o.back, show i + 1 ≤ i + (n + 1) by omega, show i + 1 - i = 1 by omega]
    · have hlt : i + 1 < d := by omega
      have hne := o.first (i + 1) (Nat.succ_pos _) hlt
      have ht := ih (i + 1) hlt
      simp only [show i + 1 + n = i + (n + 1) by omega] at ht
      simp only [if_neg hne]
      split <;> rename_i hb
      · rw [if_pos hb] at ht
        exact ⟨ht.1, by rw [ht.2]; omega⟩
      · rw [if_neg hb] at ht
        exact ⟨ht.1, by rw [ht.2]; omega⟩

/-- A known orbit bound suffices independently of the cardinality of the field. -/
theorem findOrbit_runs_of_orbit (h : K) (o : Orbit g d) {n : ℕ} (hd : d ≤ n) :
    (findOrbit g h n).Runs (d, decide (orb h d = h)) (3 * d + 1) := by
  have hs := scan_spec h o n 0 o.pos
  simp only [zero_add, hd, if_true, Nat.sub_zero, show orb g 0 = g by simp [orb],
    show orb h 0 = h by simp [orb]] at hs
  exact ⟨hs.1, hs.2.le⟩

end Search

theorem findOrbit_runs {K : Type} [Field K] [Fintype K] [CharP K 2] [DecidableEq K]
    (g h : K) (n : ℕ) (hn : Fintype.card K = 2 ^ n) :
    ∃ d ≤ n, Orbit g d ∧ (findOrbit g h n).Runs (d, decide (orb h d = h)) (3 * d + 1) := by
  have hp : 0 < n := by
    have ht : 1 < Fintype.card K := Fintype.one_lt_card
    cases n with
    | zero => rw [hn, pow_zero] at ht; exact (lt_irrefl _ ht).elim
    | succ i => exact Nat.succ_pos i
  have hr : orb g n = g := by rw [orb, ← hn, FiniteField.pow_card]
  have hex : ∃ i : ℕ, 0 < i ∧ orb g i = g := ⟨n, hp, hr⟩
  have hd := Nat.find_min' hex ⟨hp, hr⟩
  obtain ⟨hpos, hback⟩ := Nat.find_spec hex
  have o : Orbit g (Nat.find hex) :=
    ⟨hpos, hback, fun _ hi hlt he => Nat.find_min hex hlt ⟨hi, he⟩⟩
  exact ⟨_, hd, o, findOrbit_runs_of_orbit h o hd⟩

end BlackDLP
