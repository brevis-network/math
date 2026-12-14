import BlackCalls
import BlackRows

/-!
# Building the two coefficient lists from field labels

Each update uses three products and three sums per input pair. Two
additional products advance the conjugates between successive passes.
The last pass needs no further squarings.
-/

namespace BlackDLP

variable {K : Type}

private def update (a b : K) (prev : K × K) : List (K × K) → Calls K (List (K × K))
  | [] => pure [prev]
  | (p, r) :: xs => do
    let pa ← Calls.mul p a
    let q ← Calls.add pa prev.1
    let ra ← Calls.mul r a
    let pb ← Calls.mul p b
    let s ← Calls.add ra pb
    let t ← Calls.add s prev.2
    let ys ← update a b (p, r) xs
    pure ((q, t) :: ys)

/-- Carry the two current conjugates with the coefficient list. -/
private def prepare (z o g c : K) : ℕ → Calls K (K × K × List (K × K))
  | 0 => pure (g, c, [(o, z)])
  | i+1 => do
    let s ← prepare z o g c i
    let ys ← update s.1 s.2.1 (z, z) s.2.2
    let a ← Calls.mul s.1 s.1
    let b ← Calls.mul s.2.1 s.2.1
    pure (a, b, ys)

/-- Compute all coefficient pairs. The four supplied labels stand for
zero, one and the two initial field elements. -/
def buildRows (z o g c : K) (d : ℕ) : Calls K (List (K × K)) :=
  match d with
  | 0 => pure [(o, z)]
  | i+1 => do
    let s ← prepare z o g c i
    update s.1 s.2.1 (z, z) s.2.2

variable [Field K] [DecidableEq K]

private theorem update_spec (a b : K) (v : K × K) (xs : List (K × K)) :
    (update a b v xs).value = rowStep a b v xs ∧
    (update a b v xs).cost = 6 * xs.length := by
  induction xs generalizing v with
  | nil => simp [update, rowStep]
  | cons x xs ih =>
    obtain ⟨p, r⟩ := x
    simp only [update, rowStep, Calls.value_bind, Calls.cost_bind, Calls.value_mul,
      Calls.cost_mul, Calls.value_add, Calls.cost_add, Calls.value_pure, Calls.cost_pure,
      (ih (p, r)).1, (ih (p, r)).2, List.length_cons, true_and]
    omega

omit [DecidableEq K] in
private theorem orb_sq (x : K) (i : ℕ) : orb x i * orb x i = orb x (i+1) := by
  rw [orb, orb, pow_succ (2 : ℕ), pow_mul, sq]

private theorem prepare_spec (g c : K) (i : ℕ) :
    (prepare 0 1 g c i).value = (orb g i, orb c i, rows g c i) ∧
    (prepare 0 1 g c i).cost = 3*i*i + 5*i := by
  induction i with
  | zero => simp [prepare, rows_zero, orb]
  | succ i ih =>
    have hu := update_spec (orb g i) (orb c i) (0, 0) (rows g c i)
    simp only [prepare, Calls.value_bind, Calls.cost_bind, ih.1, ih.2, hu.1, hu.2,
      Calls.value_mul, Calls.cost_mul, Calls.value_pure, Calls.cost_pure, orb_sq, rows_succ,
      rows_length, true_and]
    simp only [Nat.mul_succ, Nat.succ_mul]
    omega

private theorem buildRows_spec (g c : K) (d : ℕ) :
    (buildRows 0 1 g c d).value = rows g c d ∧
    (buildRows 0 1 g c d).cost = 3*d*d + 5*d - 2 := by
  cases d with
  | zero => simp [buildRows, rows_zero]
  | succ i =>
    have hs := prepare_spec g c i
    have hu := update_spec (orb g i) (orb c i) (0, 0) (rows g c i)
    simp only [buildRows, Calls.value_bind, Calls.cost_bind, hs.1, hs.2,
      hu.1, hu.2, rows_succ, rows_length, true_and]
    simp only [Nat.mul_succ, Nat.succ_mul]
    omega

/-- At degree zero natural subtraction gives zero. At every positive
degree the last two squarings are omitted. -/
theorem buildRows_cost (g c : K) (d : ℕ) :
    (buildRows 0 1 g c d).cost = 3*d*d + 5*d - 2 :=
  (buildRows_spec g c d).2

theorem buildRows_tight (g c : K) (d : ℕ) :
    (buildRows 0 1 g c d).Runs (rows g c d) (3*d*d + 5*d) :=
  ⟨(buildRows_spec g c d).1, (buildRows_cost g c d).le.trans (Nat.sub_le _ _)⟩

theorem buildRows_runs (g c : K) (d : ℕ) :
    (buildRows 0 1 g c d).Runs (rows g c d) (4*d*d + 4*d) := by
  apply (buildRows_tight g c d).mono
  rw [Nat.mul_assoc, Nat.mul_assoc 4]
  have := Nat.le_mul_self d
  omega

end BlackDLP
