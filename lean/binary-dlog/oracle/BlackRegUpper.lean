import BlackRegisters
import BlackTrace

/-!
# Register trees attaining the linear query bound

With `d-1` successive squarings the registers and the input together
hold all `d` Frobenius conjugates. Each probe of the separating family
is a free linear combination of these values. A complete binary tree
tests the probes against zero and has a fixed natural number at each
leaf. The bound concerns path cost, with no restriction on tree size
or the amount of preparation of constants and leaf labels.
-/

namespace BlackDLP.RegisterTree

variable {K : Type} {m n d : ℕ}

section Powers

variable [Field K]

/-- Register zero holds the last square. The original target remains
available even when there are no product registers. -/
private def squares (m : ℕ) (x : K) (i : Fin m) : K := x ^ (2^(m - i.val) : ℕ)

private def conjugate (j : Fin (m+1)) : RegForm K m :=
  if h : j.val = 0 then .target else .reg ⟨m - j.val, by omega⟩

private theorem conjugate_value (x : K) (j : Fin (m+1)) :
    (conjugate j).value x (squares m x) = x ^ (2^j.val : ℕ) := by
  unfold conjugate
  split
  next h => simp [RegForm.value, h]
  next =>
    change x ^ (2^(m - (m - j.val)) : ℕ) = _
    rw [Nat.sub_sub_self (by omega : j.val ≤ m)]

private theorem square_next (m : ℕ) (x : K) :
    let p := (conjugate (Fin.last m)).value x (squares m x)
    Fin.cons (p * p) (squares m x) = squares (m+1) x := by
  dsimp only
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero, conjugate_value]
    simp only [Fin.val_last, squares, Fin.val_zero, Nat.sub_zero,
      pow_succ (2 : ℕ) m, pow_mul, sq]
  · simp only [Fin.cons_succ, squares, Fin.val_succ, Nat.succ_sub_succ_eq_sub]

/-- Prepend the squarings, working back from the continuation that
expects `m` product registers. -/
private def prepare : (m : ℕ) → RegisterTree K m → RegisterTree K 0
  | 0, q => q
  | m+1, q =>
    let p := conjugate (K := K) (Fin.last m)
    prepare m (.mul p p q)

omit [Field K] in
private theorem prepare_depth (q : RegisterTree K m) :
    (prepare m q).depth = q.depth + m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [prepare, ih, depth]; omega

private theorem prepare_execute [DecidableEq K] (q : RegisterTree K m) (x : K) :
    (prepare m q).execute x Fin.elim0 =
      ((q.execute x (squares m x)).1, (q.execute x (squares m x)).2 + m) := by
  induction m with
  | zero =>
    rw [show squares 0 x = Fin.elim0 from funext fun i => i.elim0]
    rfl
  | succ m ih =>
    rw [prepare, ih, execute]
    dsimp only
    rw [square_next]
    congr 1
    omega

private def sumForms : {n : ℕ} → (Fin n → RegForm K m) → RegForm K m
  | 0, _ => .const 0
  | n+1, p => .add (p 0) (sumForms (fun i : Fin n => p i.succ))

private theorem sumForms_value (p : Fin n → RegForm K m) (x : K) (r : Fin m → K) :
    (sumForms p).value x r = ∑ i, (p i).value x r := by
  induction n with
  | zero => simp [sumForms, RegForm.value]
  | succ n ih => rw [sumForms, RegForm.value, Fin.sum_univ_succ, ih]

private def probe (a : Fin (m+1) → K) : RegForm K m :=
  sumForms (fun j => .scale (a j) (conjugate j))

private theorem probe_value (a : Fin (m+1) → K) (x : K) :
    (probe a).value x (squares m x) = ∑ j, a j * x ^ (2^j.val : ℕ) := by
  simp only [probe, sumForms_value, RegForm.value, conjugate_value]

end Powers

section Tests

variable [Field K]

/-- Every bit vector has a leaf. Its label is determined at construction
time and the only data-dependent operation at a node is a zero test. -/
private def readBits : {n : ℕ} → (Fin n → RegForm K m) → ((Fin n → Bool) → ℕ) →
    RegisterTree K m
  | 0, _, label => .leaf (label Fin.elim0)
  | n+1, p, label =>
    let tail := fun i : Fin n => p i.succ
    .test (p 0) (.const 0)
      (readBits tail (fun b => label (Fin.cons true b)))
      (readBits tail (fun b => label (Fin.cons false b)))

private theorem readBits_depth (p : Fin n → RegForm K m) (label : (Fin n → Bool) → ℕ) :
    (readBits p label).depth = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [readBits, depth, ih, max_self]

variable [DecidableEq K]

private theorem readBits_execute (p : Fin n → RegForm K m) (label : (Fin n → Bool) → ℕ)
    (x : K) (r : Fin m → K) :
    (readBits p label).execute x r = (label (fun i => decide ((p i).value x r = 0)), n) := by
  induction n with
  | zero =>
    rw [show (fun i => decide ((p i).value x r = 0)) = Fin.elim0 from funext fun i => i.elim0]
    rfl
  | succ n ih =>
    simp only [readBits, execute, RegForm.value, ih]
    rw [← Fin.cons_self_tail (fun i => decide ((p i).value x r = 0))]
    split <;> rename_i h <;> simp only [h, decide_true, decide_false] <;> rfl

/-- Any separating list of linear probes on the conjugates suffices.
The path cost is the same for every target. -/
theorem of_probes (a : Fin (m+1) → Fin (m+1) → K)
    (ha : Function.Injective (fun x : K => fun i =>
      (∑ j, a i j * x ^ (2^j.val : ℕ)) = 0)) (f : K → ℕ) :
    ∃ q : RegisterTree K 0, q.depth = 2*(m+1)-1 ∧
      ∀ x, q.run x = f x ∧ q.cost x = 2*(m+1)-1 := by
  let bits := fun x : K => fun i => decide ((∑ j, a i j * x ^ (2^j.val : ℕ)) = 0)
  have inj : Function.Injective bits := by
    intro x y h
    apply ha
    funext i
    exact propext (decide_eq_decide.mp (congrFun h i))
  let label := fun b => f (Function.invFun bits b)
  let tests := readBits (fun i => probe (a i)) label
  refine ⟨prepare m tests, ?_, ?_⟩
  · rw [prepare_depth, show tests.depth = m+1 from readBits_depth _ _]
    omega
  · intro x
    have ht : tests.execute x (squares m x) = (f x, m+1) := by
      unfold tests
      rw [readBits_execute]
      simp only [probe_value]
      change (f (Function.invFun bits (bits x)), m+1) = _
      rw [Function.leftInverse_invFun inj x]
    simp only [run, cost, prepare_execute, ht, true_and]
    omega

variable [Fintype K] [CharP K 2]

/-- The constructed tree uses exactly `d-1` products followed by `d`
tests, on every path including the one taken by zero. -/
theorem upper_cost (hcard : Fintype.card K = 2^d) (hd : 0 < d) (f : K → ℕ) :
    ∃ q : RegisterTree K 0, q.depth = 2*d-1 ∧
      ∀ x, q.run x = f x ∧ q.cost x = 2*d-1 := by
  cases d with
  | zero => omega
  | succ m =>
    obtain ⟨a, ha⟩ := exists_probes hcard
    exact of_probes a ha f

/-- Exact depth for arbitrary outputs in the original register model. -/
theorem upper (hcard : Fintype.card K = 2^d) (hd : 0 < d) (f : K → ℕ) :
    ∃ q : RegisterTree K 0, q.depth = 2*d-1 ∧ ∀ x, q.run x = f x := by
  obtain ⟨q, hq, hr⟩ := upper_cost hcard hd f
  exact ⟨q, hq, fun x => (hr x).1⟩

end Tests
end BlackDLP.RegisterTree
