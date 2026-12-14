import BlackDecision

/-!
# Decision trees with field registers

The only input varying within one tree is a target field element.
Constants can include the fixed base and any field elements prepared
in advance. Reads, additions, and multiplication by a fixed scalar are
free. A product of two expressions writes a fresh register. Each such
product and each binary equality test costs one query.

A polynomial store is used only in the translation. The source tree
can inspect the target and its registers only through equality tests.
-/

namespace BlackDLP

open Polynomial

/-- Finite affine expressions in the input and the previous `m` products.
Register zero, when present, holds the newest product. -/
inductive RegForm (K : Type) (m : ℕ) where
  | const (a : K)
  | target
  | reg (i : Fin m)
  | add (p q : RegForm K m)
  | scale (a : K) (p : RegForm K m)

/-- At an equality node the two continuations may be arbitrary distinct
trees. A leaf returns a fixed natural number. -/
inductive RegisterTree (K : Type) : ℕ → Type
  | leaf {m} (j : ℕ) : RegisterTree K m
  | mul {m} (p q : RegForm K m) (next : RegisterTree K (m+1)) : RegisterTree K m
  | test {m} (p q : RegForm K m) (yes no : RegisterTree K m) : RegisterTree K m

variable {K : Type} {m t : ℕ}

/-- The longest path counts products and equality tests together. -/
def RegisterTree.depth : {m : ℕ} → RegisterTree K m → ℕ
  | _, .leaf _ => 0
  | _, .mul _ _ next => next.depth + 1
  | _, .test _ _ yes no => max yes.depth no.depth + 1

variable [Field K]

def RegForm.value (x : K) (r : Fin m → K) : RegForm K m → K
  | .const a => a
  | .target => x
  | .reg i => r i
  | .add p q => p.value x r + q.value x r
  | .scale a p => a * p.value x r

section Execution

variable [DecidableEq K]

/-- Return the answer and the number of operations on the realized path. -/
def RegisterTree.execute : {m : ℕ} → RegisterTree K m → K → (Fin m → K) → ℕ × ℕ
  | _, .leaf j, _, _ => (j, 0)
  | _, .mul p q next, x, r =>
    let s := next.execute x (Fin.cons (p.value x r * q.value x r) r)
    (s.1, s.2 + 1)
  | _, .test p q yes no, x, r =>
    let s := if p.value x r = q.value x r then yes.execute x r else no.execute x r
    (s.1, s.2 + 1)

theorem RegisterTree.execute_le (q : RegisterTree K m) (x : K) (r : Fin m → K) :
    (q.execute x r).2 ≤ q.depth := by
  induction q with
  | leaf => exact le_rfl
  | mul _ _ _ ih => exact Nat.succ_le_succ (ih _)
  | test _ _ _ _ ihy ihn =>
    simp only [execute, depth]
    split
    · exact Nat.succ_le_succ ((ihy r).trans (le_max_left _ _))
    · exact Nat.succ_le_succ ((ihn r).trans (le_max_right _ _))

def RegisterTree.run (q : RegisterTree K 0) (x : K) : ℕ :=
  (q.execute x Fin.elim0).1

def RegisterTree.cost (q : RegisterTree K 0) (x : K) : ℕ :=
  (q.execute x Fin.elim0).2

theorem RegisterTree.cost_le (q : RegisterTree K 0) (x : K) : q.cost x ≤ q.depth :=
  q.execute_le x Fin.elim0

end Execution

/-- Each register has a polynomial of degree at most `2^m` in the target. -/
structure PolyStore (K : Type) [Field K] (m : ℕ) where
  poly : Fin m → K[X]
  degree : ∀ i, (poly i).natDegree ≤ 2^m

def PolyStore.empty : PolyStore K 0 := ⟨Fin.elim0, fun i => i.elim0⟩

noncomputable def PolyStore.values (s : PolyStore K m) (x : K) (i : Fin m) : K :=
  (s.poly i).eval x

noncomputable def RegForm.poly (s : PolyStore K m) : RegForm K m → K[X]
  | .const a => C a
  | .target => X
  | .reg i => s.poly i
  | .add p q => p.poly s + q.poly s
  | .scale a p => C a * p.poly s

theorem RegForm.degree (p : RegForm K m) (s : PolyStore K m) :
    (p.poly s).natDegree ≤ 2^m := by
  induction p with
  | const => simp [poly]
  | target =>
    rw [poly, natDegree_X]
    exact Nat.one_le_pow _ _ (by decide)
  | reg i => exact s.degree i
  | add _ _ hp hq => exact (natDegree_add_le _ _).trans (max_le hp hq)
  | scale _ _ hp => exact (natDegree_C_mul_le _ _).trans hp

theorem RegForm.eval_poly (p : RegForm K m) (s : PolyStore K m) (x : K) :
    (p.poly s).eval x = p.value x (s.values x) := by
  induction p <;> simp_all only [poly, value, eval_C, eval_X, eval_add, eval_mul, PolyStore.values]

/-- A fresh product doubles the degree bound, while old polynomials
keep their values at successor indices. -/
noncomputable def PolyStore.push (s : PolyStore K m) (p q : RegForm K m) :
    PolyStore K (m+1) where
  poly := Fin.cons (p.poly s * q.poly s) s.poly
  degree := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, pow_succ, mul_two]
      exact natDegree_mul_le.trans (Nat.add_le_add (p.degree s) (q.degree s))
    · rw [Fin.cons_succ]
      exact (s.degree j).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem PolyStore.values_push (s : PolyStore K m) (p q : RegForm K m) (x : K) :
    (s.push p q).values x =
      Fin.cons (p.value x (s.values x) * q.value x (s.values x)) (s.values x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [values, push, Fin.cons_zero, eval_mul, p.eval_poly, q.eval_poly]
  · simp only [values, push, Fin.cons_succ]

namespace RegisterTree

/-- Translate a tree up to the specified query budget. The default leaf
at a truncated internal node is unreachable on every input for which
the actual cost is within budget. -/
noncomputable def compile : (t : ℕ) → {m : ℕ} → RegisterTree K m → PolyStore K m →
    Strategy K m t
  | _, _, .leaf j, _ => .leaf j
  | 0, _, .mul .., _ => .leaf 0
  | 0, _, .test .., _ => .leaf 0
  | t+1, _, .mul p q next, s => .grow (compile t next (s.push p q))
  | t+1, _, .test p q yes no, s =>
    .ask (p.poly s - q.poly s)
      ((natDegree_sub_le _ _).trans (max_le (p.degree s) (q.degree s)))
      (compile t yes s) (compile t no s)

variable [DecidableEq K]

theorem compile_run (q : RegisterTree K m) (s : PolyStore K m) (x : K)
    (ht : (q.execute x (s.values x)).2 ≤ t) :
    (compile t q s).run x = (q.execute x (s.values x)).1 := by
  induction q generalizing t with
  | leaf => cases t <;> rfl
  | mul p q next ih =>
    cases t with
    | zero => simp [execute] at ht
    | succ t =>
      rw [compile, Strategy.run]
      have h := ih (t := t) (s.push p q)
      rw [s.values_push] at h
      exact h (Nat.le_of_succ_le_succ ht)
  | test p q yes no ihy ihn =>
    cases t with
    | zero => simp [execute] at ht
    | succ t =>
      simp only [execute] at ht
      simp only [compile, Strategy.run, eval_sub, p.eval_poly, q.eval_poly,
        sub_eq_zero, execute]
      split <;> rename_i he
      · rw [if_pos he] at ht
        exact ihy s (Nat.le_of_succ_le_succ ht)
      · rw [if_neg he] at ht
        exact ihn s (Nat.le_of_succ_le_succ ht)

/-- Start with the target and constants only. -/
noncomputable def translate (q : RegisterTree K 0) (t : ℕ) : Strategy K 0 t :=
  compile t q PolyStore.empty

theorem translate_run_of_cost (q : RegisterTree K 0) (x : K) (ht : q.cost x ≤ t) :
    (q.translate t).run x = q.run x := by
  have he : (PolyStore.empty : PolyStore K 0).values x = Fin.elim0 :=
    funext fun i => i.elim0
  have h := q.compile_run (t := t) PolyStore.empty x
  rw [he] at h
  exact h ht

theorem translate_run (q : RegisterTree K 0) (ht : q.depth ≤ t) (x : K) :
    (q.translate t).run x = q.run x :=
  q.translate_run_of_cost x ((q.cost_le x).trans ht)

/-- A bound on realized paths for the nonzero targets alone suffices. -/
theorem lower_of_cost [Fintype K] {d : ℕ} (hcard : Fintype.card K = 2^d)
    (hd : 3 ≤ d) (g : K) (q : RegisterTree K 0)
    (h : ∀ x : K, x ≠ 0 → g^(q.run x) = x)
    (ht : ∀ x : K, x ≠ 0 → q.cost x ≤ t) : 2*d-1 ≤ t := by
  apply Strategy.lower hcard hd g (q.translate t)
  intro x hx
  rw [q.translate_run_of_cost x (ht x hx), h x hx]

/-- Worst-case product-plus-equality depth of the source tree. -/
theorem lower [Fintype K] {d : ℕ} (hcard : Fintype.card K = 2^d)
    (hd : 3 ≤ d) (g : K) (q : RegisterTree K 0)
    (h : ∀ x : K, x ≠ 0 → g^(q.run x) = x) : 2*d-1 ≤ q.depth :=
  lower_of_cost hcard hd g q h (fun x _ => q.cost_le x)

/-- The lower bound is attained or exceeded on a genuine nonzero input,
even if some long syntactic paths are never taken. -/
theorem hard_target [Fintype K] {d : ℕ} (hcard : Fintype.card K = 2^d)
    (hd : 3 ≤ d) (g : K) (q : RegisterTree K 0)
    (h : ∀ x : K, x ≠ 0 → g^(q.run x) = x) :
    ∃ x : K, x ≠ 0 ∧ 2*d-1 ≤ q.cost x := by
  by_contra! hs
  have hbudget (x : K) (hx : x ≠ 0) : q.cost x ≤ 2*d-2 := by
    have := hs x hx
    omega
  have := lower_of_cost hcard hd g q h hbudget
  omega

end RegisterTree
end BlackDLP
