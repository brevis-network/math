import DLog.RationalProducts

/-!
# Streaming the sparse Gaussian products

The outer traversal chooses one ladder position at a time. A branch whose
next cost exceeds the remaining budget is skipped before descent. Once a
precision vector has been completed, its one-dimensional sets of centers
are computed once and traversed in the same depth-first order. Neither
Cartesian product occurs in an executable definition.
-/

namespace DLog.ProductStream

open Finset

variable {α β : Type} {D : ℕ} [AddCommMonoid β]

/-- Fold over the current choices directly, without first collecting a list
of recursive results. -/
def accumulate (s : Finset α) (f : α → β) : β :=
  letI : RightCommutative (fun z : β => fun a => z + f a) :=
    ⟨fun z a b => add_right_comm z (f a) (f b)⟩
  s.val.foldl (fun z a => z + f a) 0

theorem accumulate_eq (s : Finset α) (f : α → β) :
    accumulate s f = ∑ a ∈ s, f a := by
  let hcomm : RightCommutative (fun z : β => fun a => z + f a) :=
    ⟨fun z a b => add_right_comm z (f a) (f b)⟩
  have h (m : Multiset α) (z : β) :
      m.foldl (fun t a => t + f a) z = z + (m.map f).sum := by
    induction m using Multiset.induction_on generalizing z with
    | empty => simp
    | cons a m ih =>
      rw [Multiset.foldl_cons, ih, Multiset.map_cons, Multiset.sum_cons, add_assoc]
  exact (h s.val 0).trans (zero_add _)

/-- The evaluator can follow exactly one branch of this index test. -/
def prepend (a : α) (v : Fin D → α) (i : Fin (D + 1)) : α :=
  if h : i.val = 0 then a else v ⟨i.val - 1, by omega⟩

theorem prepend_eq_cons (a : α) (v : Fin D → α) : prepend a v = Fin.cons a v := by
  funext i
  cases i using Fin.cases with
  | zero => simp [prepend]
  | succ i => simp [prepend]

/-- Depth-first traversal of choices subject to a total cost budget. -/
def visit (cost : α → ℕ) :
    (D : ℕ) → (Fin D → Finset α) → ℕ → ((Fin D → α) → β) → β
  | 0, _, _, f => f Fin.elim0
  | D + 1, s, budget, f =>
    accumulate (s 0) fun a => if cost a ≤ budget then
      visit cost D (fun i => s i.succ) (budget - cost a) (fun v => f (prepend a v))
    else 0

/-- Splitting a Cartesian sum into its first coordinate and the tail. -/
theorem sum_cons (s : Fin (D + 1) → Finset α) (f : (Fin (D + 1) → α) → β) :
    (∑ v ∈ Fintype.piFinset s, f v) =
      ∑ a ∈ s 0, ∑ v ∈ Fintype.piFinset (fun i : Fin D => s i.succ), f (Fin.cons a v) := by
  symm
  rw [← sum_product']
  refine sum_equiv (Fin.consEquiv (fun _ : Fin (D + 1) => α)) ?_ (by intros; rfl)
  intro p
  rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
  simp only [Fin.consEquiv_apply]
  constructor
  · rintro ⟨h₀, ht⟩ i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using h₀
    | succ i => simpa only [Fin.cons_succ] using ht i
  · intro h
    exact ⟨by simpa only [Fin.cons_zero] using h 0, fun i => by
      simpa only [Fin.cons_succ] using h i.succ⟩

/-- The precise budget test in the specification is equivalent to pruning
the recursion at the first coordinate that would exceed the budget. -/
theorem visit_eq (cost : α → ℕ) (D : ℕ) (s : Fin D → Finset α) (budget : ℕ)
    (f : (Fin D → α) → β) :
    visit cost D s budget f =
      ∑ v ∈ Fintype.piFinset s, if ∑ i, cost (v i) ≤ budget then f v else 0 := by
  induction D generalizing budget with
  | zero =>
    rw [visit]
    have he : Fintype.piFinset s = {Fin.elim0} := by
      ext v
      rw [Fintype.mem_piFinset, mem_singleton]
      exact iff_of_true (fun i => Fin.elim0 i) (Subsingleton.elim _ _)
    rw [he, sum_singleton]
    simp
  | succ D ih =>
    rw [visit, accumulate_eq, sum_cons]
    simp only [prepend_eq_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    apply sum_congr rfl
    intro a _
    by_cases ha : cost a ≤ budget
    · rw [if_pos ha, ih]
      simp only [Nat.le_sub_iff_add_le' ha]
    · rw [if_neg ha]
      symm
      apply sum_eq_zero
      intro v _
      exact if_neg (by omega)

/-- Enumerate just the affordable precision vectors. -/
def precisions (b J D : ℕ) (f : Sparse.Index D J → β) : β :=
  visit (fun j : Fin (J + 1) => Sparse.cost (Box.basePrecision b) j)
    D (fun _ => univ) (64 * b) f

theorem precisions_eq (b J D : ℕ) (f : Sparse.Index D J → β) :
    precisions b J D f = ∑ k ∈ Box.retained D b J, f k := by
  rw [precisions, visit_eq, Fintype.piFinset_univ, Box.retained, sum_filter]
  rfl

/-- A vector of the individual axis sets, independent of the partial choices
already made inside this precision vector. -/
def axes {J : ℕ} (b : ℕ) (L : Fin D → ℕ) (k : Sparse.Index D J) :
    Vector (Finset Box.Axis) D :=
  Vector.ofFn fun i => RationalProducts.axis b (L i) (k i)

/-- Accumulate the two components without constructing either the
set of retained precision vectors or the full set of Gaussian products. -/
def sum (b J : ℕ) (L : Fin D → ℕ) (f : Box.ProductIndex D J → β) : β :=
  precisions b J D fun k =>
    let t := axes b L k
    visit (fun _ : Box.Axis => 0) D t.get 0 (fun v => f ⟨k, v⟩)

/-- Exact agreement with the original finite product sum. -/
theorem sum_eq (b J : ℕ) (L : Fin D → ℕ) (f : Box.ProductIndex D J → β) :
    sum b J L f = ∑ p ∈ RationalProducts.products b J L, f p := by
  rw [sum, precisions_eq, RationalProducts.products, sum_sigma]
  apply sum_congr rfl
  intro k _
  have ht : (axes b L k).get = fun i => RationalProducts.axis b (L i) (k i) := by
    funext i
    exact Vector.get_ofFn _ _
  simp only [visit_eq, ht, sum_const_zero, le_refl, if_true]

end DLog.ProductStream
