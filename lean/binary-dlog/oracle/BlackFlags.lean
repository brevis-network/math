import BlackRegisters

/-!
# Register trees using one addition per product

In characteristic two, the additive map `x ↦ x * (x + c)` identifies
exactly the pairs `{x, x + c}` when `c ≠ 0`. Choosing `c` in the current
image halves its size. The tree stores the successive images, tests the
final pair, and works backwards testing one representative of each pair.

The bound concerns paths. The constants and the leaf labels can depend
on the function, and the tree can have exponentially many leaves.
-/

namespace BlackDLP

variable {K : Type} {m n u v : ℕ}

/-- Count additions in a form, rejecting any scalar multiplication. -/
def RegForm.additions? : RegForm K m → Option ℕ
  | .const _ | .target | .reg _ => some 0
  | .scale .. => none
  | .add p q => do return (← p.additions?) + (← q.additions?) + 1

namespace RegisterTree

/-- A count is returned only if no scaling occurs and every syntactic
path uses exactly the same number of additions. -/
def additions? : {m : ℕ} → RegisterTree K m → Option ℕ
  | _, .leaf _ => some 0
  | _, .mul p q t => do return (← p.additions?) + (← q.additions?) + (← t.additions?)
  | _, .test p q yes no => do
    let a ← p.additions?
    let b ← q.additions?
    let i ← yes.additions?
    let j ← no.additions?
    if i = j then some (a + b + i) else none

/-- A direct read of either the target or a single register. -/
def flagRead : Option (Fin m) → RegForm K m
  | none => .target
  | some i => .reg i

/-- `Flags q u v` certifies `u` products of the form `z * (z + c)`
followed by exactly `v` comparisons of a direct read with a constant.
Both branches of each comparison carry the same certificate. -/
inductive Flags : {m : ℕ} → RegisterTree K m → ℕ → ℕ → Prop where
  | leaf {m j : ℕ} : Flags (.leaf (m := m) j) 0 0
  | mul {m u v : ℕ} (i : Option (Fin m)) (c : K) {t : RegisterTree K (m+1)}
      (ht : Flags t u v) :
      Flags (.mul (flagRead i) (.add (flagRead i) (.const c)) t) (u+1) v
  | test {m v : ℕ} (i : Option (Fin m)) (c : K) {yes no : RegisterTree K m}
      (hy : Flags yes 0 v) (hn : Flags no 0 v) :
      Flags (.test (flagRead i) (.const c) yes no) 0 (v+1)

theorem Flags.depth {q : RegisterTree K m} (h : Flags q u v) : q.depth = u + v := by
  induction h with
  | leaf => rfl
  | mul _ _ _ ih => rw [RegisterTree.depth, ih]; omega
  | test _ _ _ _ ihy ihn => rw [RegisterTree.depth, ihy, ihn, max_self, Nat.add_assoc]

theorem Flags.additions {q : RegisterTree K m} (h : Flags q u v) :
    q.additions? = some u := by
  induction h with
  | leaf => rfl
  | mul i _ _ ih =>
    cases i <;> simp [additions?, flagRead, RegForm.additions?, ih, Nat.one_add]
  | test i _ _ _ ihy ihn =>
    cases i <;> simp [additions?, flagRead, RegForm.additions?, ihy, ihn]

variable [Field K]

theorem Flags.execute_cost [DecidableEq K] {q : RegisterTree K m}
    (h : Flags q u v) (x : K) (r : Fin m → K) :
    (q.execute x r).2 = u + v := by
  induction h with
  | leaf => rfl
  | mul _ _ _ ih =>
    simp only [execute, ih]
    omega
  | test _ _ _ _ ihy ihn =>
    simp only [execute]
    split <;> simp only [ihy, ihn, zero_add]

private def shrink (c z : K) := z * (z + c)

private theorem nonzero_candidate {S : Finset K} (h : 1 < S.card) :
    ∃ c ∈ S, c ≠ 0 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
  by_cases ex : x = 0
  · exact ⟨y, hy, fun ey => hxy (ex.trans ey.symm)⟩
  · exact ⟨x, hx, ex⟩

section Halving

variable [CharP K 2]

private theorem shrink_add (c x y : K) :
    shrink c (x+y) = shrink c x + shrink c y := by
  unfold shrink
  rw [show (x+y)*(x+y+c) = x*(x+c) + y*(y+c) + (x*y+x*y) by ring,
    CharTwo.add_self_eq_zero, add_zero]

private theorem shrink_eq (c x y : K) :
    shrink c x = shrink c y ↔ x = y ∨ x = y+c := by
  rw [← CharTwo.add_eq_zero, ← shrink_add, shrink, mul_eq_zero, CharTwo.add_eq_zero,
    add_assoc, CharTwo.add_eq_zero]

private def Closed (S : Finset K) : Prop := ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S

private theorem closed_image [DecidableEq K] {S : Finset K} (hs : Closed S) (c : K) :
    Closed (S.image (shrink c)) := by
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨a+b, hs a ha b hb, shrink_add c a b⟩

private theorem image_card [DecidableEq K] {S : Finset K} (hs : Closed S) {c : K}
    (hc : c ∈ S) (hc' : c ≠ 0) : S.card = (S.image (shrink c)).card * 2 := by
  calc
    _ = ∑ y ∈ S.image (shrink c), (S.filter fun x => shrink c x = y).card :=
      Finset.card_eq_sum_card_image _ _
    _ = ∑ _y ∈ S.image (shrink c), 2 := by
      refine Finset.sum_congr rfl ?_
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have hf : (S.filter fun x => shrink c x = shrink c z) = {z, z+c} := by
        ext x
        rw [Finset.mem_filter, shrink_eq, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨And.right, fun h => ⟨?_, h⟩⟩
        rcases h with rfl | rfl
        · exact hz
        · exact hs z hz c hc
      rw [hf]
      exact Finset.card_pair fun h => hc' (add_eq_left.mp h.symm)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

private theorem representative (c y : K) :
    ∃ z : K, ∀ x, shrink c x = y → x = z ∨ x = z+c := by
  by_cases h : ∃ z, shrink c z = y
  · obtain ⟨z, rfl⟩ := h
    exact ⟨z, fun x => (shrink_eq c x z).mp⟩
  · exact ⟨0, fun x hx => (h ⟨x, hx⟩).elim⟩

end Halving

private def pushed (i : Option (Fin m)) (r : K → Fin m → K) (c x : K) : Fin (m+1) → K :=
  Fin.cons (shrink c ((flagRead i).value x (r x))) (r x)

variable [DecidableEq K]

/-- A continuation for a known value of the current read. Later products
may have shifted the old registers, whose locations are recorded by `σ`. -/
private def Finish (f : K → ℕ) (i : Option (Fin m)) (r : K → Fin m → K) (k : ℕ) : Prop :=
  ∀ (n : ℕ) (σ : Fin m → Fin n) (z : K), ∃ q : RegisterTree K n, q.Flags 0 k ∧
    ∀ (x : K) (s : Fin n → K), (∀ j, s (σ j) = r x j) →
      (flagRead i).value x (r x) = z → (q.execute x s).1 = f x

section Construction

variable [CharP K 2]

/-- A single comparison recovers the previous read from the new one. -/
private theorem finish_next {f : K → ℕ} {i : Option (Fin m)} {r : K → Fin m → K}
    {k : ℕ} (h : Finish f i r k) (c : K) :
    Finish f (some 0) (pushed i r c) (k+1) := by
  intro n σ y
  obtain ⟨a, ha⟩ := representative c y
  let τ : Fin m → Fin n := fun j => σ j.succ
  obtain ⟨yes, hy, hyes⟩ := h n τ a
  obtain ⟨no, hn, hno⟩ := h n τ (a+c)
  refine ⟨.test (flagRead (i.map τ)) (.const a) yes no, .test _ _ hy hn, ?_⟩
  intro x s hs he
  have hold (j : Fin m) : s (τ j) = r x j := by
    simpa only [τ, pushed, Fin.cons_succ] using hs j.succ
  have hread : (flagRead (i.map τ)).value x s = (flagRead i).value x (r x) := by
    cases i with
    | none => rfl
    | some j => exact hold j
  have hv : shrink c ((flagRead i).value x (r x)) = y := by
    simpa only [flagRead, RegForm.value, pushed, Fin.cons_zero] using he
  change (if (flagRead (i.map τ)).value x s = a then yes.execute x s else no.execute x s).1 = f x
  rw [hread]
  split
  next h₁ => exact hyes x s hold h₁
  next h₁ => exact hno x s hold ((ha _ hv).resolve_left h₁)

/-- Reduce the candidate count to two in `j` products, make one comparison,
and use one more comparison for each product on the way back. -/
private theorem build_flags (f : K → ℕ) (j : ℕ) {m k : ℕ} (S : Finset K)
    (hcard : S.card = 2^(j+1)) (hclosed : Closed S)
    (i : Option (Fin m)) (r : K → Fin m → K)
    (hin : ∀ x, (flagRead i).value x (r x) ∈ S) (h : Finish f i r k) :
    ∃ q : RegisterTree K m, q.Flags j (k+(j+1)) ∧ ∀ x, (q.execute x (r x)).1 = f x := by
  induction j generalizing m k S with
  | zero =>
    obtain ⟨a, b, _, he⟩ := Finset.card_eq_two.mp (show S.card = 2 by simpa using hcard)
    obtain ⟨yes, hy, hyes⟩ := h m id a
    obtain ⟨no, hn, hno⟩ := h m id b
    refine ⟨.test (flagRead i) (.const a) yes no, .test _ _ hy hn, ?_⟩
    intro x
    have hx := hin x
    rw [he, Finset.mem_insert, Finset.mem_singleton] at hx
    change (if (flagRead i).value x (r x) = a then yes.execute x (r x)
      else no.execute x (r x)).1 = f x
    split
    next h₁ => exact hyes x (r x) (fun _ => rfl) h₁
    next h₁ => exact hno x (r x) (fun _ => rfl) (hx.resolve_left h₁)
  | succ j ih =>
    have hgt : 1 < S.card := by rw [hcard]; exact Nat.one_lt_pow (by omega) (by decide)
    obtain ⟨c, hc, hc'⟩ := nonzero_candidate hgt
    have hsize : (S.image (shrink c)).card = 2^(j+1) := by
      apply Nat.mul_right_cancel (m := 2) (by decide)
      rw [← image_card hclosed hc hc', hcard, pow_succ 2 (j+1)]
    have hmem (x : K) :
        (flagRead (some 0)).value x (pushed i r c x) ∈ S.image (shrink c) := by
      simp only [flagRead, RegForm.value, pushed, Fin.cons_zero]
      exact Finset.mem_image_of_mem _ (hin x)
    obtain ⟨q, hq, run⟩ := ih _ hsize (closed_image hclosed c) (some 0) (pushed i r c)
      hmem (finish_next h c)
    refine ⟨.mul (flagRead i) (.add (flagRead i) (.const c)) q, ?_, fun x => run x⟩
    rw [show k + (j + 1 + 1) = k + 1 + (j + 1) by omega]
    exact .mul i c hq

end Construction

/-- Any function on a field of size `2^d` has such a decision tree.
Every path uses exactly `d-1` additions, `d-1` products and `d` tests. -/
theorem flags_upper [Fintype K] {d : ℕ} (hcard : Fintype.card K = 2^d) (f : K → ℕ) :
    ∃ q : RegisterTree K 0, q.depth = 2*d-1 ∧ (∀ x, q.run x = f x) ∧ q.Flags (d-1) d := by
  have hd : d ≠ 0 := by
    rintro rfl
    exact (Fintype.one_lt_card (α := K)).ne' hcard
  have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    (by simpa [hd, hcard] using Nat.cast_card_eq_zero K)
  let r : K → Fin 0 → K := fun _ => Fin.elim0
  have hfinish : Finish f none r 0 := by
    intro n σ z
    refine ⟨.leaf (f z), .leaf, ?_⟩
    intro x s _ he
    exact congrArg f (show x = z from he).symm
  have hsize : (Finset.univ : Finset K).card = 2^(d-1+1) := by
    rw [Finset.card_univ, hcard, Nat.sub_add_cancel (by omega)]
  obtain ⟨q, hq, hr⟩ := build_flags f (d-1) _ hsize (fun _ _ _ _ => Finset.mem_univ _)
    none r (fun _ => Finset.mem_univ _) hfinish
  rw [zero_add, Nat.sub_add_cancel (by omega)] at hq
  exact ⟨q, hq.depth.trans (by omega), hr, hq⟩

/-- Charging each addition too gives exactly `3*d-2` operations, with
the absence of scalar multiplications verified by `additions?`. -/
theorem Flags.charged {d : ℕ} {q : RegisterTree K 0} (h : q.Flags (d-1) d) (x : K) :
    q.cost x = 2*d-1 ∧ q.additions? = some (d-1) ∧ q.cost x + (d-1) = 3*d-2 := by
  have hc : q.cost x = d-1 + d := h.execute_cost x Fin.elim0
  exact ⟨by omega, h.additions, by omega⟩

end RegisterTree
end BlackDLP
