import BlackDecision

/-!
# Exact budget for arbitrary functions in the polynomial decision model

A test can separate a prescribed subset by using the monic polynomial
with exactly those roots. The decision model supplies the polynomial for
free, subject to its degree limit. The budget counts only degree growth
and tests. It does not bound the work needed to construct the polynomials
or evaluate them by field operations.
-/

namespace BlackDLP

open Polynomial

variable {K : Type} [Field K] [DecidableEq K]

/-- Every feasible split of candidate counts can be realized by a test
on the actual candidate labels. At a singleton leaf the value is fixed. -/
private theorem realize (f : K → ℕ) {m t c : ℕ} (h : Can m t c)
    (S : Finset K) (hs : S.card = c) :
    ∃ q : Strategy K m t, ∀ x ∈ S, q.run x = f x := by
  induction h generalizing S with
  | one hc =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨.leaf 0, fun y hy => (Finset.notMem_empty y hy).elim⟩
    · refine ⟨.leaf (f x), fun y hy => ?_⟩
      exact congrArg f (Finset.card_le_one.mp (hs.le.trans hc) x hx y hy)
  | mul _ ih =>
    obtain ⟨q, hq⟩ := ih S hs
    exact ⟨.grow q, hq⟩
  | @test m t a b _ _ ha ihy ihn =>
    obtain ⟨U, hu, hcu⟩ := Finset.exists_subset_card_eq (show a ≤ S.card by omega)
    have hcv : (S \ U).card = b := by
      rw [Finset.card_sdiff_of_subset hu, hcu, hs, Nat.add_sub_cancel_left]
    obtain ⟨yes, hy⟩ := ihy U hcu
    obtain ⟨no, hn⟩ := ihn (S \ U) hcv
    let p := ∏ y ∈ U, (X - C y)
    have hdeg : p.natDegree ≤ 2 ^ m := by
      unfold p
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simpa only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, hcu] using ha
    have hp (x : K) : p.eval x = 0 ↔ x ∈ U := by
      simp [p, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
    refine ⟨.ask p hdeg yes no, fun x hx => ?_⟩
    rw [Strategy.run]
    split
    next he => exact hy x ((hp x).mp he)
    next he => exact hn x (Finset.mem_sdiff.mpr ⟨hx, (hp x).not.mp he⟩)

/-- A balanced tree with `j` tests has a largest split of size `2^(j-1)`. -/
private theorem balanced {m j t : ℕ} (hm : j ≤ m + 1) (ht : j ≤ t) :
    Can m t (2 ^ j) := by
  induction j generalizing t with
  | zero => exact .one le_rfl
  | succ j ih =>
    cases t with
    | zero => omega
    | succ t =>
      have h := ih (by omega) (show j ≤ t by omega)
      rw [pow_succ, Nat.mul_two]
      exact .test h h (Nat.pow_le_pow_right (by decide) (by omega))

private theorem grow_many {m t c : ℕ} (k : ℕ) (h : Can (m + k) t c) :
    Can m (t + k) c := by
  induction k generalizing m with
  | zero => exact h
  | succ k ih =>
    rw [show m + (k + 1) = m + 1 + k by omega] at h
    exact .mul (ih h)

private theorem enough {d t : ℕ} (hd : 0 < d) (ht : 2 * d - 1 ≤ t) :
    Can 0 t (2 ^ d) := by
  have h : Can (0 + (d - 1)) (t - (d - 1)) (2 ^ d) := balanced (by omega) (by omega)
  have hg := grow_many (m := 0) (d - 1) h
  rwa [Nat.sub_add_cancel (by omega : d - 1 ≤ t)] at hg

private theorem necessary {d t : ℕ} (hd : 0 < d) (h : Can 0 t (2 ^ d)) :
    2 * d - 1 ≤ t := by
  obtain ⟨h₁, h₂⟩ := h.bounds
  have hdt : d ≤ t := le_of_not_gt fun ht =>
    (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) ht).not_ge h₁
  by_contra ht
  rw [Nat.zero_add] at h₂
  have ha := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show t / 2 ≤ d - 1 by omega)
  have hb := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (show (t - 1) / 2 < d - 1 by omega)
  have he : (2 : ℕ) ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
    rw [← Nat.mul_two, ← pow_succ, Nat.sub_add_cancel hd]
  omega

variable [Fintype K] {d t : ℕ}

/-- In the strengthened model, the least budget sufficient for *every*
function is exactly `2*d-1`. An injective output forces this budget. -/
theorem Strategy.optimal (hcard : Fintype.card K = 2 ^ d) (hd : 0 < d) :
    (∀ f : K → ℕ, ∃ q : Strategy K 0 t, ∀ x, q.run x = f x) ↔ 2 * d - 1 ≤ t := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h (fun x => ((Fintype.equivFin K) x).val)
    have hinj : Function.Injective q.run := by
      intro x y he
      rw [hq, hq] at he
      exact (Fintype.equivFin K).injective (Fin.val_injective he)
    apply necessary hd
    simpa only [Finset.card_univ, hcard] using q.can Finset.univ hinj.injOn
  · intro ht f
    obtain ⟨q, hq⟩ := realize f (enough hd ht) Finset.univ (Finset.card_univ.trans hcard)
    exact ⟨q, fun x => hq x (Finset.mem_univ x)⟩

/-- Spend `d-1` steps growing the degree allowance, then `d` steps
bisecting the candidates with free test polynomials. -/
theorem Strategy.upper (hcard : Fintype.card K = 2 ^ d) (hd : 0 < d) (f : K → ℕ) :
    ∃ q : Strategy K 0 (2 * d - 1), ∀ x, q.run x = f x :=
  (Strategy.optimal hcard hd).mpr le_rfl f

end BlackDLP
