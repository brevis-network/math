import BlackLower

/-!
# A lower bound even with free low-degree test polynomials

For a fixed base and a variable target, m field products permit
polynomials of degree at most 2^m in the target. Allow every such
polynomial at a decision node, at the price of a single equality
test. A growth node doubles the degree allowance at unit cost.
The only returned information is the bit at each test. All choices
may depend on the answers already received.
-/

namespace BlackDLP

open Polynomial

inductive Strategy (K : Type) [Field K] : ℕ → ℕ → Type
  | leaf {m t} (j : ℕ) : Strategy K m t
  | grow {m t} (next : Strategy K (m+1) t) : Strategy K m (t+1)
  | ask {m t} (p : K[X]) (deg : p.natDegree ≤ 2^m)
      (yes no : Strategy K m t) : Strategy K m (t+1)

variable {K : Type} [Field K] [DecidableEq K] {m t : ℕ}

def Strategy.run : {m t : ℕ} → Strategy K m t → K → ℕ
  | _, _, .leaf j, _ => j
  | _, _, .grow next, x => next.run x
  | _, _, .ask p _ y n, x => if p.eval x = 0 then y.run x else n.run x

theorem Strategy.can (q : Strategy K m t) (S : Finset K)
    (inj : Set.InjOn q.run ↑S) : Can m t S.card := by
  induction q generalizing S with
  | leaf j =>
    exact .one (Finset.card_le_one.mpr fun _ hx _ hy => inj hx hy rfl)
  | grow next ih =>
    exact .mul (ih S fun _ hx _ hy h => inj hx hy h)
  | @ask m t p deg yes no ihy ihn =>
    by_cases hz : p = 0
    · have hy : Set.InjOn yes.run ↑S := by
        intro x hx y hy h
        exact inj hx hy (by simpa only [Strategy.run, hz, eval_zero, if_true] using h)
      simpa only [zero_add] using Can.test (Can.one (Nat.zero_le 1)) (ihy S hy) (Nat.zero_le _)
    let U := S.filter fun x => p.eval x = 0
    let V := S.filter fun x => ¬ p.eval x = 0
    have cu : U.card ≤ 2^m := by
      have sub : U ⊆ p.roots.toFinset := by
        intro x hx
        exact Multiset.mem_toFinset.mpr ((mem_roots hz).mpr (Finset.mem_filter.mp hx).2)
      exact (Finset.card_le_card sub).trans
        ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans deg))
    have cy : Set.InjOn yes.run ↑U := by
      intro x hx y hy h
      obtain ⟨sx, ex⟩ := Finset.mem_filter.mp hx
      obtain ⟨sy, ey⟩ := Finset.mem_filter.mp hy
      apply inj sx sy
      simp only [Strategy.run, ex, ey, if_true, h]
    have cn : Set.InjOn no.run ↑V := by
      intro x hx y hy h
      obtain ⟨sx, ex⟩ := Finset.mem_filter.mp hx
      obtain ⟨sy, ey⟩ := Finset.mem_filter.mp hy
      apply inj sx sy
      simp only [Strategy.run, ex, ey, if_false, h]
    have he : U.card + V.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (fun x => p.eval x = 0)
    exact he ▸ Can.test (ihy U cy) (ihn V cn) cu

/-- In a full-order instance different targets force different answers. -/
theorem Strategy.covers [Fintype K] {d : ℕ} (hcard : Fintype.card K = 2^d)
    (g : K) (q : Strategy K 0 t) (h : ∀ x : K, x ≠ 0 → g^(q.run x) = x) :
    Can 0 t (2^d-1) := by
  let S : Finset K := Finset.univ.erase 0
  have hc : S.card = 2^d-1 := by
    rw [show S = Finset.univ.erase 0 from rfl,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  rw [← hc]
  apply q.can
  intro x hx y hy he
  have hx' := h x (Finset.mem_erase.mp hx).1
  have hy' := h y (Finset.mem_erase.mp hy).1
  exact hx'.symm.trans ((congrArg (fun i : ℕ => g^i) he).trans hy')

theorem Strategy.lower [Fintype K] {d : ℕ} (hcard : Fintype.card K = 2^d)
    (hd : 3 ≤ d) (g : K) (q : Strategy K 0 t)
    (h : ∀ x : K, x ≠ 0 → g^(q.run x) = x) : 2*d-1 ≤ t :=
  Can.lower hd (Strategy.covers hcard g q h)

#print axioms Strategy.lower

end BlackDLP
