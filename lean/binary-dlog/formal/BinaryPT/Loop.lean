import BinaryPT.Basic

/-!
# Iteration on reachable states

The type of the state may vary with both the input and the iteration.
The loop body is compiled once on a family indexed by the actual calls.
-/

namespace BinaryPT

/-- Compute the final state of a polynomially bounded loop. The step
program need only compute successors of states on the given trajectory. -/
theorem P.loop {I : Type} {X : I → Tree} {n : I → ℕ}
    {A : I → ℕ → Type} [∀ i j, Pack (A i j)]
    (hn : P X n) (hs : Small X n) (st : ∀ i j, A i j)
    (hw : ∃ k : ℕ, ∀ i j, j ≤ n i → (encode (st i j)).width ≤ ((X i).width + 2)^k)
    (h0 : P X (fun i => st i 0))
    (hstep : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → ℕ}, (∀ t, j t < n (σ t)) → P Y j →
        P Y (fun t => st (σ t) (j t)) → P Y (fun t => st (σ t) (j t + 1))) :
    P X (fun i => st i (n i)) := by
  let J := Σ i, Fin (n i)
  let Z : J → Tree := fun t => X t.1
  let j : J → ℕ := fun t => t.2.val
  let s : J → Tree := fun t => encode (st t.1 (j t))
  let Y : J → Tree := fun t => .pair (Z t) (.pair (.num (j t)) (s t))
  have hY := P.input Y
  have hsub : Sub X Y (fun t => t.1) := hY.left
  have hj : P Y j := P.of_raw hY.right.left
  have hst : P Y (fun t => st t.1 (j t)) := P.of_raw hY.right.right
  obtain ⟨b, kb, hb⟩ := hstep hsub (j := j) (fun t => t.2.isLt) hj hst
  -- Measure the extended input against the original input at the same call.
  obtain ⟨kw, hkw⟩ := hw
  obtain ⟨kn, hkn⟩ := hs
  have sj : Small Z j := ⟨kn, fun t => t.2.isLt.le.trans (hkn t.1)⟩
  have ss : Small Z (fun t => (s t).width) := ⟨kw, fun t => hkw _ _ t.2.isLt.le⟩
  have sy : Small Z (fun t => (Y t).width) :=
    ((Small.width Z).add (sj.size.succ.add ss).succ).succ
  obtain ⟨k, hk⟩ := sy.cap kb
  obtain ⟨c, kc, hc⟩ := hn
  obtain ⟨a, ka, ha⟩ := h0
  let K := max (max kc kn) (max ka k)
  refine ⟨.loop c a b, K, fun i => ?_⟩
  have lift {e : ℕ} (he : e ≤ K) : ((X i).width + 2)^e ≤ ((X i).width + 2)^K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) he
  refine Run.loop (fun u => encode (st i u)) ((hc i).mono (lift (by omega)))
    ((hkn i).trans (lift (by omega))) ((ha i).mono (lift (by omega))) ?_
  intro u hu
  let t : J := ⟨i, u, hu⟩
  exact (hb t).mono ((hk t).trans (lift (by omega)))

end BinaryPT
