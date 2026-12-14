import BinaryPT.BitBasic

/-!
# Iteration and left shifts for verified programs

Every call of a loop body inherits the original resource budget. The
counter and the current state's code are paired with the actual input.
The budget tree itself is never passed to the program.
-/

namespace BinaryPT

variable {I : Type} {B X : I → Tree}

/-- Compile an iteration whose step is verified on all reachable calls.
The state type can depend on both the input and the iteration number. -/
theorem BP.loop {n : I → ℕ} {A : I → ℕ → Type} [∀ i j, Pack (A i j)]
    (hn : BP B X n) (hs : Small B n) (st : ∀ i j, A i j)
    (hw : ∃ k : ℕ, ∀ i j, j ≤ n i → (encode (st i j)).width ≤ ((B i).width + 2)^k)
    (h0 : BP B X (fun i => st i 0))
    (hstep : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, BSub B X Y σ →
      ∀ {j : J → ℕ}, (∀ t, j t < n (σ t)) → BP (fun t => B (σ t)) Y j →
        BP (fun t => B (σ t)) Y (fun t => st (σ t) (j t)) →
        BP (fun t => B (σ t)) Y (fun t => st (σ t) (j t + 1))) :
    BP B X (fun i => st i (n i)) := by
  let J := Σ i, Fin (n i)
  let Z : J → Tree := fun t => B t.1
  let j : J → ℕ := fun t => t.2.val
  let s : J → Tree := fun t => encode (st t.1 (j t))
  let Y : J → Tree := fun t => .pair (X t.1) (.pair (.num (j t)) (s t))
  obtain ⟨kw, hkw⟩ := hw
  obtain ⟨kn, hkn⟩ := hs
  have sx := hn.base.reindex (fun t : J => t.1)
  have sj : Small Z j := ⟨kn, fun t => t.2.isLt.le.trans (hkn t.1)⟩
  have ss : Small Z (fun t => (s t).width) := ⟨kw, fun t => hkw _ _ t.2.isLt.le⟩
  have sy : Small Z (fun t => (Y t).width) := (sx.add (sj.size.succ.add ss).succ).succ
  have hY : BP Z Y Y := BP.input sy
  have hsub : BSub B X Y (fun t => t.1) := hY.left
  have hj : BP Z Y j := BP.of_raw hY.right.left
  have hst : BP Z Y (fun t => st t.1 (j t)) := BP.of_raw hY.right.right
  obtain ⟨b, kb, vb, hb⟩ := hstep hsub (j := j) (fun t => t.2.isLt) hj hst
  obtain ⟨c, kc, vc, hc⟩ := hn
  obtain ⟨a, ka, va, ha⟩ := h0
  let K := max (max kc kn) (max ka kb)
  refine ⟨.loop c a b, K, .loop vc va vb, fun i => ?_⟩
  have lift {e : ℕ} (he : e ≤ K) : ((B i).width + 2)^e ≤ ((B i).width + 2)^K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) he
  refine Run.loop (fun u => encode (st i u)) ((hc i).mono (lift (by omega)))
    ((hkn i).trans (lift (by omega))) ((ha i).mono (lift (by omega))) ?_
  intro u hu
  exact (hb ⟨i, u, hu⟩).mono (lift (by omega))

theorem size_mul_two_pow_le (a b : ℕ) : (a * 2 ^ b).size ≤ a.size + b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.pow_pos (by decide))

/-- Shift by repeated doubling, using only addition in the loop body. -/
theorem BP.shift {x y : I → ℕ} (hx : BP B X x) (hy : BP B X y) (hs : Small B y) :
    BP B X (fun i => x i * 2 ^ y i) := by
  refine hy.loop hs (fun i j => x i * 2 ^ j) ?_ ?_ ?_
  · obtain ⟨k, hk⟩ := (hx.bitSize.add hs).succ
    refine ⟨k, fun i j hj => ?_⟩
    have h := (size_mul_two_pow_le (x i) j).trans (Nat.add_le_add le_rfl hj)
    exact (Nat.succ_le_succ h).trans (hk i)
  · exact hx.congr fun _ => by simp
  · intro J Y σ _ j _ _ h
    exact (h.nadd h).congr fun _ => by rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]

end BinaryPT
