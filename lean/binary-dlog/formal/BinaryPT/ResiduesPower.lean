import BinaryPT.Integer
import BinaryPT.Loop

/-!
# Binary exponentiation in a uniformly bounded monoid

The loop reads bits from most significant to least significant. Its state
is the power belonging to the prefix already read. The exponent may have
exponential value, since the loop count is exactly its binary length.
-/

namespace BinaryPT.P

private theorem binary_step {A : Type} [Monoid A] (x : A) (n k : ℕ) :
    let u := x ^ (n >>> (k + 1))
    (if n.testBit k then u * u * x else u * u) = x ^ (n >>> k) := by
  dsimp only
  simp only [Nat.shiftRight_succ, Nat.testBit_eq_decide_div_mod_eq,
    ← Nat.shiftRight_eq_div_pow, decide_eq_true_eq, ← sq, ← pow_mul']
  split
  next h =>
    rw [← pow_succ, ← h, Nat.div_add_mod]
  next h =>
    congr 1
    omega

variable {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
  {x : ∀ i, A i}

/-- Repeated squaring with a polynomial bound on every accumulator. -/
theorem monoidPow [∀ i, Monoid (A i)] {n : I → ℕ}
    (hOne : P X (fun i => (1 : A i)))
    (hMul : PF₂ X (fun i (u v : A i) => u * v)) (hB : Bounded X A)
    (hx : P X x) (hn : P X n) : P X (fun i => x i ^ n i) := by
  let st := fun i (j : ℕ) => x i ^ (n i >>> ((n i).size - j))
  obtain ⟨k, hk⟩ := hB
  refine (hn.size.loop (A := fun i _ => A i) hn.bitSize st
    ⟨k, fun i _ _ => hk i _⟩ ?_ ?_).congr ?_
  · apply hOne.congr
    intro i
    unfold st
    rw [Nat.sub_zero, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (Nat.lt_size_self _), pow_zero]
  · intro J Y σ hs j hj hjp hu
    have hbit := (hn.pull hs).testBit ((hn.size.pull hs).nsub hjp.succ)
    have hsq := hMul hs hu hu
    apply (hbit.bite (hMul hs hsq (hx.pull hs)) hsq).congr
    intro t
    have he : (n (σ t)).size - j t = (n (σ t)).size - (j t + 1) + 1 := by
      have := hj t
      omega
    unfold st
    rw [he]
    exact binary_step _ _ _
  · intro i
    unfold st
    rw [Nat.sub_self, Nat.shiftRight_zero]

/-- Signed exponentiation is natural exponentiation followed, if needed,
by inversion. This also works with the total inverse on a field. -/
theorem groupZPow [∀ i, DivInvMonoid (A i)] {n : I → ℤ}
    (hOne : P X (fun i => (1 : A i)))
    (hMul : PF₂ X (fun i (u v : A i) => u * v))
    (hInv : PF X (fun i (u : A i) => u⁻¹)) (hB : Bounded X A)
    (hx : P X x) (hn : P X n) : P X (fun i => x i ^ n i) := by
  have hu := monoidPow hOne hMul hB hx hn.natAbs
  apply (hn.isNeg.ite (hInv.apply hu) hu).congr
  intro i
  cases n i with
  | ofNat a => exact (zpow_natCast (x i) a).symm
  | negSucc a =>
    rw [if_pos (show Int.negSucc a < 0 by omega), zpow_negSucc]
    rfl

end BinaryPT.P
