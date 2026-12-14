import BlackCalls

/-!
# Computing the interpolation scale with opaque field labels

The first pass maintains a conjugate of the input and a running product.
The second pass starts at one and replaces `u` by `(u * w)²` for a
fixed weight `w`. Both passes use only addition and multiplication calls.
-/

namespace BlackDLP

variable {K : Type}

private def weightPair (o g : K) : ℕ → Calls K (K × K)
  | 0 => pure (g, o)
  | n + 1 => do
    let p ← weightPair o g n
    let y ← Calls.mul p.1 p.1
    let factor ← Calls.add g y
    let w ← Calls.mul p.2 factor
    pure (y, w)

private def scalePower (o w : K) : ℕ → Calls K K
  | 0 => pure o
  | n + 1 => do
    let u ← scalePower o w n
    let v ← Calls.mul u w
    Calls.mul v v

/-- Compute the scale using `o` as the label for one. -/
def computeScale (o g h : K) (d : ℕ) : Calls K K := do
  let p ← weightPair o g (d - 1)
  let u ← scalePower o p.2 (d - 1)
  Calls.mul h u

variable [Field K] [DecidableEq K]

private theorem weightPair_spec (g : K) (n : ℕ) :
    (weightPair 1 g n).value = (orb g n, weight g (n+1)) ∧
    (weightPair 1 g n).cost = 3 * n := by
  induction n with
  | zero => simp [weightPair, orb, weight]
  | succ n ih =>
    have hs : orb g n * orb g n = orb g (n+1) := by
      rw [orb, orb, pow_succ (2 : ℕ), pow_mul, pow_two]
    simp only [weightPair, Calls.value_bind, Calls.cost_bind, Calls.value_mul,
      Calls.value_add, Calls.value_pure, Calls.cost_mul, Calls.cost_add,
      Calls.cost_pure, ih.1, ih.2, hs]
    exact ⟨congrArg (Prod.mk _) (by simp [weight, Finset.prod_range_succ]), by omega⟩

private theorem scalePower_spec (w : K) (n : ℕ) :
    (scalePower 1 w n).value = w ^ (2^(n+1) - 2) ∧
    (scalePower 1 w n).cost = 2 * n := by
  induction n with
  | zero => simp [scalePower]
  | succ n ih =>
    have hpow : (2^(n+1) - 2 + 1) * 2 = 2^(n+1+1) - 2 := by
      have h := Nat.one_lt_pow (Nat.succ_ne_zero n) (by decide : 1 < (2 : ℕ))
      rw [pow_succ (2 : ℕ) (n+1)]
      omega
    simp only [scalePower, Calls.value_bind, Calls.cost_bind, Calls.value_mul,
      Calls.cost_mul, ih.1, ih.2]
    exact ⟨by rw [← pow_succ, ← pow_two, ← pow_mul, hpow], by omega⟩

/-- Each pass makes `d - 1` iterations and the final product costs one call.
The truncated subtraction also covers degrees zero and one. -/
theorem computeScale_runs (g h : K) (d : ℕ) :
    (computeScale 1 g h d).Runs (scale g h d) (5*d+1) := by
  cases d with
  | zero => simp [computeScale, Calls.Runs, weightPair, scalePower, scale, weight]
  | succ n =>
    obtain ⟨hw, cw⟩ := weightPair_spec g n
    obtain ⟨hp, cp⟩ := scalePower_spec (weight g (n+1)) n
    simp only [computeScale, Calls.Runs, Nat.add_sub_cancel, Calls.value_bind,
      Calls.cost_bind, hw, cw, hp, cp, Calls.value_mul, Calls.cost_mul]
    exact ⟨rfl, by omega⟩

end BlackDLP
