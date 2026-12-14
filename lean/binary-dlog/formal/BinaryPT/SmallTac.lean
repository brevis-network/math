import BinaryPT.Small

/-!
# Automation for uniform bounds

`pt_small` combines `Small` hypotheses using the arithmetic closure lemmas.
Use `pt_small [h₁, h₂]` for additional bounds, such as projections from a
structure. Powers are handled for bounded exponents and for expressions
such as `2 ^ Nat.clog 2 n`. A polynomial bound on the exponent alone
does not imply a polynomial bound on the power.
-/

namespace BinaryPT

macro "pt_small" : tactic =>
  `(tactic|
    solve_by_elim (maxDepth := 64) (transparency := .reducible)
      -symm -exfalso -intro -constructor only
      [*, Small.const, Small.width, Small.bool, Small.add, Small.mul, Small.pow,
       Small.max, Small.sub, Small.div, Small.mod, Small.ite, Small.min_left,
       Small.min_right, Small.sqrt, Small.size, Small.log2, Small.log, Small.clog, Small.succ,
       Small.pred, Small.shiftRight, Small.shiftLeft, Small.gcd, Small.lcm,
       Small.mod_right, Small.pow_log, Small.pow_clog, Small.two_pow_log2,
       Small.two_pow_size, Small.pow_add, Small.pow_mul_const, Small.pow_const_mul,
       Small.pow_le])

macro "pt_small" " [" hs:term,* "]" : tactic => do
  let mut tac ← `(tactic| pt_small)
  for h in hs.getElems.reverse do
    tac ← `(tactic| (have := $h; $tac))
  return tac

section

variable {I : Type} {X : I → Tree} {f g u : I → ℕ}

example (hf : Small X f) (hg : Small X g) (c : ℕ) :
    Small X (fun i => (max (f i) (g i) + 2)^c * ((X i).width + 1)) := by
  pt_small

example (hf : Small X f) (b : I → Bool) :
    Small X (fun i => if b i then (f i / u i).size else (b i).toNat) := by
  pt_small

example (hf : Small X f) (hg : Small X g) :
    Small X (fun i => min (u i) ((f i).gcd (g i) + Nat.log 2 (f i) + (g i).log2)) := by
  pt_small

example (hf : Small X f) (hg : ∀ i, 0 < f i) :
    Small X (fun i => u i % f i) := by
  pt_small

example (hf : Small X f) (n : ℕ) (h : ∀ i, g i ≤ n) :
    Small X (fun i => f i ^ g i) := by
  pt_small

example (hf : Small X f) (hg : Small X g) (k : ℕ) :
    Small X (fun i => ((f i - u i).sqrt <<< k) + (g i >>> u i).succ +
      Nat.clog (u i) ((f i).lcm (g i)).pred) := by
  pt_small

example (hf : Small X f) (hg : Small X g) :
    Small X (fun i => 2 ^ Nat.clog 2 (32 * f i) + 2 ^ ((f i).log2 + 1) +
      2 ^ (3 * (g i).size) + f i ^ (Nat.log (f i) (g i) * 2)) := by
  pt_small

example (h : Small X f ∧ Small X g) :
    Small X (fun i => (f i + g i + 1)^8) := by
  pt_small [h.1, h.2]

example (hf : Small X f) (hg : Small X g) : Small X (fun i => f i + g i) := by
  fail_if_success
    have : Small X (fun i => f i ^ g i) := by pt_small
  pt_small

end

end BinaryPT
