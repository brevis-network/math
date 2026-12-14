import BinaryPT.Semantics
import BinaryPT.Types

/-!
# From bounded traces to one polynomially charged deterministic program

The exponent is fixed before seeing an index. The evaluator receives only
the input tree, without the family index, a resource cap, or a trace.
-/

namespace BinaryPT

namespace Run

/-- Substituting the trace bound into the machine estimate gives an
explicit exponent, also when the original cap exponent is zero. -/
theorem polynomial_cost {x y : Tree} {k : ℕ} {p : Prog}
    (h : Run ((x.width + 2)^k) p x y) :
    (p.eval x).cost ≤ (x.width + 2)^((k + 2) * p.degree) := by
  have h₁ : 1 ≤ (x.width + 2)^k := Nat.one_le_pow _ _ (by omega)
  have h₂ : 3 ≤ (x.width + 2)^2 :=
    (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left (by omega) _)
  apply h.eval_cost.trans
  rw [Nat.pow_mul, Nat.pow_add]
  apply Nat.pow_le_pow_left
  exact (show (x.width + 2)^k + 2 ≤ (x.width + 2)^k * 3 by omega).trans
    (Nat.mul_le_mul_left _ h₂)

end Run

namespace P

variable {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)] {v : ∀ i, A i}

/-- A single deterministic program computes every requested encoding,
with polynomial charge in the binary tree width. -/
theorem machine (h : P X v) :
    ∃ p : Prog, ∃ k : ℕ, ∀ i, (p.eval (X i)).out = encode (v i) ∧
      (p.eval (X i)).cost ≤ ((X i).width + 2)^k := by
  obtain ⟨p, k, hp⟩ := h
  exact ⟨p, (k + 2) * p.degree, fun i => ⟨(hp i).eval_out, (hp i).polynomial_cost⟩⟩

/-- Data hidden in the family index cannot affect the output encoding
when the entire observable input is unchanged. -/
theorem same_input (h : P X v) {i j : I} (hij : X i = X j) :
    encode (v i) = encode (v j) := by
  obtain ⟨p, k, hp⟩ := h
  exact (hp i).eval_out.symm.trans
    ((congrArg (fun x => (p.eval x).out) hij).trans (hp j).eval_out)

end P
end BinaryPT
