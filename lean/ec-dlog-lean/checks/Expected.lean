import ECSolve.Specification
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
These two propositions are elaborated without importing ECSolve.Verification.
Their declaration records are exported first. The two applications of
these specifications to proof constants are checked in Links.lean.
-/

namespace ECSolve.Expected
open Primary Specification Filter Real Turing

def search : Prop :=
  ∃ c : ℝ, 0 < c ∧ SearchAt c

def single : Prop :=
  ∃ (c : ℝ) (_ : 0 < c) (a s : ℕ), ∃ M : TM0.Machine (Fin (a+3)) (Fin (s+1)),
  ∃ t : ℕ → ℕ,
    Tendsto (fun q => log (t q) / √(log q * log (log q))) atTop (nhds c) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop,
      (t q : ℝ) ≤ exp ((c + ε) * √(log q * log (log q)))) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun q => (t q : ℝ) / (q:ℝ)^ε) atTop (nhds 0)) ∧
    ∀ D : CurveInput, ∃ z : Option ℕ,
      (z = none ↔ ¬ ∃ n : ℕ, n • D.P = D.Q) ∧
      (∀ n : ℕ, z = some n ↔ n • D.P = D.Q ∧ ∀ i : ℕ, i • D.P = D.Q → n ≤ i) ∧
      halts M (input D) (output z) (t D.q)

end ECSolve.Expected
