import ECSolve.Specification
import LocalTape
import RateSqrtTwelve

/-!
Optional interface test against the published ec-dlog-lean-v1 definitions.
Neither the correctness nor the running time of a concrete solver is assumed
to follow from a definitional equality.
-/

namespace SqrtTwelveInterface

open ECSolve.Specification ECIdentity.Rate SqrtTwelveRate Filter Turing

/-- The two clock clauses coincide with the published definition. -/
theorem rate_at_v1 {time : ℕ → ℕ} {C : ℝ}
    (counts : ∀ᶠ q in atTop, ∃ G S N L A, Schedule (bits q) C (time q) G S N L A) :
    (∀ q, time q ≤ clock time q) ∧
      ECSolve.Specification.rate (clock time) (Real.sqrt 12) :=
  SqrtTwelveRate.exact_clock counts

/-- The same TM0 steps and the same final halt test as in the public statement. -/
theorem halts_at_v1 {a s : ℕ} (M : TM0.Machine (Fin (a+3)) (Fin (s+1)))
    (w v : ECSolve.Specification.Bits) (t : ℕ) :
    ECSolve.Specification.halts M w v t ↔
      ∃ j ≤ t, ∃ q : Fin (s+1),
        LocalTape.run M ⟨0, tape w⟩ j = some ⟨q, tape v⟩ ∧
        TM0.step M ⟨q, tape v⟩ = none :=
  Iff.rfl

end SqrtTwelveInterface

#print axioms SqrtTwelveInterface.rate_at_v1
#print axioms SqrtTwelveInterface.halts_at_v1
