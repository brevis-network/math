import BinaryPT.TapeStatement
import BinaryPT.TapeSimulate

/-!
# A uniform classical polynomial-time algorithm for binary-field logarithms

The machine is Mathlib's deterministic one-tape Post-Turing machine TM0.
The state space and tape alphabet are both finite. There is one fixed
machine and one fixed polynomial for all degrees, irreducible moduli,
bases and targets. No precomputation table is part of the input.
-/

namespace BinaryPT

open Turing SingleTape StackVM
open BinaryCircle.BinaryInput (WellFormed check)
open BinaryTwo.Synthetic (poly)
open BinaryHermite (Report)

/-- A time bound for every binary word, including malformed instances.
The operational result is also stated using the partial evaluator. -/
theorem total :
    ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine Column Λ) (k : ℕ),
      Finite Λ ∧ ∀ w : Word,
        ComputesWithin M w (Raw.result w) ((w.length+2)^k) ∧
        TM0.eval M (w.map embed) = Part.some (ListBlank.mk ((Raw.result w).map embed)) ∧
        (Raw.result w = [false,false] ↔
          ¬∃ n cs xs ys, WellFormed n cs xs ys ∧ w = Raw.message cs xs ys) := by
  obtain ⟨m,k,hm⟩ := Raw.stack
  have h₁ := (PolyBound.const 3).mul (.cap k)
  have h₂ := (PolyBound.id.add (.cap k)).add (.const 3)
  obtain ⟨e,he⟩ := h₁.mul h₂
  refine ⟨Control m,inferInstance,machine m,e,inferInstance,fun w => ?_⟩
  obtain ⟨j,hj,hs,ht⟩ := simulate_tight (hm w)
  exact ⟨⟨j,hj.trans (he w.length),.ready none,hs,ht⟩,eval_eq (hm w),Raw.reject w⟩

theorem one_tape : OneTape := by
  obtain ⟨Λ,hi,M,k,hf,hm⟩ := total
  exact ⟨Λ,hi,M,k,hf,fun w => (hm w).1⟩

/-- The unconditional one-tape theorem, with all mathematical input
conditions and both possible answers expanded. The 3n+1 input bits are
the coefficients of the three polynomials, in increasing degree order.
The report contains the exact period even when the logarithm is absent. -/
theorem discrete_logarithm :
    ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine Column Λ) (k : ℕ),
      Finite Λ ∧ ∀ (n : ℕ) (cs xs ys : Bits),
      cs.length = n+1 → (poly cs).Monic → (poly cs).natDegree = n →
      Irreducible (poly cs) → xs.length = n → 1 ∈ xs → ys.length = n → 1 ∈ ys →
      let g := AdjoinRoot.mk (poly cs) (poly xs)
      let t := AdjoinRoot.mk (poly cs) (poly ys)
      ∃ r : Report,
        ComputesWithin M (Raw.message cs xs ys) (output (some r)).bits ((n+2)^k) ∧
        BinarySecant.run n cs xs ys = some r ∧
        check n cs xs ys r = true ∧ r.period = orderOf g ∧
        (match r.answer with
         | some j => g^j = t ∧ ∀ l : ℕ, g^l = t → j ≤ l
         | none => (¬∃ j : ℕ, g^j = t) ∧ g^r.period=1 ∧ t^r.period ≠ 1) := by
  obtain ⟨Λ,hi,M,k,hf,hm⟩ := one_tape.answer
  exact ⟨Λ,hi,M,k,hf,fun n cs xs ys hl hm' hd hir hx gx hy gy =>
    hm n cs xs ys ⟨hl,hm',hd,hir,hx,gx,hy,gy⟩⟩

end BinaryPT

