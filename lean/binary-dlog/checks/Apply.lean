import Standalone
import BinaryPT.Solve

/- Apply the statement-only consequences to the actual theorem. -/
namespace PublicAudit
open BinaryDLP Turing

theorem totalUnique (w : Word) : ∃! out, Correct w out := by
  obtain ⟨_,_,_,_,hm⟩ := polynomial_time
  obtain ⟨_,_,_,out,_,_,hc⟩ := hm w
  exact ⟨out,hc,fun _ hu => uniqueCorrect hu hc⟩

theorem firstHalt :
    ∃ (a s k : ℕ) (M : TM0.Machine (Fin (a+3)) (Fin (s+1))),
      ∀ w : Word, ∃ j ≤ (w.length+2)^k, ∃ out : Word, Correct w out ∧
        TM0.eval M (w.map symbol) = Part.some (ListBlank.mk (out.map symbol)) ∧
        ∀ i, (advance (TM0.step M))^[i] (some (TM0.init (w.map symbol))) = none ↔ j < i :=
  evaluator polynomial_time

#print axioms totalUnique
#print axioms firstHalt

end PublicAudit
