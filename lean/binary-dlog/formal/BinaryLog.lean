import BinaryLog.ExecuteCost
import BinaryLog.EliminatePrefix
import BinaryLog.Bezout
import BinaryLog.LinearCost
import BinaryLog.Execute
import BinaryLog.PrimePowerCost
import BinaryLog.Trial
import BinaryLog.Offline
import BinaryLog.Work

/-!
# Discrete logarithms over binary fields with a uniquely verifiable advice table

The main theorem combines the existence of the field model, a bit bound for
the table, uniqueness under an explicit verification test, the correctness
of the solver and a bound on a separately defined weighted schedule.
-/

noncomputable section

namespace BinaryLog

open Pipeline Advice
open scoped Classical

universe u

local instance (r : ℕ) : Fintype (GaloisField 2 r) := Fintype.ofFinite _

/-- For each degree at least two, a single uniquely verifiable table serves
all presentations, all embeddings and all nonzero input pairs. The weight
counts indices and a cubic charge for each dense linear solve. It does
not charge for generating the table or claim a Turing-machine bit bound.
See `Advice.degree_one` for the remaining degree. -/
theorem main (n : ℕ) (hn : 2 ≤ n) :
    ∃ k d : ℕ, Size.Bounds n k d ∧ d = 2 * n ∧
      (2 ^ k) ^ 2 * n ≤ 4194304 * n ^ 5 ∧
      Work.schedule (RadixField k) (Index k) (2 ^ k) d ≤ 2^96 * n^16 ∧
      ∃ A : Public k d, Sound (2 ^ k) A ∧
      ∃ e : Index k ≃ Fin ((2 ^ k) ^ 2),
        (∃! code : Bits n k, Certified A e code) ∧
        (∀ code : Bits n k, Certified A e code → Solves.{u} A e code) := by
  obtain ⟨k,d,b,hd,hbits,A,hs,e,hu,hc⟩ := fixed_degree_unique.{u} n hn
  have hF : Fintype.card (RadixField k) = 2^k :=
    (Fintype.card_congr A.enc).trans (Fintype.card_fin _)
  exact ⟨k, d, b, hd, hbits, Work.polynomial hF hs.card b, A, hs, e, hu, hc⟩

end BinaryLog
