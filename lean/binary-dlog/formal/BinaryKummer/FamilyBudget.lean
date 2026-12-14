import BinaryKummer.FamilyConcrete
import BinaryKummer.FamilyCost
import BinaryLog.ExecuteCost

/-!
# Combined arithmetic schedule of the Kummer family

The two weighted schedules are those of `FamilyCost` and `ExecuteCost`.
The measured quantity includes the projected linear solve, supplementary
table, and online decoder. Input embedding and field presentation are
outside this arithmetic model. The slot count is not a machine-time bound.
-/

namespace BinaryKummer.Family.Cost

open BinaryLog Polynomial

variable {a s q b j : ℕ} {I L F K : Type*} [Field I] [Field L] [Field K]
  [Fintype I] [Fintype L] [Fintype F] [DecidableEq I] [DecidableEq L] [DecidableEq K]

def total (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (e : I →+* L) (f : L →+* K) (θ : K)
    (_enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (coeff : L ≃ Fin (q^2)) : ℕ :=
  setup p hI e f θ idx coeff + Execute.Cost.schedule F I (4*a*(q-1)) s (4*b)

theorem total_bound (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (hL : Fintype.card L = q^2) (e : I →+* L) (f : L →+* K) (θ : K)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (coeff : L ≃ Fin (q^2)) :
    total p hI e f θ enc idx coeff ≤ 2^26*q^11 := by
  have hF : Fintype.card F = s := (Fintype.card_congr enc).trans
    ((Fintype.card_fin _).trans p.hs.symm)
  exact combined_bound p (setup_bound p hI hL e f θ idx coeff)
    (Execute.Cost.schedule_bound _ hF (hI.trans p.hq) p.hd p.size)

theorem vector_bound (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (hL : Fintype.card L = q^2) (e : I →+* L)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (coeff : L ≃ Fin (q^2)) :
    let z := defining p hI e idx
    letI : Fact (Irreducible (X^(q-1)-C z)) := ⟨defining_irreducible p hI hL e idx⟩
    total p hI e (Element.inclusion (q-1) z) (Element.root (q-1) z) enc idx coeff ≤
      2^26*q^11 := by
  intro z
  let _ : Fact (Irreducible (X^(q-1)-C z)) := ⟨defining_irreducible p hI hL e idx⟩
  exact total_bound p hI hL e _ _ enc idx coeff

end BinaryKummer.Family.Cost
