import BlackPrepare
import BlackAnswer

/-!
# One oracle reduction followed by one call to a fixed tape machine

The two costs are recorded separately. The field is presented only
through labelled elements, addition, multiplication and equality. The
cap limits the first-return search. Any cap at least d suffices.
-/

namespace BlackDLP

open BinaryDLP PublicAudit Turing

variable {K : Type} [Field K] [CharP K 2] [DecidableEq K]

/-- The only tape input is the output word from the reduction. -/
theorem reduce {g h : K} (hg : g ≠ 0) (hh : h ≠ 0)
    {d cap : ℕ} (o : Orbit g d) (hd : d ≤ cap) :
    let p := prepareInput g h cap
    p.cost ≤ bound d ∧ p.value.2.length = 3*d+1 ∧
      (∃ f x y, Valid d f x y ∧ p.value.2 = f ++ x ++ y) ∧
      ∀ out, Correct p.value.2 out → FieldAnswer g h (finish p.value.1 out) := by
  let ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  obtain ⟨f,y,r,hv,hf,hx,hy⟩ := prepare_spec ι hg hh o hd
  dsimp only
  rw [r.1]
  exact ⟨r.2,lengthOfValid hv,⟨_,_,_,hv,rfl⟩,fun _ hc => finish_spec ι o hv hf hx hy hc⟩

/-- A single choice of tape alphabet, state set, program and time
exponent serves all the fields and inputs. -/
def OracleTheorem : Prop :=
  ∃ (a s k : ℕ) (M : TM0.Machine (Fin (a+3)) (Fin (s+1))),
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] [DecidableEq K]
      (n : ℕ), Fintype.card K = 2^n →
    ∀ g h : K, g ≠ 0 → h ≠ 0 →
    ∃ d ≤ n, Orbit g d ∧ ∀ cap ≥ d,
      let p := prepareInput g h cap
      let w := p.value.2
      p.cost ≤ 3*d*d+17*d ∧ w.length = 3*d+1 ∧
      ∃ j ≤ (3*d+3)^k, ∃ (q : Fin (s+1)) (out : Word),
        (advance (TM0.step M))^[j] (some ⟨0,tape w⟩) = some ⟨q,tape out⟩ ∧
        TM0.step M ⟨q,tape out⟩ = none ∧ Correct w out ∧
        FieldAnswer g h (finish p.value.1 out)

theorem from_public (pt : PolynomialTime) : OracleTheorem := by
  obtain ⟨a,s,k,M,run⟩ := pt
  refine ⟨a,s,k,M,?_⟩
  intro K _ _ _ _ n hn g h hg hh
  obtain ⟨d,hd,o,_⟩ := findOrbit_runs g h n hn
  refine ⟨d,hd,o,fun cap hcap => ?_⟩
  obtain ⟨cost,hl,_,ans⟩ := reduce hg hh o hcap
  obtain ⟨j,hj,q,out,hs,ht,hc⟩ := run (prepareInput g h cap).value.2
  rw [hl] at hj
  exact ⟨cost,hl,j,hj,q,out,hs,ht,hc,ans out hc⟩

#print axioms prepareInput
#print axioms finish
#print axioms reduce
#print axioms from_public

end BlackDLP
