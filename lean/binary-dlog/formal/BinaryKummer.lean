import BinaryKummer.FamilyBudget
import BinaryKummer.FamilyCost
import BinaryKummer.FamilyDegrees
import BinaryKummer.FamilySolve
import BinaryKummer.KatzSolve

/-!
# Binary logarithms via the Kummer relation matrix

`main` covers every degree satisfying the arithmetic test.  The full
Kummer-field linear table under a character-sum bound is a separate
result, `Full.of_katz`. The main theorem does not need that bound.
-/

noncomputable section

namespace BinaryKummer

open Family Polynomial BinaryLog
open scoped Classical

local instance gfEnum (r : ℕ) : Fintype (GaloisField 2 r) := Fintype.ofFinite _
attribute [local instance] BinaryKummer.Family.circleList

variable {n a s q b j : ℕ} {E : Type*} [Field E] [Fintype E] [CharP E 2]

/-- The assertion fixes the models of the three small fields. The two
coordinate vectors are the output of elimination on an explicit matrix.
No table, generator or logarithm appears among the inputs. -/
def Verified (p : Parameters a s q b j) (E : Type*) [Field E] : Prop :=
  let F := GaloisField 2 a
  let I := GaloisField 2 (a*2)
  let L := GaloisField 2 (a*4)
  ∃ (hI : Fintype.card I = q) (hL : Fintype.card L = q^2) (e : I →+* L)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (coeff : L ≃ Fin (q^2)),
    let c := chooseScalar p hI idx
    let z := e ((c^2 : Iˣ) : I)
    let P := X^(q-1) - C z
    letI : Fact (Irreducible P) := ⟨kummer_irreducible p hL
      (coefficient_order e (chooseScalar_order p hI idx))⟩
    let D := chooseData p hI idx p.retained.dvd p.retained.const
    let cols := Enumerate.points q coeff
    let A := Enumerate.circle hI idx e
    let t := quotientPair p hI e idx coeff
    Nonempty (E →+* AdjoinRoot P) ∧
    cols.length = q+1 ∧ (Enumerate.rows idx cols).length = (q+2)*(q+1) ∧
    D.Valid A t.1 t.2 ∧
    ∀ u : E →+* AdjoinRoot P, ∀ x y : E, x ≠ 0 → y ≠ 0 →
      Correct x y (Family.run p hI hL e (AdjoinRoot.of P) (AdjoinRoot.root P)
        enc idx coeff (u x) (u y))

/-- The family theorem, including existence of the chosen models. -/
theorem main (p : Parameters a s q b j) (hn : n ∣ 4*a*b)
    (hE : Fintype.card E = 2^n) : Verified p E := by
  have ha : 0 < a := by
    by_contra! hh
    have hs := p.hs3
    rw [p.hs, Nat.eq_zero_of_le_zero hh, pow_zero] at hs
    omega
  have hc (k : ℕ) (hk : k ≠ 0) : Fintype.card (GaloisField 2 k) = 2^k :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 k hk)
  have hI₀ := hc (a*2) (by omega)
  have hI := hI₀.trans p.hqpow.symm
  have hL : Fintype.card (GaloisField 2 (a*4)) = q^2 := by
    rw [hc _ (by omega),p.hqpow,← pow_mul,show a*2*2=a*4 by ring]
  obtain ⟨e⟩ := BinaryLog.Model.exists_embedding (a*2) a 4 ha (by decide)
    (Nat.mul_dvd_mul_left _ (by decide)) hI₀
  let enc := Fintype.equivFinOfCardEq (hc a ha.ne')
  let idx := Fintype.equivFinOfCardEq (hI₀.trans (pow_mul _ _ _))
  let coeff := Fintype.equivFinOfCardEq hL
  obtain ⟨he,hlen,hrows,hvalid,_⟩ := quotient_solve p hI hL e enc idx coeff hn hE
  exact ⟨hI,hL,e,enc,idx,coeff,he,hlen,hrows,hvalid,(quotient_run p hI hL e enc idx coeff hn hE).2⟩

/-- Explicit parameter guarantee for the two families 2^u ± 1. -/
theorem near_power {u : ℕ} (hu : 0 < u) (hn : n = 2^u-1 ∨ n = 2^u+1)
    (hE : Fintype.card E = 2^n) :
    ∃ a s q j, ∃ p : Parameters a s q n j,
      q ≤ (256*(4*n)^2*(n+1))^2 ∧ Verified p E := by
  obtain ⟨a,s,q,j,p,hd,hq⟩ := Degrees.near_power hu hn
  exact ⟨a,s,q,j,p,hq,main p hd hE⟩

/-- Search for an admissible exponent in the supplied range. -/
theorem searched {R : ℕ} (hn : 0 < n) (ha : Degrees.search n R = some a)
    (hE : Fintype.card E = 2^n) :
    a ≤ R ∧ ∃ p : Parameters a (2^a) ((2^a)^2) (Degrees.leastB n a)
      (((2^a)^2-1)/Degrees.leastB n a), Verified p E := by
  obtain ⟨hl,p,hd⟩ := Degrees.search_spec hn ha
  exact ⟨hl,p,main p hd hE⟩

end BinaryKummer
