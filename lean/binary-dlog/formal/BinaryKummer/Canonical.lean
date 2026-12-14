import BinaryKummer.FamilyChoose
import BinaryKummer.FamilyMain

/-!
# Canonical Kummer extension for a fixed pair of small-field presentations

The embedding of the given input field into the quotient may be arbitrary.
The scalar, quadratic point, character and Kummer root are prescribed.
-/

namespace BinaryKummer.Family

open Polynomial BinaryLog
open scoped Classical

variable {a s q b j : ℕ} {I L F : Type*} [Field I] [Field L] [Field F]
  [Fintype I] [Fintype L] [Fintype F] [DecidableEq I] [DecidableEq L]
  [CharP I 2] [CharP L 2]

noncomputable local instance circleList : Fintype (rootsOfUnity (q+1) L) :=
  Realize.enumeration q L

/-- Given the small fields and their labellings, use the quotient by
X^(q-1) minus the chosen generator. No factorization of the large group
order is supplied and no logarithms are assumed. -/
theorem quotient_solution (p : Parameters a s q b j)
    (hI : Fintype.card I = q) (hL : Fintype.card L = q^2)
    (e : I →+* L) (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2))
    (coeff : L ≃ Fin (q^2))
    {n : ℕ} (hn : n ∣ 4*a*b) {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (hE : Fintype.card E = 2^n) :
    let c := chooseScalar p hI idx
    let z := e ((c^2 : Iˣ) : I)
    let P := X^(q-1) - C z
    letI : Fact (Irreducible P) := ⟨kummer_irreducible p hL
      (coefficient_order e (chooseScalar_order p hI idx))⟩
    let D := chooseData p hI idx p.retained.dvd p.retained.const
    let A := Realize.circle hI e
    Nonempty (E →+* AdjoinRoot P) ∧ (∃ x w, D.Valid A x w) ∧
    ∀ x w, D.Valid A x w → ∀ u : E →+* AdjoinRoot P,
      ∀ g h : E, g ≠ 0 → h ≠ 0 →
        Correct g h (solve p (Realize.polar hI hL e) D (AdjoinRoot.of P)
          (AdjoinRoot.root P) (chooseOmega q coeff) x enc idx (u g) (u h)) := by
  intro c z P D A
  let _ : Fact (Irreducible P) := ⟨kummer_irreducible p hL
    (coefficient_order e (chooseScalar_order p hI idx))⟩
  have hnK : Nat.card (AdjoinRoot P) = q^(2*(q-1)) := quotient_card p hL z
  have : Finite (AdjoinRoot P) := Nat.finite_of_card_ne_zero
    (hnK.symm ▸ pow_ne_zero _ (by have := p.hq3; omega : q ≠ 0))
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have hK : Fintype.card (AdjoinRoot P) = q^(2*(q-1)) :=
    (Nat.card_eq_fintype_card.symm.trans hnK)
  have : CharP (AdjoinRoot P) 2 := charP_of_injective_ringHom (AdjoinRoot.of P).injective 2
  obtain ⟨u⟩ := exists_input_embedding p hn hE hK
  have hr (v : E →+* AdjoinRoot P) := solve_correct p (Realize.polar hI hL e) hK D
    (root_X_pow_sub_C_pow _ z) (choose_pair p hI hL e idx coeff) enc idx hn hE v
  exact ⟨⟨u⟩,(hr u).1,fun x w hx v => (hr v).2 x w hx⟩

end BinaryKummer.Family
