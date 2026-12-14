import BinaryKummer.FamilyField
import BinaryKummer.FamilyRun

/-!
# Executable Kummer family in the vector representation

The large field is represented by vectors of length `q-1` over the
coefficient field. The defining constant, the coefficient embedding and
the Kummer root are computed here. An embedding of an external input
field is supplied separately when its elements are not yet vectors.
-/

namespace BinaryKummer.Family

open Polynomial BinaryLog

variable {a s q b j : ℕ} {I L F : Type*} [Field I] [Field L] [Field F]
  [Fintype I] [Fintype L] [Fintype F] [DecidableEq I] [DecidableEq L]

/-- Defining coefficient for the chosen scalar. -/
def defining (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (e : I →+* L) (idx : I ≃ Fin ((2^a)^2)) : L :=
  e (((chooseScalar p hI idx)^2 : Iˣ) : I)

abbrev Ambient (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (e : I →+* L) (idx : I ≃ Fin ((2^a)^2)) :=
  Element (q-1) (defining p hI e idx)

omit [DecidableEq L] in
theorem defining_irreducible (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (hL : Fintype.card L = q^2) (e : I →+* L) (idx : I ≃ Fin ((2^a)^2)) :
    Irreducible (X^(q-1)-C (defining p hI e idx)) :=
  kummer_irreducible p hL (coefficient_order e (chooseScalar_order p hI idx))

omit [DecidableEq L] in
theorem ambient_card (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (hL : Fintype.card L = q^2) (e : I →+* L) (idx : I ≃ Fin ((2^a)^2)) :
    Nat.card (Ambient p hI e idx) = q^(2*(q-1)) := by
  rw [Ambient,Element.card,Nat.card_eq_fintype_card,hL,← pow_mul]

/-- The vectors are the only large-field inputs. Neither an abstract
quotient nor any search in the large field enters this function. -/
def runVector (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (hL : Fintype.card L = q^2) (e : I →+* L)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (coeff : L ≃ Fin (q^2))
    (x y : Ambient p hI e idx) : Option ℕ :=
  let z := defining p hI e idx
  let _ : Fact (Irreducible (X^(q-1)-C z)) := ⟨defining_irreducible p hI hL e idx⟩
  run p hI hL e (Element.inclusion (q-1) z) (Element.root (q-1) z) enc idx coeff x y

variable [CharP I 2] [CharP L 2]

theorem runVector_correct (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (hL : Fintype.card L = q^2) (e : I →+* L)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (coeff : L ≃ Fin (q^2)) :
    let z := defining p hI e idx
    letI : Fact (Irreducible (X^(q-1)-C z)) := ⟨defining_irreducible p hI hL e idx⟩
    ∀ x y : Ambient p hI e idx, x ^ small s b = 1 → y ^ small s b = 1 →
      Correct x y (runVector p hI hL e enc idx coeff x y) := by
  intro z
  let _ : Fact (Irreducible (X^(q-1)-C z)) := ⟨defining_irreducible p hI hL e idx⟩
  have hn := ambient_card p hI hL e idx
  have : Finite (Ambient p hI e idx) := Nat.finite_of_card_ne_zero
    (hn.symm ▸ pow_ne_zero _ (by have := p.hq3; omega : q ≠ 0))
  let _ : Fintype (Ambient p hI e idx) := Fintype.ofFinite _
  have hK : Fintype.card (Ambient p hI e idx) = q^(2*(q-1)) :=
    Nat.card_eq_fintype_card.symm.trans hn
  exact run_correct p hI hL hK e (Element.inclusion (q-1) z)
    (Element.root (q-1) z) enc idx coeff (Element.root_pow (by have := p.hq3; omega) z)

theorem runVector_embedded (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (hL : Fintype.card L = q^2) (e : I →+* L)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (coeff : L ≃ Fin (q^2))
    {n : ℕ} (hn : n ∣ 4*a*b) {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (hE : Fintype.card E = 2^n) :
    let z := defining p hI e idx
    letI : Fact (Irreducible (X^(q-1)-C z)) := ⟨defining_irreducible p hI hL e idx⟩
    Nonempty (E →+* Ambient p hI e idx) ∧
    ∀ u : E →+* Ambient p hI e idx, ∀ x y : E, x ≠ 0 → y ≠ 0 →
      Correct x y (runVector p hI hL e enc idx coeff (u x) (u y)) := by
  intro z
  let _ : Fact (Irreducible (X^(q-1)-C z)) := ⟨defining_irreducible p hI hL e idx⟩
  have hv := ambient_card p hI hL e idx
  have : Finite (Ambient p hI e idx) := Nat.finite_of_card_ne_zero
    (hv.symm ▸ pow_ne_zero _ (by have := p.hq3; omega : q ≠ 0))
  let _ : Fintype (Ambient p hI e idx) := Fintype.ofFinite _
  have hK : Fintype.card (Ambient p hI e idx) = q^(2*(q-1)) :=
    Nat.card_eq_fintype_card.symm.trans hv
  refine ⟨exists_input_embedding p hn hE hK,fun u x y hx hy => ?_⟩
  exact (correct_map u x y _).mp (runVector_correct p hI hL e enc idx coeff _ _
    (input_period p hn hE u hx) (input_period p hn hE u hy))

end BinaryKummer.Family
