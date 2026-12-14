import BinaryKummer.FamilyCharacter
import BinaryKummer.FamilyModel
import BinaryLog.Search

/-!
# Choosing the defining data of the Kummer extension

The two enumeration orders are part of the small-field presentations.
The scalar and the point outside the base field are found by bounded
searches. The residue of `X` supplies the Kummer root.
-/

namespace BinaryKummer.Family

open BinaryLog Polynomial

variable {a s q b j N R : ℕ} {I L : Type*} [Field I] [Field L]
  [DecidableEq I] [DecidableEq L]

/-- Test the square by comparing its powers with one. -/
def scalarTest (q : ℕ) (x : I) : Bool :=
  decide (x ≠ 0 ∧ (x^2)^(q-1) = 1 ∧
    ∀ i : Fin (q-1), 0 < i.val → (x^2)^i.val ≠ 1)

theorem scalarTest_iff (p : Parameters a s q b j) (x : I) :
    scalarTest q x = true ↔ x ≠ 0 ∧ orderOf (x^2) = q-1 := by
  rw [scalarTest,decide_eq_true_eq,orderOf_eq_iff (show 0 < q-1 by have := p.hq3; omega)]
  exact ⟨fun h => ⟨h.1,h.2.1,fun i hi => h.2.2 ⟨i,hi⟩⟩,
    fun h => ⟨h.1,h.2.1,fun i => h.2.2 i.val i.isLt⟩⟩

def firstScalar (q : ℕ) (idx : I ≃ Fin N) : I :=
  ((Search.elements idx).find? (scalarTest q)).getD 0

def chooseOmega (q : ℕ) (coeff : L ≃ Fin R) : L :=
  ((Search.elements coeff).find? (fun x => decide (x^q ≠ x))).getD 0

variable [Fintype I] [Fintype L]

theorem firstScalar_spec (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (idx : I ≃ Fin N) :
    firstScalar q idx ≠ 0 ∧ orderOf ((firstScalar q idx)^2) = q-1 := by
  obtain ⟨c,_,hc⟩ := exists_scalar p hI
  have ht := (scalarTest_iff p (c:I)).mpr
    ⟨c.ne_zero, by rw [← Units.val_pow_eq_pow_val,orderOf_units,hc]⟩
  obtain ⟨x,hx,hpass⟩ := Search.first_valid idx (scalarTest q) ⟨(c:I),ht⟩
  rw [firstScalar,hx,Option.getD_some]
  exact (scalarTest_iff p x).mp hpass

/-- The chosen unit `c` with `c²` a generator of the order-`q-1` group. -/
def chooseScalar (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (idx : I ≃ Fin N) : Iˣ :=
  Units.mk0 (firstScalar q idx) (firstScalar_spec p hI idx).1

theorem chooseScalar_order (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (idx : I ≃ Fin N) : orderOf ((chooseScalar p hI idx)^2) = q-1 := by
  rw [← orderOf_units,Units.val_pow_eq_pow_val]
  exact (firstScalar_spec p hI idx).2

theorem chooseOmega_spec (p : Parameters a s q b j) (hL : Fintype.card L = q^2)
    (coeff : L ≃ Fin R) : chooseOmega q coeff ^ q ≠ chooseOmega q coeff := by
  obtain ⟨ω,hω⟩ := exists_omega p hL
  obtain ⟨x,hx,hpass⟩ := Search.first_valid coeff (fun x => decide (x^q ≠ x))
    ⟨ω,decide_eq_true hω⟩
  rw [chooseOmega,hx,Option.getD_some]
  exact of_decide_eq_true hpass

/-- All character data from the small field and a coprime modulus. -/
def chooseData (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (idx : I ≃ Fin N) {m : ℕ} (hm : m ∣ big q) (hc : m.Coprime (q^2-1)) :
    Global.Data m q (q-1) ((chooseScalar p hI idx)^2) (chooseScalar p hI idx) :=
  Global.buildData (Global.exists_data (by have := p.hq3; omega)
    (by have := p.hq3; omega) p.q_odd_sub hm hc hI _ _
    (chooseScalar_order p hI idx) rfl)

/-- The two searches and the polynomial quotient produce a valid pair. -/
theorem choose_pair (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (hL : Fintype.card L = q^2) (e : I →+* L) (idx : I ≃ Fin N) (coeff : L ≃ Fin R) :
    let c := chooseScalar p hI idx
    let z := e ((c^2 : Iˣ) : I)
    let P := X^(q-1) - C z
    letI : Fact (Irreducible P) := ⟨kummer_irreducible p hL
      (coefficient_order e (chooseScalar_order p hI idx))⟩
    Pair q (AdjoinRoot.root P) (AdjoinRoot.of P (chooseOmega q coeff)) :=
  quotient_pair p hL (coefficient_order e (chooseScalar_order p hI idx))
    (chooseOmega_spec p hL coeff)

end BinaryKummer.Family
