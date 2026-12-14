import BinaryCircle.RabinModulus
import BinaryCircle.MarkedPolynomial

/-!
# Constructing the degree-d extension from a rational marked point

The parameter is chosen in the given enumeration of the base field.
A geometric Lang point witnesses that the search succeeds. Evaluation,
the gcd test, and the resulting field arithmetic all use coefficient
lists over the base field.
-/

namespace BinaryCircle.MarkedConstruction

open BinaryHecke BinaryTwo.Synthetic Polynomial BinaryLog.Search

variable {k : Type*} [Field k] [DecidableEq k] [Fintype k]
  {q d H n : ℕ} (enc : k ≃ Fin q) (b : CurveSearch.Rational k d H)

def parameter (n : ℕ) : k :=
  ((elements enc).find? fun t =>
    Rabin.check q.log2 (MarkedPolynomial.coefficients b n t)).getD 0

def coefficients (n : ℕ) : List k :=
  MarkedPolynomial.coefficients b n (parameter enc b n)

theorem monic (hd : 2 < d) (he : d=2*n) : (poly (coefficients enc b n)).Monic :=
  (MarkedPolynomial.monic b hd he _).monic

theorem degree (hd : 2 < d) (he : d=2*n) : (poly (coefficients enc b n)).natDegree = d :=
  (MarkedPolynomial.monic b hd he _).natDegree_eq

theorem length (hd : 2 < d) (he : d=2*n) : (coefficients enc b n).length = d+1 :=
  MarkedPolynomial.length b hd he _

variable [CharP k 2]

include enc in
omit [DecidableEq k] in
theorem card_power : Nat.card k = 2 ^ q.log2 := by
  let _ := ZMod.algebra k 2
  have h := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  have hp := (FiniteField.pow_finrank_eq_card 2 k).trans h
  rw [Nat.card_eq_fintype_card,h,← hp,Nat.log2_two_pow]

theorem found (hd : 2 < d) (he : d=2*n) :
    (elements enc).find? (fun t => Rabin.check q.log2 (MarkedPolynomial.coefficients b n t)) =
      some (parameter enc b n) := by
  obtain ⟨t,ht⟩ := MarkedPolynomial.exists_irreducible b hd he
  obtain ⟨u,hu,_⟩ := first_valid enc
    (fun t => Rabin.check q.log2 (MarkedPolynomial.coefficients b n t))
    ⟨t,(Rabin.check_iff (card_power enc) _).mpr ht⟩
  rw [parameter,hu]
  rfl

theorem irreducible (hd : 2 < d) (he : d=2*n) :
    Irreducible (poly (coefficients enc b n)) := by
  have hp := List.find?_some (found enc b hd he)
  exact (Rabin.check_iff (card_power enc) _).mp hp

/-- The extension modulus obtained by trying at most q parameters. -/
def modulus (hd : 2 < d) (he : d=2*n) : Rabin.Modulus k d where
  cs := coefficients enc b n
  monic := monic enc b hd he
  irreducible := irreducible enc b hd he
  degree := degree enc b hd he
  length := length enc b hd he

theorem card (hd : 2 < d) (he : d=2*n) :
    Fintype.card (modulus enc b hd he).Extension = q^d := by
  rw [Rabin.Modulus.card,Fintype.card_congr enc,Fintype.card_fin]

theorem marked_root (hd : 2 < d) (he : d=2*n) :
    aeval (modulus enc b hd he).gen
      (FibrePolynomial.fibre (PairedSum.abscissa b.Q n) b.c (parameter enc b n)) = 0 := by
  rw [← MarkedPolynomial.spec]
  exact (modulus enc b hd he).root

end BinaryCircle.MarkedConstruction
