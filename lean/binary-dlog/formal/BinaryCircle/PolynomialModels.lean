import BinaryCircle.PolynomialFields

/-!
# Binary power-basis presentations and their degrees

A displayed irreducible modulus determines the cardinality, since
evaluation identifies the abstract quotient with the represented field.
Every finite field of the required characteristic and size admits a
presentation of this form. This existence statement uses the primitive
element theorem, not the computation of an embedding.
-/

namespace BinaryCircle.InputEmbedding

open Polynomial BinaryTwo.Synthetic

variable {G : Type*} [Field G] {n : ℕ} [CharP G 2]

namespace Input

theorem card (D : Input n G) : Nat.card G = 2^(poly D.modulus).natDegree := by
  let _ := ZMod.algebra G 2
  let p := poly D.modulus
  let _ : Fact (Irreducible p) := ⟨D.irreducible⟩
  have hp : eval₂ (algebraMap (ZMod 2) G) D.gen p = 0 := by
    rw [← aeval_def]
    exact (value_eq _ _).symm.trans D.root
  let f := AdjoinRoot.lift _ _ hp
  have hs : Function.Surjective f := by
    intro x
    refine ⟨AdjoinRoot.mk p (poly (D.coeffs x)),?_⟩
    rw [show f = _ by rfl,AdjoinRoot.lift_mk,← aeval_def]
    exact D.reads x
  let E := Equiv.ofBijective f ⟨f.injective,hs⟩
  let B := AdjoinRoot.powerBasis D.irreducible.ne_zero
  let _ := B.finite
  rw [← Nat.card_congr E,Module.natCard_eq_pow_finrank (K:=ZMod 2),Nat.card_zmod]
  exact congrArg ((2:ℕ)^·) (B.finrank.trans (AdjoinRoot.powerBasis_dim _))

theorem card_iff (D : Input n G) : Nat.card G=2^n ↔ (poly D.modulus).natDegree=n := by
  rw [D.card]
  exact (Nat.pow_right_injective (a:=2) (by decide)).eq_iff

end Input

/-- Truncate a polynomial coefficient vector to a prescribed length. -/
noncomputable def vector (n : ℕ) (f : (ZMod 2)[X]) : List (ZMod 2) :=
  List.ofFn fun i : Fin n => f.coeff i

theorem vector_length (n : ℕ) (f : (ZMod 2)[X]) : (vector n f).length=n :=
  List.length_ofFn

theorem poly_vector {f : (ZMod 2)[X]} (hf : f.natDegree < n) :
    poly (vector n f) = f := by
  ext i
  rw [coeff_poly,vector,List.getElem?_ofFn]
  split
  · rfl
  next h => exact (coeff_eq_zero_of_natDegree_lt (hf.trans_le (by omega))).symm

theorem Input.exists_presentation (hG : Nat.card G=2^n) :
    ∃ D : Input n G, (poly D.modulus).natDegree=n := by
  let _ := ZMod.algebra G 2
  have : Finite G := Nat.finite_of_card_ne_zero (hG.symm ▸ (by positivity : (2:ℕ)^n ≠ 0))
  let _ := Fintype.ofFinite G
  let B := Field.powerBasisOfFiniteOfSeparable (ZMod 2) G
  have hd : B.dim=n := by
    rw [← B.finrank]
    exact Nat.pow_right_injective (a:=2) (by decide)
      ((FiniteField.pow_finrank_eq_card 2 G).trans (Nat.card_eq_fintype_card.symm.trans hG))
  let f := minpoly (ZMod 2) B.gen
  have hf : f.natDegree=n := B.natDegree_minpoly.trans hd
  have hm := poly_vector (hf.trans_lt (Nat.lt_succ_self n))
  choose a ha he using B.exists_eq_aeval
  refine ⟨{ gen := B.gen
            modulus := vector (n+1) f
            coeffs := fun y => vector n (a y)
            monic := hm.symm ▸ minpoly.monic B.isIntegral_gen
            irreducible := hm.symm ▸ minpoly.irreducible B.isIntegral_gen
            root := ?_
            repr := ?_
            length := (vector_length _ _).le
            width := fun _ => (vector_length _ _).le },?_⟩
  · rw [value_eq,hm]
    exact minpoly.aeval _ _
  · intro y
    rw [value_eq,poly_vector ((ha y).trans_eq hd)]
    exact (he y).symm
  · exact (congrArg natDegree hm).trans hf

end BinaryCircle.InputEmbedding
