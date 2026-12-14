import BinaryCircle.Fields
import BinaryTwo.RootLists

/-!
# Embedding a polynomially represented input field

A binary polynomial presentation gives a generator, its monic irreducible
polynomial and the coefficients of each input element. Split that
polynomial by binary traces in the ambient field and choose its first
root. Evaluation at this root is an embedding. The existence of some
abstract map is used only to prove that the root list is nonempty.
Neither of the large fields needs a computational enumeration.
-/

namespace BinaryCircle.InputEmbedding

open Polynomial BinaryTwo BinaryTwo.Synthetic
open BinaryHecke.BinaryRoots (Coordinates)

variable {G K : Type*} [Field G] [Field K] {n m : ℕ}

/-- Binary coefficients in the target representation. -/
def bit (u : ZMod 2) : K := if u=0 then 0 else 1

/-- Horner evaluation of a binary coefficient list in ascending order. -/
def value (x : K) (cs : List (ZMod 2)) : K := (divide x (cs.map bit)).1

theorem map_value (f : G →+* K) (x : G) (cs : List (ZMod 2)) :
    f (value x cs) = value (f x) cs := by
  induction cs with
  | nil => simp [value,divide]
  | cons c cs ih =>
    change f (bit c+x*value x cs) = bit c+f x*value (f x) cs
    rw [map_add,map_mul,ih]
    simp [bit,apply_ite f]

section Algebra
variable [Algebra (ZMod 2) K]

theorem bit_eq (u : ZMod 2) : (bit u : K) = algebraMap (ZMod 2) K u := by
  rcases (show ∀ x : ZMod 2, x=0 ∨ x=1 by decide) u with rfl|rfl <;> simp [bit]

theorem poly_bits (cs : List (ZMod 2)) :
    poly (cs.map bit : List K) = (poly cs).map (algebraMap (ZMod 2) K) := by
  induction cs with
  | nil => simp [poly]
  | cons c cs ih => simp only [List.map_cons,poly,ih,bit_eq,Polynomial.map_add,
      Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X]

theorem value_eq (x : K) (cs : List (ZMod 2)) : value x cs = aeval x (poly cs) := by
  rw [value,← remainder,poly_bits,eval_map,aeval_def]

end Algebra

/-- The coordinate routine can read the given polynomial basis
representation. It need not tabulate all elements of G. -/
structure Input (n : ℕ) (G : Type*) [Field G] where
  gen : G
  modulus : List (ZMod 2)
  coeffs : G → List (ZMod 2)
  monic : (poly modulus).Monic
  irreducible : Irreducible (poly modulus)
  root : value gen modulus = 0
  repr : ∀ x, value gen (coeffs x) = x
  length : modulus.length ≤ n+1
  width : ∀ x, (coeffs x).length ≤ n

namespace Input

variable (D : Input n G)

section Lift
variable [Algebra (ZMod 2) G] [Algebra (ZMod 2) K]

theorem minimal : poly D.modulus = minpoly (ZMod 2) D.gen :=
  minpoly.eq_of_irreducible_of_monic D.irreducible ((value_eq _ _).symm.trans D.root) D.monic

theorem reads (x : G) : aeval D.gen (poly (D.coeffs x)) = x :=
  (value_eq _ _).symm.trans (D.repr x)

/-- Every binary polynomial identity at the input generator still holds
at any root of its defining polynomial in K. -/
theorem transfer {z : K} (hz : value z D.modulus=0) {f g : (ZMod 2)[X]}
    (h : aeval D.gen f = aeval D.gen g) : aeval z f = aeval z g := by
  have hd := minpoly.dvd (ZMod 2) D.gen (p:=f-g) (by rw [map_sub,h,sub_self])
  rw [← D.minimal] at hd
  obtain ⟨a,ha⟩ := hd
  exact sub_eq_zero.mp (by rw [← map_sub,ha,map_mul,← value_eq,hz,zero_mul])

end Lift

variable [CharP G 2] [CharP K 2]

/-- The selected root and the coordinate routine suffice to evaluate
the embedding. The ring laws do not require a preexisting embedding. -/
def atRoot (z : K) (hz : value z D.modulus=0) : G →+* K := by
  let _ := ZMod.algebra G 2
  let _ := ZMod.algebra K 2
  refine { toFun := fun x => value z (D.coeffs x)
           map_one' := ?_
           map_mul' := ?_
           map_zero' := ?_
           map_add' := ?_ }
  · rw [value_eq]
    exact (D.transfer hz (g:=1) (by rw [D.reads,map_one])).trans (map_one _)
  · intro x y
    simp only [value_eq]
    rw [← map_mul]
    apply D.transfer hz
    rw [map_mul,D.reads,D.reads,D.reads]
  · rw [value_eq]
    exact (D.transfer hz (g:=0) (by rw [D.reads,map_zero])).trans (map_zero _)
  · intro x y
    simp only [value_eq]
    rw [← map_add]
    apply D.transfer hz
    rw [map_add,D.reads,D.reads,D.reads]

theorem atRoot_gen (z : K) (hz : value z D.modulus=0) : D.atRoot z hz D.gen = z := by
  let _ := ZMod.algebra G 2
  let _ := ZMod.algebra K 2
  change value z (D.coeffs D.gen) = z
  rw [value_eq]
  exact (D.transfer hz (g:=X) (by rw [D.reads,aeval_X])).trans (aeval_X _)

variable [DecidableEq K]

def roots (b : Coordinates K m) : List K := RootLists.roots b (D.modulus.map bit)

def first (b : Coordinates K m) : K := (D.roots b).head?.getD 0

omit [CharP G 2] in
theorem mem_roots (b : Coordinates K m) (hK : Nat.card K=2^m) (z : K) :
    z ∈ D.roots b ↔ value z D.modulus = 0 := by
  let _ := ZMod.algebra K 2
  have : Finite K := Nat.finite_of_card_ne_zero (hK.symm ▸ (by positivity : (2:ℕ)^m ≠ 0))
  let _ := Fintype.ofFinite K
  have hf : poly (D.modulus.map bit : List K) ≠ 0 := by
    rw [poly_bits,Ne,Polynomial.map_eq_zero]
    exact D.irreducible.ne_zero
  rw [roots,RootLists.mem_roots b (Nat.card_eq_fintype_card.symm.trans hK) hf,
    remainder,value]

theorem first_spec (b : Coordinates K m) (hm : n ∣ m) (hG : Nat.card G=2^n)
    (hK : Nat.card K=2^m) : value (D.first b) D.modulus = 0 := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG.symm ▸ (by positivity : (2:ℕ)^n ≠ 0))
  have : Finite K := Nat.finite_of_card_ne_zero (hK.symm ▸ (by positivity : (2:ℕ)^m ≠ 0))
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite K
  obtain ⟨f⟩ := BinaryKummer.Family.binary_embedding hm
    (Nat.card_eq_fintype_card.symm.trans hG) (Nat.card_eq_fintype_card.symm.trans hK)
  have he : f D.gen ∈ D.roots b := (D.mem_roots b hK _).mpr (by rw [← map_value,D.root,map_zero])
  apply (D.mem_roots b hK _).mp
  unfold first
  cases h : D.roots b with
  | nil => simp [h] at he
  | cons x xs => exact List.mem_cons_self ..

/-- The splitter runs once, before the homomorphism is returned. -/
def inject (b : Coordinates K m) (hm : n ∣ m) (hG : Nat.card G=2^n)
    (hK : Nat.card K=2^m) : G →+* K :=
  let z := D.first b
  D.atRoot z (D.first_spec b hm hG hK)

theorem inject_apply (b : Coordinates K m) (hm : n ∣ m) (hG : Nat.card G=2^n)
    (hK : Nat.card K=2^m) (x : G) :
    D.inject b hm hG hK x = value (D.first b) (D.coeffs x) := rfl


omit [CharP G 2] in
theorem degree_le : (poly D.modulus).natDegree ≤ n := by
  by_contra! h
  have hu : D.modulus.length ≤ (poly D.modulus).natDegree := D.length.trans h
  have he := D.monic.coeff_natDegree
  rw [coeff_poly,List.getElem?_eq_none hu,Option.getD_none] at he
  exact zero_ne_one he

omit [CharP G 2] in
theorem root_bounds (b : Coordinates K m) :
    (D.roots b).length ≤ n ∧
    (RootLists.split m b.pairs (D.modulus.map bit)).2 ≤ m*n := by
  let _ := ZMod.algebra K 2
  have hd : (poly (D.modulus.map bit : List K)).natDegree ≤ n := by
    rw [poly_bits,Polynomial.natDegree_map]
    exact D.degree_le
  have h := RootLists.bounds b (D.modulus.map bit)
  exact ⟨h.1.trans hd,h.2.trans (Nat.mul_le_mul_left _ hd)⟩

end Input

/-- A spanning list suffices to compute the dual coordinates. Only
the correctness proof uses finiteness of the large field. -/
def coordinates [CharP K 2] [DecidableEq K] (hK : Nat.card K=2^m)
    (b : Fin m → K) (hb : BinaryHecke.BinaryRoots.Spans b) : Coordinates K m where
  pairs := let w := BinaryHecke.BinaryRoots.weights b; List.ofFn fun i => (b i,w i)
  length := List.length_ofFn
  reconstruct z := by
    have : Finite K := Nat.finite_of_card_ne_zero (hK.symm ▸ (by positivity : (2:ℕ)^m ≠ 0))
    let _ := Fintype.ofFinite K
    exact (BinaryHecke.BinaryRoots.fromSpanning
      (Nat.card_eq_fintype_card.symm.trans hK) b hb).reconstruct z

end BinaryCircle.InputEmbedding

namespace BinaryCircle.Fields

open BinaryTwo.Parameters (q q_pow q_log2)
open BinaryHecke.BinaryRoots (Coordinates Spans)
open BinaryCircle.InputEmbedding (Input coordinates)

variable {n : ℕ} {G : Type*} [Field G] [CharP G 2]
  {F J K : Type} [Field F] [Field J] [Field K]
  [Fintype F] [Fintype J] [CharP F 2] [CharP J 2] [CharP K 2]
  [DecidableEq F] [DecidableEq J] [DecidableEq K]

omit [Field K] [CharP K 2] [DecidableEq K] in
private theorem binary_card (hK : Nat.card K = (q (2*n))^(2*n)) :
    Nat.card K = 2^((q (2*n)).log2*(2*n)) := by
  rw [q_log2,pow_mul,← q_pow,hK]

/-- The model input supplies arithmetic in the three fields and the
two small-field maps. The input-field embedding is computed by splitting
the given defining polynomial in the ambient field. -/
def fromInput (D : Input n G) (hG : Nat.card G=2^n)
    (enc : F ≃ Fin (q (2*n))) (labels : J ≃ Fin ((q (2*n))^2))
    (e : F →+* J) (ι : J →+* K) (hK : Nat.card K=(q (2*n))^(2*n))
    (b : Coordinates K ((q (2*n)).log2*(2*n))) : Fields n G := by
  let _ : Algebra F J := e.toAlgebra
  let _ : Algebra J K := ι.toAlgebra
  let _ : Algebra F K := (ι.comp e).toAlgebra
  let _ : IsScalarTower F J K := IsScalarTower.of_algebraMap_eq' rfl
  exact { base := F
          quadratic := J
          ambient := K
          enc := enc
          labels := labels
          inject := D.inject b ((dvd_mul_left n 2).trans (dvd_mul_left _ _)) hG (binary_card hK)
          card := hK
          basis := b }

/-- An ordinary binary spanning list replaces the precomputed dual
coordinates as well. -/
def fromSpanning (D : Input n G) (hG : Nat.card G=2^n)
    (enc : F ≃ Fin (q (2*n))) (labels : J ≃ Fin ((q (2*n))^2))
    (e : F →+* J) (ι : J →+* K) (hK : Nat.card K=(q (2*n))^(2*n))
    (b : Fin ((q (2*n)).log2*(2*n)) → K) (hb : Spans b) : Fields n G :=
  fromInput D hG enc labels e ι hK (coordinates (binary_card hK) b hb)

end BinaryCircle.Fields
