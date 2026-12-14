import BinaryPT.ListBasic
import BinaryCircle.RabinModulus

/-!
# Coefficient encodings for polynomial-basis extensions

The code of a vector is the list of all its coordinates in increasing
order, including trailing zeros. The modulus is a parameter of the type.
No polynomial data or field tables are added to the code.
-/

namespace BinaryPT

open BinaryCircle.VectorField

section

variable {k : Type} [Pack k] {cs : List k} {d : ℕ}

instance : Pack (E cs d) := ⟨fun x => encode (List.ofFn x.coeffs)⟩

@[simp] theorem encode_vector (x : E cs d) :
    encode x = encode (List.ofFn x.coeffs) := rfl

instance [FaithfulPack k] : FaithfulPack (E cs d) where
  inj := by
    intro x y h
    have he : List.ofFn x.coeffs = List.ofFn y.coeffs := encode_injective h
    exact E.ext (congrFun (List.ofFn_injective he))

end

variable {I : Type} {X : I → Tree} {k : I → Type} [∀ i, Pack (k i)]
  {d : I → ℕ} {cs : ∀ i, List (k i)} {x : ∀ i, E (cs i) (d i)}

theorem Bounded.vector (hk : Bounded X k) (hs : Small X d) :
    Bounded X (fun i => E (cs i) (d i)) := by
  obtain ⟨a, ha⟩ := hk.list hs
  exact ⟨a, fun i v => ha i ⟨List.ofFn v.coeffs, by simp⟩⟩

theorem P.vectorCoeffs (hx : P X x) :
    P X (fun i => List.ofFn (x i).coeffs) := hx

theorem P.of_vectorCoeffs (hx : P X (fun i => List.ofFn (x i).coeffs)) :
    P X x := hx

theorem P.vectorCoeff {j : ∀ i, Fin (d i)} (hx : P X x) (hj : P X j) :
    P X (fun i => (x i).coeffs (j i)) := by
  have hlt : ∀ i, (j i).val < (List.ofFn (x i).coeffs).length := fun i => by
    rw [List.length_ofFn]
    exact (j i).isLt
  exact (hx.vectorCoeffs.getElem hj.finVal hlt).congr fun i => by simp

theorem P.vectorCoeffFn (hx : P X x) : PF X (fun i => (x i).coeffs) :=
  fun {_ _ _} h {_} hj => (hx.pull h).vectorCoeff hj

end BinaryPT
