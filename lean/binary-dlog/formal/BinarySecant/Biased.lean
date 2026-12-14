import BinarySecant.Primitive

/-!
# Samples for the ratio decoder

The ratio decoder subtracts one sample twice, once on each side of its
pairing. It can therefore take the projected entries with their common
additive constant. When the retained modulus is one, the whole linear
solve is skipped.
-/

namespace BinarySecant.Sample

open BinaryHecke BinaryKummer BinaryHermite
open BinaryHermite.Family (units units_spec positions)
open BinaryHermite.Square (remaining)

variable {d s n a L : ℕ} {K E T Γ X I J Base U : Type*}
  [Field K] [DecidableEq K] [AddCommGroup E] [Field Base] [DecidableEq Base] [Field U]

section Data

variable [DecidableEq E] [AddCommGroup T] [DecidableEq T] [AddCommGroup Γ]
  [DecidableEq X] [DecidableEq J]

def withBias {q : ℕ} (D : Elliptic.Data q d E K)
    (C : BinaryCircle.Data T Γ X I (ZMod L)) (φ : D.twist → T) (index : J → T)
    (ts : List T) (gs : List Γ) (xs : List X) (is : List I) (js : List J)
    (A c : K) (mk : K → K → E) (ι : U →+* K)
    (labels : U ≃ Fin (q^2)) : K → ZMod L :=
  if L=1 then 0 else observed D C φ index ts gs xs is js (Samples.sample A c mk ι labels)

end Data

variable [CharP K 2] {A c : K} {mk : K → K → E}

variable [Fintype K] [Fintype U] [Fintype X] [Fintype T] [Fintype J] [DecidableEq E]
  [AddCommGroup T] [DecidableEq T] [AddCommGroup Γ] [DecidableEq X] [DecidableEq J]

theorem withBias_shifted (sz : BinaryTwo.Size d s) (P : Square n a (s*s) d)
    (D : Elliptic.Data (s*s) d E K) (model : Anti.Ordinary D A c)
    (hK : Fintype.card K=(s*s)^d) (hA : A^(s*s)=A) (hc : c^(s*s)=c)
    (hmk : Finish.Represents D A c mk) (e : Base →+* K) (ι : U →+* K)
    (idx : Base ≃ Fin (s*s)) (labels : U ≃ Fin ((s*s)^2))
    {C : BinaryCircle.Data T Γ X I (ZMod (remaining n (s*s)))}
    {φ : D.twist → T} (W : Projection K ((s*s)^d-1) (remaining n (s*s)))
    (index : J → T)
    (ts : List T) (gs : List Γ) (xs : List X) (is : List I) (js : List J)
    (ht : ∀ t, t ∈ ts) (hg : ∀ t, t ∈ gs) (hx : ∀ x, x ∈ xs)
    (hi : ∀ i, i ∈ is) (hj : ∀ j, j ∈ js)
    (hneg : ∀ x, φ (-x) = -φ x) (hcover : Covered D φ index)
    (href : 1 < remaining n (s*s) → ∃ v p, Single C v p ∧ Bridge.Relative φ v (Bridge.target D W))
    (hcross : 1 < remaining n (s*s) → ∀ v p w r, Single C v p → Single C w r →
      OddPairing.Cross (v ∘ index) (w ∘ index)) :
    ∃ u b : ZMod (remaining n (s*s)), IsUnit u ∧ ∀ z ∈ positions (s*s) (units e idx) A c,
      withBias D C φ index ts gs xs is js A c mk ι labels z = u * W.log (D.alpha+z)+b := by
  by_cases he : remaining n (s*s)=1
  · have : Subsingleton (ZMod (remaining n (s*s))) := by rw [he]; infer_instance
    exact ⟨1,0,isUnit_one,fun _ _ => Subsingleton.elim _ _⟩
  have hl : 1 < remaining n (s*s) := by have := P.remaining_pos; omega
  rw [withBias,if_neg he]
  exact solve_shifted sz P D model (units_spec e idx) hK hA hc hmk ι labels index
    ts gs xs is js ht hg hx hi hj hneg hcover (href hl) (hcross hl)

end BinarySecant.Sample
