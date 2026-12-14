import BinarySecant.Primitive
import BinarySecant.ShiftedCost

/-!
# A relative logarithm table from one family of circle equations

The projected solve returns scalar samples with a common additive offset.
One call to power recovery computes the offset. A trivial target ring
returns the zero table immediately. The list implementation caches each
observation and takes the first sample as origin.
-/

namespace BinarySecant.Sample

open BinaryHecke BinaryKummer BinaryHermite
open BinaryHermite.Family (positions)
open BinaryHermite.Square (remaining)

variable {q d s n a L : ℕ} {K E T Γ X I J U : Type*}
  [Field K] [AddCommGroup E] [DecidableEq E] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup Γ] [DecidableEq X] [DecidableEq J]

def solve (D : Elliptic.Data q d E K) (C : BinaryCircle.Data T Γ X I (ZMod L))
    (φ : D.twist → T) (index : J → T)
    (ts : List T) (gs : List Γ) (xs : List X) (is : List I) (js : List J)
    (sample : K → E) (recover : (K → K) → ℕ) (z₀ : K) : K → ZMod L :=
  if L=1 then 0 else Shifted.normalize D.alpha recover (q^d-1) z₀
    (observed D C φ index ts gs xs is js sample)

variable [DecidableEq K]

def solveList (D : Elliptic.Data q d E K) (C : BinaryCircle.Data T Γ X I (ZMod L))
    (φ : D.twist → T) (index : J → T)
    (ts : List T) (gs : List Γ) (xs : List X) (is : List I) (js : List J)
    (sample : K → E) (recover : (K → K) → ℕ) (zs : List K) : K → ZMod L :=
  if L=1 then 0 else ShiftedCost.normalizeList D.alpha recover (q^d-1) zs
    (observed D C φ index ts gs xs is js sample)

theorem large_period (P : Square n a q d) : 1 < q^d-1 := by
  have := P.q_large
  have := Nat.le_self_pow P.N_pos.ne' q
  omega

variable [CharP K 2] [Fintype K] [Field U] [Fintype U]
  [Fintype X] [Fintype T] [Fintype J]
  {μ : Finset K} {A c : K} {mk : K → K → E}
  (sz : BinaryTwo.Size d s) (P : Square n a (s*s) d) (D : Elliptic.Data (s*s) d E K)
  (model : Anti.Ordinary D A c) (M : UnitsAt (s*s) μ)
  (hK : Fintype.card K=(s*s)^d) (hA : A^(s*s)=A) (hc : c^(s*s)=c)
  (hmk : Finish.Represents D A c mk) (ι : U →+* K) (labels : U ≃ Fin ((s*s)^2))
  {C : BinaryCircle.Data T Γ X I (ZMod (remaining n (s*s)))}
  {φ : D.twist → T} (W : Projection K ((s*s)^d-1) (remaining n (s*s)))
  (index : J → T)
  (ts : List T) (gs : List Γ) (xs : List X) (is : List I) (js : List J)
  (ht : ∀ t, t ∈ ts) (hg : ∀ t, t ∈ gs) (hx : ∀ x, x ∈ xs)
  (hi : ∀ i, i ∈ is) (hj : ∀ j, j ∈ js)
  (hneg : ∀ x, φ (-x) = -φ x) (hcover : Covered D φ index)
  (href : 1 < remaining n (s*s) → ∃ v p, Single C v p ∧ Bridge.Relative φ v (Bridge.target D W))
  (hcross : 1 < remaining n (s*s) → ∀ v p w r, Single C v p → Single C w r →
    OddPairing.Cross (v ∘ index) (w ∘ index))
  {recover : (K → K) → ℕ}
  (hrec : Normalize.RecoverSpec (positions (s*s) μ A c) D.alpha⁻¹ ((s*s)^d-1) recover)

include sz P model M hK hA hc hmk ι labels ht hg hx hi hj hneg hcover href hcross hrec

theorem solve_relative {z₀ : K} (hz₀ : z₀ ∈ positions (s*s) μ A c) :
    ∃ u : ZMod (remaining n (s*s)), IsUnit u ∧ ∀ z ∈ positions (s*s) μ A c,
      solve D C φ index ts gs xs is js (Samples.sample A c mk ι labels) recover z₀ z =
        u * W.log (D.alpha+z) := by
  by_cases he : remaining n (s*s)=1
  · have : Subsingleton (ZMod (remaining n (s*s))) := by rw [he]; infer_instance
    exact ⟨1,isUnit_one,fun _ _ => Subsingleton.elim _ _⟩
  have hl : 1 < remaining n (s*s) := by have := P.remaining_pos; omega
  obtain ⟨u,b,hu,hv⟩ := solve_shifted sz P D model M hK hA hc hmk ι labels index
    ts gs xs is js ht hg hx hi hj hneg hcover (href hl) (hcross hl)
  refine ⟨u,hu,?_⟩
  rw [solve,if_neg he]
  exact Shifted.normalize_eq W P.full_order_pos P.full_order_dvd hrec
    (Samples.alpha_ne D P.q_pos) (Family.shift_ne D M A c) hz₀ hv

theorem solveList_relative {zs : List K}
    (hzs : ∀ z, z ∈ zs ↔ z ∈ positions (s*s) μ A c) :
    ∃ u : ZMod (remaining n (s*s)), IsUnit u ∧ ∀ z ∈ positions (s*s) μ A c,
      solveList D C φ index ts gs xs is js (Samples.sample A c mk ι labels) recover zs z =
        u * W.log (D.alpha+z) := by
  by_cases he : remaining n (s*s)=1
  · have : Subsingleton (ZMod (remaining n (s*s))) := by rw [he]; infer_instance
    exact ⟨1,isUnit_one,fun _ _ => Subsingleton.elim _ _⟩
  have hl : 1 < remaining n (s*s) := by have := P.remaining_pos; omega
  obtain ⟨u,b,hu,hv⟩ := solve_shifted sz P D model M hK hA hc hmk ι labels index
    ts gs xs is js ht hg hx hi hj hneg hcover (href hl) (hcross hl)
  refine ⟨u,hu,?_⟩
  rw [solveList,if_neg he]
  exact ShiftedCost.normalizeList_eq W (large_period P) P.full_order_dvd hrec
    (Samples.alpha_ne D P.q_pos) (Family.shift_ne D M A c) hzs hv

end BinarySecant.Sample
