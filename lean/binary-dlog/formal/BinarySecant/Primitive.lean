import BinarySecant.Sample
import BinarySecant.Projected
import BinaryHermite.Square
import BinaryTwo.DirectPrimitive
import BinaryTwo.Bound

/-!
# Primitivity of the active scalar coordinates

The first multiplicity bound separates exponent ratios on the actual
sample positions. The affine form of one selected scalar per position
therefore certifies primitivity before solving. Comparison of any two
projected solutions then gives the same affine description for the
computed values.
-/

namespace BinarySecant.Sample

open BinaryHecke BinaryKummer BinaryHermite
open BinaryHermite.Family (positions)
open BinaryHermite.Square (remaining)

variable {q d s n a L : ℕ} {K E T Γ X I J U : Type*}
  [Field K] [AddCommGroup E] [DecidableEq E] [DecidableEq T]

theorem primitive_of_shift [CharP K 2] (sz : BinaryTwo.Size d s)
    {D : Elliptic.Data (s*s) d E K} {Ω : Finset K} {sample : K → E}
    {φ : D.twist → T} {index : J → T}
    (hbound : BinaryTwo.Divide.Bound d s Ω) (hΩ : ∀ z ∈ Ω, z^(s*s)=z)
    (hL : L ∣ (s*s)^d-1) (W : Projection K ((s*s)^d-1) L)
    (h : Good D Ω sample) (hc : Covered D φ index)
    (js : List J) (hj : ∀ j, j ∈ js) {v : T → ZMod L}
    (hs : ∃ a b : ZMod L, IsUnit a ∧ ∀ z ∈ Ω,
      v (φ (point D sample z)) = a * W.log (D.alpha+z)+b) :
    Presentation.Primitive (v ∘ index) := by
  apply BinaryTwo.DirectSeparation.scalar_primitive sz hbound hΩ
    (Samples.beta_period D) (Samples.beta_full D) hL W (readLinear D φ index js sample Ω)
  obtain ⟨u,b,hu,hv⟩ := read_shifted h hc js hj (w:=v ∘ index)
    ⟨1,isUnit_one,fun _ => (one_mul _).symm⟩ hs
  exact ⟨u,b,hu,fun i => hv i.val i.property⟩

variable [AddCommGroup T] [AddCommGroup Γ] [DecidableEq X] [DecidableEq J]

def observed (D : Elliptic.Data q d E K) (C : BinaryCircle.Data T Γ X I (ZMod L))
    (φ : D.twist → T) (index : J → T)
    (ts : List T) (gs : List Γ) (xs : List X) (is : List I) (js : List J)
    (sample : K → E) : K → ZMod L :=
  let w := Projected.solve C index ts gs xs is js
  read D φ index js sample w

variable [CharP K 2] [Fintype K] [DecidableEq K] [Field U] [Fintype U]
  {μ : Finset K} {A c : K} {mk : K → K → E}
  (sz : BinaryTwo.Size d s) (P : Square n a (s*s) d) (D : Elliptic.Data (s*s) d E K)
  (model : Anti.Ordinary D A c) (M : UnitsAt (s*s) μ)
  (hK : Fintype.card K=(s*s)^d) (hA : A^(s*s)=A) (hc : c^(s*s)=c)
  (hmk : Finish.Represents D A c mk) (ι : U →+* K) (labels : U ≃ Fin ((s*s)^2))

omit [DecidableEq E] in
theorem good (P : Square n a (s*s) d) (D : Elliptic.Data (s*s) d E K)
    (model : Anti.Ordinary D A c) (M : UnitsAt (s*s) μ)
    (hK : Fintype.card K=(s*s)^d) (hA : A^(s*s)=A) (hc : c^(s*s)=c)
    (hmk : Finish.Represents D A c mk) (ι : U →+* K) (labels : U ≃ Fin ((s*s)^2)) :
    Good D (positions (s*s) μ A c) (Samples.sample A c mk ι labels) := by
  intro z hz
  have hq := Mask.power (show ∃ i, s*s=2^i from ⟨_,P.q_power⟩)
  obtain ⟨hne,hπ,hx⟩ := Samples.sample_spec D model hq P.N_even M hK hA hc hmk ι labels z hz
  exact ⟨hne,hπ,hx,M.nz _ (Finset.mem_filter.mp hz).1⟩

variable [Fintype X] {C : BinaryCircle.Data T Γ X I (ZMod (remaining n (s*s)))}
  {φ : D.twist → T} {W : Projection K ((s*s)^d-1) (remaining n (s*s))}
  {v : T → ZMod (remaining n (s*s))} {p : X → ZMod (remaining n (s*s))}

include P model M hK hA hc hmk ι labels

omit [DecidableEq T] [DecidableEq X] in
theorem reference_shifted (hneg : ∀ x, φ (-x) = -φ x)
    (hv : Single C v p) (hrel : Bridge.Relative φ v (Bridge.target D W)) :
    ∃ u b : ZMod (remaining n (s*s)), IsUnit u ∧ ∀ z ∈ positions (s*s) μ A c,
      v (φ (point D (Samples.sample A c mk ι labels) z)) = u * W.log (D.alpha+z)+b := by
  have htwo : IsUnit (2 : ZMod (remaining n (s*s))) := by
    simpa only [Nat.cast_ofNat] using
      P.small_unit (by decide : 0 < 2) (by have := P.q_pos; omega)
  exact shifted (good P D model M hK hA hc hmk ι labels) htwo hneg hv hrel

include sz

omit [DecidableEq J] [DecidableEq X] in
theorem primitive (index : J → T) (js : List J) (hj : ∀ j, j ∈ js)
    (hneg : ∀ x, φ (-x) = -φ x) (hcover : Covered D φ index)
    (hv : Single C v p) (hrel : Bridge.Relative φ v (Bridge.target D W)) :
    Presentation.Primitive (v ∘ index) := by
  have hq := Mask.power (show ∃ i, s*s=2^i from ⟨_,P.q_power⟩)
  exact primitive_of_shift sz (BinaryTwo.Mask.bound sz M (Samples.eta_bit hq hA) hc)
    (fun z hz => M.fixed z (Finset.mem_filter.mp hz).1) P.full_order_dvd W
    (good P D model M hK hA hc hmk ι labels) hcover js hj
    (reference_shifted P D model M hK hA hc hmk ι labels hneg hv hrel)

variable [Fintype T] [Fintype J]

theorem solve_shifted (index : J → T)
    (ts : List T) (gs : List Γ) (xs : List X) (is : List I) (js : List J)
    (ht : ∀ t, t ∈ ts) (hg : ∀ t, t ∈ gs) (hx : ∀ x, x ∈ xs)
    (hi : ∀ i, i ∈ is) (hj : ∀ j, j ∈ js)
    (hneg : ∀ x, φ (-x) = -φ x) (hcover : Covered D φ index)
    (href : ∃ v p, Single C v p ∧ Bridge.Relative φ v (Bridge.target D W))
    (hcross : ∀ v p w r, Single C v p → Single C w r →
      OddPairing.Cross (v ∘ index) (w ∘ index)) :
    ∃ u b : ZMod (remaining n (s*s)), IsUnit u ∧ ∀ z ∈ positions (s*s) μ A c,
      observed D C φ index ts gs xs is js (Samples.sample A c mk ι labels) z =
        u * W.log (D.alpha+z)+b := by
  let _ : NeZero (remaining n (s*s)) := ⟨P.remaining_pos.ne'⟩
  obtain ⟨v,p,hv,hrel⟩ := href
  have hp := primitive sz P D model M hK hA hc hmk ι labels index js hj hneg hcover hv hrel
  exact read_shifted (good P D model M hK hA hc hmk ι labels) hcover js hj
    (Projected.solve_correct C index ts gs xs is js ht hg hx hi hj v p hv hp hcross)
    (reference_shifted P D model M hK hA hc hmk ι labels hneg hv hrel)

end BinarySecant.Sample
