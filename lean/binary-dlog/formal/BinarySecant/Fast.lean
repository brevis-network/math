import BinarySecant.Solve
import BinaryTwo.FastDirect

/-!
# Projected scalar samples with explicit two-interpolation recovery

The small-field labelling fixes the sample list, and the quadratic
labelling supplies the affine ordinates. The first sample anchors a
single call to the direct decoder to remove the common additive bias.
-/

namespace BinarySecant.Sample

open BinaryHecke BinaryKummer BinaryHermite
open BinaryHermite.Family (units units_spec points points_iff positions)
open BinaryHermite.Square (remaining)

variable {d s n a L : ℕ} {K E T Γ X I J Base U : Type*}
  [Field K] [DecidableEq K] [AddCommGroup E] [Field Base] [DecidableEq Base] [Field U]

section Data

variable [DecidableEq E] [AddCommGroup T] [DecidableEq T] [AddCommGroup Γ]
  [DecidableEq X] [DecidableEq J]

def solveFast (s : ℕ) (D : Elliptic.Data (s*s) d E K)
    (C : BinaryCircle.Data T Γ X I (ZMod L)) (φ : D.twist → T) (index : J → T)
    (ts : List T) (gs : List Γ) (xs : List X) (is : List I) (js : List J)
    (A c : K) (mk : K → K → E) (e : Base →+* K) (ι : U →+* K)
    (idx : Base ≃ Fin (s*s)) (labels : U ≃ Fin ((s*s)^2)) : K → ZMod L :=
  let zs := points e idx A c
  let recover := BinaryTwo.Fast.direct d s zs D.alpha⁻¹
  solveList D C φ index ts gs xs is js (Samples.sample A c mk ι labels) recover zs

end Data

variable [CharP K 2] {A c : K} {mk : K → K → E}

theorem fast_spec (sz : BinaryTwo.Size d s) (P : Square n a (s*s) d)
    (D : Elliptic.Data (s*s) d E K) (hA : A^(s*s)=A) (hc : c^(s*s)=c)
    (e : Base →+* K) (idx : Base ≃ Fin (s*s)) :
    Normalize.RecoverSpec (positions (s*s) (units e idx) A c) D.alpha⁻¹ ((s*s)^d-1)
      (BinaryTwo.Fast.direct d s (points e idx A c) D.alpha⁻¹) :=
  BinaryTwo.Fast.direct_correct sz (units_spec e idx)
    (Samples.eta_bit (Mask.power ⟨_,P.q_power⟩) hA) hc
    (Samples.beta_period D) (Samples.beta_full D) (points_iff e idx A c)

theorem anchor_mem (sz : BinaryTwo.Size d s) (P : Square n a (s*s) d)
    (D : Elliptic.Data (s*s) d E K) (hA : A^(s*s)=A) (hc : c^(s*s)=c)
    (e : Base →+* K) (idx : Base ≃ Fin (s*s)) :
    (points e idx A c).head?.getD 0 ∈ positions (s*s) (units e idx) A c :=
  ShiftedCost.anchor_mem (large_period P) (fast_spec sz P D hA hc e idx)
    (points_iff e idx A c)

variable [Fintype K] [Fintype U] [Fintype X] [Fintype T] [Fintype J] [DecidableEq E]
  [AddCommGroup T] [DecidableEq T] [AddCommGroup Γ] [DecidableEq X] [DecidableEq J]

theorem solveFast_relative (sz : BinaryTwo.Size d s) (P : Square n a (s*s) d)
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
    ∃ u : ZMod (remaining n (s*s)), IsUnit u ∧ ∀ z ∈ positions (s*s) (units e idx) A c,
      solveFast s D C φ index ts gs xs is js A c mk e ι idx labels z = u * W.log (D.alpha+z) :=
  solveList_relative sz P D model (units_spec e idx) hK hA hc hmk ι labels W index
    ts gs xs is js ht hg hx hi hj hneg hcover href hcross
    (fast_spec sz P D hA hc e idx) (points_iff e idx A c)

end BinarySecant.Sample
