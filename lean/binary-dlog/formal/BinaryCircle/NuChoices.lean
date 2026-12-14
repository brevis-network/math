import BinaryCircle.NuImages
import BinaryCircle.ChoicePlan

/-!
# Point choices for the finite computation

The finite lists, the distinguished image, the image of all rational
points and the scalar map are computed from the two supplied field
enumerations and the embedding of the quadratic field. The comparison
with the geometric group is then proved separately.
-/

namespace BinaryCircle.NuImages

open BinaryHecke BinaryHecke.Model BinaryCircle.Nu

variable {k K J : Type} [Field k] [Field K] [Field J] [Algebra k K] [Algebra k J]
  [DecidableEq K] [DecidableEq J] [CharP k 2] [CharP J 2] [Fintype k] [Fintype J]
  {A C C₁ : k} {q d : ℕ}
  (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
  (D₀ : Elliptic.Data q d (Point K A C) K) (hc : C ≠ 0) (hc₁ : C₁ ≠ 0)
  (hk : Fintype.card k=q) (hJ : Fintype.card J=q^2)

def choices : PointChoices (T (π J A C₁)) (Point J A C₁) where
  geometry := NuLabels.geometry A hc₁ hk hJ
  marked := marked enc ι D₀ hc₁
  images := images enc ι D₀ hc₁ base hc
  scalar := NuLabels.scalar enc A hc₁ hk
  quadratic := NuLabels.quadratic enc A hc₁

theorem scalar_cover (t : T (π J A C₁)) :
    t ∈ (choices base enc ι D₀ hc hc₁ hk hJ).scalar :=
  NuLabels.scalar_mem enc hc₁ hk t

theorem quadratic_cover (z : Point J A C₁) :
    z ∈ (choices base enc ι D₀ hc hc₁ hk hJ).quadratic :=
  NuLabels.quadratic_mem enc hc₁ z

variable (label : Bool → Point J A C₁ → Option J)
  (pair : T (π J A C₁) → Fin (q+1) → Point J A C₁ × Point J A C₁)
  (mult : Bool → T (π J A C₁) → Fin (q+1) → Fin (q+1) → Option J → ℕ)

def withRows : ChoicePlan D₀ (T (π J A C₁)) (Point J A C₁) (Option J) (Fin (q+1)) where
  toPointChoices := choices base enc ι D₀ hc hc₁ hk hJ
  map := NuImages.map enc ι D₀ hc₁ hk
  label := label
  pair := pair
  mult := mult
  projective := NuLabels.projective enc
  indices := List.finRange (q+1)

theorem covers {n a : ℕ} (P : BinaryHermite.Square n a q d) :
    ((withRows base enc ι D₀ hc hc₁ hk hJ label pair mult).plan P).Covers :=
  ChoicePlan.covers _ P (scalar_cover base enc ι D₀ hc hc₁ hk hJ)
    (quadratic_cover base enc ι D₀ hc hc₁ hk hJ)
    (NuLabels.projective_mem enc) (fun i => List.mem_finRange i)

end BinaryCircle.NuImages

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryCircle.NuImages

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra J L] [Algebra K L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [Fintype J] [DecidableEq k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  [CharP k 2] [CharP L 2] [CharP J 2] {A C : k} {q d n : ℕ}
  {D₀ : Elliptic.Data q d (Point K A C) K}
  (S : Extension L D₀ n) (hk : Fintype.card k=q) (hJ : Fintype.card J=q^2)
  (enc : J ≃ Fin (q^2)) (ι : J →+* K) (hι : ∀ z, algebraMap K L (ι z)=algebraMap J L z)
  (he : d=2*n) (base : k ≃ Fin q) (hc : C ≠ 0) (hc₁ : S.R.C₁ ≠ 0)

noncomputable def alignment :
    PointChoices.Alignment (choices base enc ι D₀ hc hc₁ hk hJ) S where
  α := S.α hk hJ
  β := S.β hk hJ
  incl := S.β_incl hk hJ hc₁
  sigma := S.β_sigma hk hJ hc₁
  mark := S.β_mark hk hJ enc ι hι he hc₁
  image := S.β_images hk hJ enc ι hι he hc₁ base hc

noncomputable def tracks (label : Bool → Point J A S.R.C₁ → Option J)
    (pair : T (π J A S.R.C₁) → Fin (q+1) → Point J A S.R.C₁ × Point J A S.R.C₁)
    (mult : Bool → T (π J A S.R.C₁) → Fin (q+1) → Fin (q+1) → Option J → ℕ) :
    ChoicePlan.Tracks (withRows base enc ι D₀ hc hc₁ hk hJ label pair mult) S where
  toAlignment := S.alignment hk hJ enc ι hι he base hc hc₁
  map := S.α_map hk hJ enc ι hι he hc₁

end BinaryCircle.Nu.Extension
