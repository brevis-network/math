import BinaryCircle.FinitePlan
import BinaryTwo.Prepare

/-! # Assembling finite point labels and row entries -/
namespace BinaryCircle
open BinaryHecke BinaryHecke.Model BinaryHermite
namespace FinitePlan

open NuImages

variable {k K J : Type} [Field k] [Field K] [Field J] [Algebra k K] [Algebra k J]
  [DecidableEq K] [DecidableEq J] [CharP k 2] [CharP J 2] [Fintype k] [Fintype J]
  {A C C₁ : k} {q d a n : ℕ}
  (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
  (D : Elliptic.Data q d (Point K A C) K) (hc : C ≠ 0) (hc₁ : C₁ ≠ 0)
  (hk : Fintype.card k=q) (hJ : Fintype.card J=q^2)

/-- Compute labels, ordered pairs, the two pencils and the plane rows.
The geometric quotient is absent from this definition. -/
noncomputable def rows :=
  let B := choices base enc ι D hc hc₁ hk hJ
  withRows base enc ι D hc hc₁ hk hJ (B.coverLabel hc₁)
    (B.divisor q) (B.multiplicities hc₁ q)

noncomputable def geometricLayout (P : Square n a q d) (coeff : {z : k // z ≠ 0}) : Layout n D J where
  T := Nu.T (π J A coeff.val)
  Γ := Point J A coeff.val
  tFinite := NuLabels.scalarType enc A coeff.property hk
  gFinite := NuLabels.quadraticType enc A coeff.property
  plan := (rows base enc ι D hc coeff.property hk hJ).plan P

theorem geometric_covers (P : Square n a q d) (coeff : {z : k // z ≠ 0}) :
    (geometricLayout base enc ι D hc hk hJ P coeff).plan.Covers :=
  NuImages.covers base enc ι D hc coeff.property hk hJ _ _ _ P

/-- Rewrite a proof-level point label type using any tested endomorphism
equal to the arithmetic Frobenius. -/
def pointLabels (p : Point J A C₁ →+ Point J A C₁) (hp : p = π J A C₁) :
    PointChoices (Nu.T p) (Point J A C₁) × (D.twist → Nu.T p) × Fintype (Nu.T p) := by
  subst p
  exact ⟨choices base enc ι D hc hc₁ hk hJ, NuImages.map enc ι D hc₁ hk,
    NuLabels.scalarType enc A hc₁ hk⟩

/-- All group operations here use a supplied finite endomorphism. -/
def buildAt (P : Square n a q d) (p : Point J A C₁ →+ Point J A C₁)
    (hp : p = π J A C₁) : Layout n D J :=
  let z := pointLabels base enc ι D hc hc₁ hk hJ p hp
  let B := z.1
  let rows : ChoicePlan D (Nu.T p) (Point J A C₁) (Option J) (Fin (q+1)) :=
    ⟨B,z.2.1,B.coverLabel hc₁,B.divisor q,B.multiplicities hc₁ q,
      NuLabels.projective enc,List.finRange _⟩
  { T := Nu.T p
    Γ := Point J A C₁
    tFinite := z.2.2
    gFinite := NuLabels.quadraticType enc A hc₁
    plan := rows.plan P }

theorem buildAt_eq (P : Square n a q d) (p : Point J A C₁ →+ Point J A C₁)
    (hp : p = π J A C₁) :
    buildAt base enc ι D hc hc₁ hk hJ P p hp =
      geometricLayout base enc ι D hc hk hJ P ⟨C₁,hc₁⟩ := by
  subst p
  rfl

def layoutAt (P : Square n a q d) (coeff : {z : k // z ≠ 0}) : Layout n D J :=
  buildAt base enc ι D hc coeff.property hk hJ P
    (BinaryTwo.Prepare.frobenius hk coeff.property) (BinaryTwo.Prepare.frobenius_eq hk coeff.property)

theorem layoutAt_eq (P : Square n a q d) (coeff : {z : k // z ≠ 0}) :
    layoutAt base enc ι D hc hk hJ P coeff = geometricLayout base enc ι D hc hk hJ P coeff :=
  buildAt_eq base enc ι D hc coeff.property hk hJ P _ _

theorem covers_at (P : Square n a q d) (coeff : {z : k // z ≠ 0}) :
    (layoutAt base enc ι D hc hk hJ P coeff).plan.Covers := by
  rw [layoutAt_eq]
  exact geometric_covers base enc ι D hc hk hJ P coeff

variable [DecidableEq k]

/-- The search default is never used for a valid prepared curve. -/
def coefficient (base : k ≃ Fin q) (D : Elliptic.Data q d (Point K A C) K) :
    {z : k // z ≠ 0} :=
  let b := FiniteQuotient.target base D
  if h : b ≠ 0 then ⟨b,h⟩ else ⟨1,one_ne_zero⟩

def layout (P : Square n a q d) : Layout n D J :=
  layoutAt base enc ι D hc
    ((Fintype.card_congr base).trans (Fintype.card_fin _))
    ((Fintype.card_congr enc).trans (Fintype.card_fin _)) P (coefficient base D)

theorem covers (P : Square n a q d) :
    (layout base enc ι D hc P).plan.Covers :=
  covers_at base enc ι D hc _ _ P _

end FinitePlan
end BinaryCircle
