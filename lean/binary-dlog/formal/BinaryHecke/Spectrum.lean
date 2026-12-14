import BinaryHecke.Satake
import BinaryHecke.TraceProduct

/-!
# Passing from the generic automorphic spectrum to one trace algebra

The characteristic-zero input consists of separating characters, a
two-dimensional representation for each character, and trace identities
at good places. The old point and all generic systems use the same
determinant. There is no compatibility hypothesis on their lattices.
-/

namespace BinaryHecke.Bridge

open Parameters Cocycle Dihedral DihedralGroup TraceLift

variable {p e N s : ℕ} [Fact p.Prime] [NeZero N]
  {G T S I E : Type*} [Group G] [TopologicalSpace G]
  [CommRing T] [Algebra ℤ_[p] T]
  [Field S] [Algebra ℤ_[p] S] [TopologicalSpace S] [T2Space S]
  [ContinuousAdd S] [ContinuousSMul ℤ_[p] S]

/-- The only trace information is on the Frobenius conjugacy classes.
Here Y indexes generic systems, J all good places, I the bounded list. -/
structure Spectrum (χ : PadicCharacter p e N s) (π : G →* DihedralGroup N)
    (aug : T →ₐ[ℤ_[p]] ℤ_[p]) (v : I → T) (φ : E → I) (frob : E → G)
    (S Y J : Type*) [Field S] [Algebra ℤ_[p] S] [TopologicalSpace S] where
  unramified : IsLocallyConstant π
  eigen : Y → T →ₐ[ℤ_[p]] S
  separates : ∀ a b, (∀ y, eigen y a = eigen y b) → a = b
  rep : Y → G →* (M S)ˣ
  continuous : ∀ y, Continuous (rep y)
  determinant : ∀ y g, (rep y g).val.det =
    algebraMap ℤ_[p] S (χ.integral π g).val.det
  Fr : J → G
  dense : Dense {g | ∃ j, IsConj (Fr j) g}
  degree : J → ℕ
  operator : J → T
  generic : ∀ y j, eigen y (operator j) =
    algebraMap ℤ_[p] S (((s : ℤ_[p])^4)^degree j) * (rep y (Fr j)).val.trace
  old : ∀ j, aug (operator j) = ((s : ℤ_[p])^4)^degree j * (χ.integral π (Fr j)).val.trace
  index : I → J
  finite : ∀ i, v i = operator (index i)
  rational : ∀ x, degree (index (φ x)) = 1 ∧ IsConj (Fr (index (φ x))) (frob x)

variable [TopologicalSpace T] [T2Space T] [ContinuousAdd T] [ContinuousSMul ℤ_[p] T]
  [Module.Finite ℤ_[p] T] {Y J : Type*} {χ : PadicCharacter p e N s}
  {π : G →* DihedralGroup N} {aug : T →ₐ[ℤ_[p]] ℤ_[p]} {v : I → T}
  {φ : E → I} {frob : E → G}

noncomputable def Spectrum.satake (H : Spectrum χ π aug v φ frob S Y J) :
    Satake χ π aug v φ frob (joint H.eigen).toRingHom (productRep H.rep) J where
  injective := joint_injective _ H.separates
  continuous := finite_continuous _
  deck := H.unramified
  trace := continuous_trace _ (productRep_continuous _ H.continuous)
  determinant g := by
    funext y
    rw [productRep_det,H.determinant]
    exact ((H.eigen y).commutes _).symm
  Fr := H.Fr
  dense := H.dense
  degree := H.degree
  operator := H.operator
  generic j := by
    funext y
    change H.eigen y (H.operator j) =
      H.eigen y (algebraMap ℤ_[p] T (((s : ℤ_[p])^4)^H.degree j)) *
        (productRep H.rep (H.Fr j)).val.trace y
    rw [productRep_trace,(H.eigen y).commutes,H.generic]
  old := H.old
  index := H.index
  finite := H.finite
  rational := H.rational

end BinaryHecke.Bridge
