import BinaryCircle.ChainAtlas

/-!
# Automorphism orders from one local lattice

A change of generic frame preserving a rank-two local lattice acts
faithfully on that lattice. If the changes of frame lie in a finite
space of global sections, their stabilizer is finite. The resulting
matrix action over the local ring supplies the divisor bound used by
the integral chain atlas.
-/

noncomputable section
namespace BinaryCircle

namespace LocalStabilizer

variable {R K E G : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup E] [Module K E] [Module R E] [IsScalarTower R K E] [Group G]
  (ρ : G →* Module.End K E) (M : Submodule R E)
  (hM : ∀ g x, x ∈ M → ρ g x ∈ M)

/-- The local endomorphism has scalar ring R even when the original
change of frame is written over the function field K. -/
def restrict (hM : ∀ g x, x ∈ M → ρ g x ∈ M) : G →* Module.End R M where
  toFun g := ((ρ g).restrictScalars R).restrict (hM g)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ 1 x.val = x.val
    rw [map_one,Module.End.one_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (g*h) x.val = ρ g (ρ h x.val)
    rw [map_mul,Module.End.mul_apply]

theorem faithful (hi : Function.Injective ρ) (hfull : Submodule.span K (M : Set E) = ⊤) :
    Function.Injective (restrict ρ M hM) := by
  intro g h he
  apply hi
  apply LinearMap.ext_on hfull
  intro x hx
  have hh := LinearMap.congr_fun he (⟨x,hx⟩ : M)
  exact congrArg (fun v : M => v.val) hh

omit [Algebra R K] [Module R E] [IsScalarTower R K E] in
/-- The finite-dimensional section space may contain noninvertible
maps and extra maps not preserving the lattice. -/
theorem finite_from_sections {k S : Type*} [Field k] [Finite k]
    [AddCommGroup S] [Module k S] [Module.Finite k S]
    (ev : S → Module.End K E) (hi : Function.Injective ρ)
    (hc : ∀ g, ρ g ∈ Set.range ev) : Finite G := by
  let _ := Module.finite_of_finite k (M:=S)
  choose f hf using hc
  exact Finite.of_injective f (fun g h he =>
    hi ((hf g).symm.trans ((congrArg ev he).trans (hf h))))

variable {q : ℕ} {k : Type*} [Field k] [Fintype k] [CharP k 2] [IsLocalRing R]

include hM in
theorem order [Finite G] (hk : Fintype.card k = q) (φ : R →+* k)
    (hφ : Function.Surjective φ) (hi : Function.Injective ρ)
    (hfull : Submodule.span K (M : Set E) = ⊤) (b : Module.Basis (Fin 2) R M) :
    AutOrder q (Nat.card G) := by
  let C := LinearMap.toMatrixAlgEquiv b
  exact AutOrder.of_frame hk φ hφ (C.toAlgHom.toMonoidHom.comp (restrict ρ M hM))
    (C.injective.comp (faithful ρ M hM hi hfull))

include hM in
theorem order_of_sections {S : Type*} [AddCommGroup S] [Module k S] [Module.Finite k S]
    (hk : Fintype.card k = q) (φ : R →+* k) (hφ : Function.Surjective φ)
    (hi : Function.Injective ρ) (hfull : Submodule.span K (M : Set E) = ⊤)
    (b : Module.Basis (Fin 2) R M) (ev : S → Module.End K E)
    (hc : ∀ g, ρ g ∈ Set.range ev) : AutOrder q (Nat.card G) := by
  let _ : Finite G := finite_from_sections (k:=k) ρ ev hi hc
  exact order ρ M hM hk φ hφ hi hfull b

end LocalStabilizer
end BinaryCircle
