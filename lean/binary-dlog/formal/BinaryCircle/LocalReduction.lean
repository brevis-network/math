import BinaryCircle.RationalLattices
import BinaryCircle.LocalStabilizer

/-!
# Local shifts and residue directions in a basis

For a lattice with a basis of length two, reduce both coordinates
modulo a uniformizer. The kernel in the ambient vector space is the
shifted lattice. This gives the open-interval enumeration for rational
modifications and the local coordinates at the flag place.
-/

noncomputable section

namespace BinaryCircle.LocalReduction

open scoped Pointwise

variable {R k E : Type*} [CommRing R] [Field k] [AddCommGroup E] [Module R E]
  (M : Submodule R E) (b : Module.Basis (Fin 2) R M) (φ : R →+* k)

def coords : M ≃ₗ[R] R × R := b.equivFun.trans (LinearEquiv.finTwoArrow R R)

def reduce : M →ₛₗ[φ] k × k where
  toFun v := (φ (coords M b v).1,φ (coords M b v).2)
  map_add' x y := by simp
  map_smul' r x := by simp

theorem onto (hφ : Function.Surjective φ) : Function.Surjective (reduce M b φ) := by
  rintro ⟨x,y⟩
  obtain ⟨u,hu⟩ := hφ x
  obtain ⟨v,hv⟩ := hφ y
  obtain ⟨w,hw⟩ := (coords M b).surjective (u,v)
  refine ⟨w,?_⟩
  change (φ (coords M b w).1,φ (coords M b w).2) = _
  rw [hw]
  exact Prod.ext hu hv

variable {t : R} (ht : ∀ r, φ r = 0 ↔ t ∣ r)

include ht in
theorem zero_iff (v : M) : reduce M b φ v = 0 ↔ ∃ w : M, t • w = v := by
  constructor
  · intro hv
    have h₁ : φ (coords M b v).1 = 0 := congrArg Prod.fst hv
    have h₂ : φ (coords M b v).2 = 0 := congrArg Prod.snd hv
    obtain ⟨a,ha⟩ := (ht _).mp h₁
    obtain ⟨c,hc⟩ := (ht _).mp h₂
    obtain ⟨w,hw⟩ := (coords M b).surjective (a,c)
    refine ⟨w,(coords M b).injective ?_⟩
    rw [map_smul,hw]
    exact Prod.ext ha.symm hc.symm
  · rintro ⟨w,rfl⟩
    rw [map_smulₛₗ,(ht _).mpr (dvd_refl _),zero_smul]

include ht in
theorem kernel : (reduce M b φ).ker.map M.subtype = t • M := by
  ext x
  rw [Submodule.mem_map,Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨w,hw⟩ := (zero_iff M b φ ht v).mp (LinearMap.mem_ker.mp hv)
    exact ⟨w.val,w.property,congrArg (fun y : M => y.val) hw⟩
  · rintro ⟨v,hv,rfl⟩
    let w : M := ⟨v,hv⟩
    exact ⟨t • w,LinearMap.mem_ker.mpr ((zero_iff M b φ ht _).mpr ⟨w,rfl⟩),rfl⟩

variable (K : Type*) [Field K] [Algebra R K] [Module K E] [IsScalarTower R K E]

/-- Multiplication by the uniformizer on the ambient vector space
is invertible, even though its reduction is zero. -/
def shift (E : Type*) [AddCommGroup E] [Module R E] [Module K E] [IsScalarTower R K E]
    (h : algebraMap R K t ≠ 0) : Submodule R E ≃o Submodule R E :=
  Submodule.orderIsoMapComap ((LinearEquiv.smulOfNeZero K E _ h).restrictScalars R)

theorem shift_apply (h : algebraMap R K t ≠ 0) : shift K E h M = t • M := by
  ext x
  rw [shift,Submodule.orderIsoMapComap_apply,Submodule.mem_map,
    Submodule.mem_smul_pointwise_iff_exists]
  change (∃ y ∈ M, algebraMap R K t • y = x) ↔ _
  simp only [IsScalarTower.algebraMap_smul]

include ht in
def directions [Fintype k] {q : ℕ} (hφ : Function.Surjective φ)
    (h : algebraMap R K t ≠ 0) (hk : Fintype.card k = q) :
    Fin (q+1) ≃ Set.Ioo (shift K E h M) M := by
  let _ : RingHomSurjective φ := ⟨hφ⟩
  exact LatticeDirections.interval M (reduce M b φ) (onto M b φ hφ) hk
    ((shift_apply M K h).trans (kernel M b φ ht).symm)

end BinaryCircle.LocalReduction
