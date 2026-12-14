import BinaryHecke.Derivations
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Derivations on a local direct factor

The factor projection is surjective and every member of its kernel
is killed by an element projecting to one. A direct product projection
has this property. The full algebra can therefore be used for the
operator pairing while only the chosen factor is used for interpolation.
-/

noncomputable section

namespace BinaryHecke.LocalFactor

open BinaryHecke.Duality

variable {R T B A : Type*} [CommRing R] [CommRing T] [CommRing B] [CommRing A]
  [Algebra R T] [Algebra R B] [Algebra R A]

/-- A condition satisfied by the projection to any direct algebra factor. -/
structure Projects (p : T →ₐ[R] B) : Prop where
  onto : Function.Surjective p
  kill : ∀ x, p x = 0 → ∃ y, p y = 1 ∧ x*y = 0

theorem fst_projects : Projects (AlgHom.fst R B A) := by
  constructor
  · exact fun b => ⟨(b,0),rfl⟩
  · rintro ⟨b,a⟩ hb
    change b=0 at hb
    exact ⟨(1,0), rfl, Prod.ext (by simp [hb]) (by simp)⟩

/-- Precompose a derivation by the projection. -/
def pull (p : T →ₐ[R] B) (χ : B →ₐ[R] A) :
    derivations χ →ₗ[A] derivations (χ.comp p) where
  toFun δ := ⟨δ.val.comp p.toLinearMap, by
    have h := mem_derivations.mp δ.property
    apply mem_derivations.mpr
    intro x y
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      map_mul, h _ _]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pull_apply (p : T →ₐ[R] B) (χ : B →ₐ[R] A)
    (δ : derivations χ) (x : T) : (pull p χ δ).val x = δ.val (p x) := rfl

variable {p : T →ₐ[R] B} (hp : Projects p) (χ : B →ₐ[R] A)

namespace Projects

include hp

theorem pull_injective : Function.Injective (pull p χ) := by
  intro δ ε he
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  obtain ⟨x, rfl⟩ := hp.onto b
  exact congrArg (fun d : derivations (χ.comp p) => d.val x) he

theorem vanish (δ : derivations (χ.comp p)) (x : T) (hx : p x = 0) : δ.val x = 0 := by
  obtain ⟨y, hy, hz⟩ := hp.kill x hx
  have h := (mem_derivations.mp δ.property) x y
  simp only [hz, map_zero, AlgHom.comp_apply, hx, hy, map_one, zero_mul, zero_add, one_mul] at h
  exact h.symm

theorem agree (δ : derivations (χ.comp p)) {x y : T} (he : p x = p y) :
    δ.val x = δ.val y := by
  have h := hp.vanish χ δ (x-y) (by rw [map_sub, he, sub_self])
  rwa [map_sub,sub_eq_zero] at h

theorem pull_surjective : Function.Surjective (pull p χ) := by
  intro δ
  let f := Function.surjInv hp.onto
  have hf : ∀ b, p (f b) = b := Function.rightInverse_surjInv hp.onto
  let ε : B →ₗ[R] A :=
    { toFun := fun b => δ.val (f b)
      map_add' := fun b c => by
        rw [← map_add]
        exact hp.agree χ δ (by rw [hf,map_add,hf,hf])
      map_smul' := fun r b => by
        simp only [RingHom.id_apply,← map_smul]
        exact hp.agree χ δ (by rw [hf,map_smul,hf]) }
  have he (x : T) : ε (p x) = δ.val x := hp.agree χ δ (hf (p x))
  have hd : IsDerivation χ ε := by
    intro b c
    obtain ⟨x,rfl⟩ := hp.onto b
    obtain ⟨y,rfl⟩ := hp.onto c
    rw [← map_mul, he, he, he]
    exact (mem_derivations.mp δ.property) x y
  exact ⟨⟨ε, mem_derivations.mpr hd⟩, Subtype.ext (LinearMap.ext he)⟩

/-- The local and full derivation spaces agree over every coefficient
ring. The equality is compatible with all values on the projected generators. -/
def equiv : derivations χ ≃ₗ[A] derivations (χ.comp p) :=
  LinearEquiv.ofBijective (pull p χ) ⟨hp.pull_injective χ, hp.pull_surjective χ⟩

@[simp] theorem equiv_apply (δ : derivations χ) (x : T) :
    (hp.equiv χ δ).val x = δ.val (p x) := rfl

@[simp] theorem equiv_symm_apply (δ : derivations (χ.comp p)) (x : T) :
    ((hp.equiv χ).symm δ).val (p x) = δ.val x :=
  congrArg (fun d : derivations (χ.comp p) => d.val x) ((hp.equiv χ).apply_symm_apply δ)

theorem generators {I : Type*} (v : I → T)
    (hv : Algebra.adjoin R (Set.range v) = ⊤) :
    Algebra.adjoin R (Set.range (p ∘ v)) = ⊤ := by
  apply top_unique
  intro b _
  obtain ⟨x,rfl⟩ := hp.onto b
  have hx : x ∈ Algebra.adjoin R (Set.range v) := by rw [hv]; trivial
  refine Algebra.adjoin_induction (p := fun x _ =>
    p x ∈ Algebra.adjoin R (Set.range (p ∘ v))) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    exact Algebra.subset_adjoin ⟨i,rfl⟩
  · intro r
    rw [p.commutes]
    exact Subalgebra.algebraMap_mem _ _
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    exact mul_mem hx hy

theorem finrank {k : Type*} [Field k] [Algebra R k] (χ : B →ₐ[R] k) :
    Module.finrank k (derivations (χ.comp p)) = Module.finrank k (derivations χ) :=
  (hp.equiv χ).finrank_eq.symm

end Projects
end BinaryHecke.LocalFactor
