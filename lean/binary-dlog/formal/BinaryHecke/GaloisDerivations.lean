import Mathlib.Topology.Algebra.Group.Basic
import BinaryHecke.Reduction
import BinaryHecke.GaloisBound
import BinaryHecke.Cotangent
import BinaryHecke.Differentiate
import Mathlib.RingTheory.Adjoin.Basic

/-!
# From Hecke derivations to inertia

A derivation is detected on any family of algebra generators. An
interpolated fixed-determinant representation with the prescribed
traces realizes the resulting coordinates. The residual dimension bound
therefore applies directly to the derivation space.
-/

namespace BinaryHecke.GaloisBound

open Cocycle Duality

variable {R T A K I : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [CommRing A] [Algebra R A] [Field K] [Algebra R K]

/-- Read the derivatives of the chosen generators. -/
def coordinates (χ : T →ₐ[R] A) (v : I → T) : derivations χ →ₗ[A] I → A where
  toFun δ i := δ.val (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordinates_apply (χ : T →ₐ[R] A) (v : I → T)
    (δ : derivations χ) (i : I) : coordinates χ v δ i = δ.val (v i) := rfl

theorem coordinates_injective (χ : T →ₐ[R] A) (v : I → T)
    (hgen : Algebra.adjoin R (Set.range v) = ⊤) : Function.Injective (coordinates χ v) := by
  intro δ ε he
  have hd := mem_derivations.mp δ.property
  have hf := mem_derivations.mp ε.property
  apply Subtype.ext
  apply LinearMap.ext
  intro t
  have ht : t ∈ Algebra.adjoin R (Set.range v) := by rw [hgen]; trivial
  refine Algebra.adjoin_induction (p := fun x _ => δ.val x = ε.val x) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨i, rfl⟩
    exact congrFun he i
  · intro r
    rw [Differentiate.kills_base hd, Differentiate.kills_base hf]
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy]
  · intro x y _ _ hx hy
    rw [hd, hf, hx, hy]

variable {G Q : Type*} [Group G] [TopologicalSpace G] [Group Q] [Fintype Q]
  {π : G →* Q} {ρ : G →* (M K)ˣ} {q : Kˣ} {f s z : G} {degree : G → K}

theorem Hyp.derivations_finrank (h : Hyp π ρ q f s z degree)
    (χ : T →ₐ[R] K) (v : I → T) (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (points : I → G) (weights : I → K)
    (real : Realized (V := ↥(derivations χ)) ρ (coordinates χ v) points weights) :
    Module.finrank K (derivations χ) ≤ 1 :=
  h.finrank_le_one (V := ↥(derivations χ)) (coordinates χ v) (coordinates_injective χ v hgen) points weights real

theorem Hyp.derivation_inertia (h : Hyp π ρ q f s z degree)
    {χ : T →ₐ[R] K} {δ : derivations χ} (hne : δ ≠ 0)
    (v : I → T) (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (points : I → G) (weights : I → K)
    {D : G → M K} (hD : Deriv ρ D) (hc : IsLocallyConstant (coc ρ D))
    (he : ∀ i, δ.val (v i) = weights i * dtrace D (points i)) : upper ρ D z ≠ 0 :=
  h.coord_ne_zero (V := ↥(derivations χ)) (θ := coordinates χ v) (v := δ) (coordinates_injective χ v hgen) points weights hne hD hc he

/-- The integral representation and normalization used in the trace formula.
Continuity is only required after passing to a first-order residual
variation. The formula with these weights uses unnormalized operators. -/
structure Interpolates (χ : T →ₐ[R] K) (v : I → T) (points : I → G) (w : I → R)
    (σ : G →* (M T)ˣ) (ρ : G →* (M K)ˣ) : Prop where
  specialize : ∀ g, (σ g).val.map χ = (ρ g).val
  determinant : ∀ g, ∃ r : R, (σ g).val.det = algebraMap R T r
  formula : ∀ i, v i = w i • (σ (points i)).val.trace
  locally : ∀ δ : derivations χ, IsLocallyConstant (coc ρ (Differentiate.matrix σ δ.val))

variable {χ : T →ₐ[R] K} {v : I → T} {points : I → G} {w : I → R} {σ : G →* (M T)ˣ}

theorem Interpolates.evaluation (H : Interpolates χ v points w σ ρ)
    (δ : derivations χ) (i : I) :
    δ.val (v i) =
      algebraMap R K (w i) * dtrace (Differentiate.matrix σ δ.val) (points i) := by
  rw [H.formula i, map_smul, Differentiate.trace, Algebra.smul_def]

theorem Interpolates.realized (H : Interpolates χ v points w σ ρ) :
    Realized (V := ↥(derivations χ)) ρ (coordinates χ v) points (fun i => algebraMap R K (w i)) := by
  intro δ
  exact ⟨_, Differentiate.derivative (mem_derivations.mp δ.property)
    H.specialize H.determinant, H.locally δ, H.evaluation δ⟩

/-- Residual dimension bound with no assumption about an injection of
derivations into cohomology. -/
theorem Hyp.residual_dimension (h : Hyp π ρ q f s z degree)
    (hgen : Algebra.adjoin R (Set.range v) = ⊤) (H : Interpolates χ v points w σ ρ) :
    Module.finrank K (derivations χ) ≤ 1 :=
  h.derivations_finrank χ v hgen _ _ H.realized

theorem Hyp.residual_inertia (h : Hyp π ρ q f s z degree)
    (hgen : Algebra.adjoin R (Set.range v) = ⊤) (H : Interpolates χ v points w σ ρ)
    (δ : derivations χ) (hne : δ ≠ 0) : upper ρ (Differentiate.matrix σ δ.val) z ≠ 0 :=
  h.derivation_inertia hne v hgen points (fun i => algebraMap R K (w i))
    (Differentiate.derivative (mem_derivations.mp δ.property) H.specialize H.determinant)
    (H.locally δ) (H.evaluation δ)

section Reduction

variable {aug : T →ₐ[R] R} {ρA : G →* (M A)ˣ}

/-- The integral upper entry reduces to the residual upper entry.
This works at every group element, including the distinguished inertia. -/
theorem Interpolates.reduce_upper
    (H : Interpolates ((Algebra.ofId R K).comp aug) v points w σ ρ)
    (hA : ∀ g, (σ g).val.map ((Algebra.ofId R A).comp aug) = (ρA g).val)
    (red : A →ₐ[R] K) (δ : derivations ((Algebra.ofId R A).comp aug)) (g : G) :
    red (upper ρA (Differentiate.matrix σ δ.val) g) =
      upper ρ (Differentiate.matrix σ (RankOne.reduce red δ).val) g := by
  have hm (t : G) : (ρA t).val.map red = (ρ t).val := by
    rw [← hA, ← H.specialize]
    ext i j
    simp only [Matrix.map_apply, AlgHom.comp_apply, Algebra.ofId_apply, red.commutes]
  have hinv : ((ρA g)⁻¹).val.map red = ((ρ g)⁻¹).val := by
    rw [← map_inv, hm, map_inv]
  have hd : (Differentiate.matrix σ δ.val g).map red =
      Differentiate.matrix σ (RankOne.reduce red δ).val g := rfl
  rw [upper, upper, coc, coc]
  rw [← Matrix.map_apply (f := red), Matrix.map_mul, hinv, hd]

/-- A nonzero residue derivation forces a nonzero reduced inertia value.
The size of the quotient ring and its nilpotents are unrestricted. -/
theorem Hyp.inertia_of_reduction (h : Hyp π ρ q f s z degree)
    (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (H : Interpolates ((Algebra.ofId R K).comp aug) v points w σ ρ)
    (hA : ∀ g, (σ g).val.map ((Algebra.ofId R A).comp aug) = (ρA g).val)
    (red : A →ₐ[R] K) (δ : derivations ((Algebra.ofId R A).comp aug))
    (hne : RankOne.reduce red δ ≠ 0) :
    red (upper ρA (Differentiate.matrix σ δ.val) z) ≠ 0 := by
  rw [H.reduce_upper hA red δ z]
  exact h.residual_inertia hgen H _ hne

/-- The congruence ideal bound and the Galois data imply nonzero
reduced inertia for *any* generator over the prime-power quotient.
No independent dimension or nonvanishing assumption is needed. -/
theorem Hyp.generator_inertia [IsNoetherianRing R] [Module.Finite R T]
    (h : Hyp π ρ q f s z degree)
    (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (H : Interpolates ((Algebra.ofId R K).comp aug) v points w σ ρ)
    (hA : ∀ g, (σ g).val.map ((Algebra.ofId R A).comp aug) = (ρA g).val)
    (hs : Function.Surjective (algebraMap R K))
    (hj : RingHom.ker (algebraMap R K) ≤ (⊥ : Ideal R).jacobson)
    (hcong : ∀ t ∈ Module.annihilator T (Cotangent.I aug), algebraMap R A (aug t) = 0)
    (red : A →ₐ[R] K) (δ : derivations ((Algebra.ofId R A).comp aug))
    (hδ : ∀ ε : derivations ((Algebra.ofId R A).comp aug), ∃ a : A, a • δ = ε) :
    red (upper ρA (Differentiate.matrix σ δ.val) z) ≠ 0 := by
  apply h.inertia_of_reduction hgen H hA red δ
  apply RankOne.reduce_ne_zero
  exact Cotangent.generator_not_zero K A aug hs hj (h.residual_dimension hgen H)
    hcong δ hδ red.toRingHom

end Reduction


section Continuity

/-- Every scalar-valued residual linear functional annihilates the
product of the maximal ideal with the integral operator algebra. -/
theorem residual_vanish (l : T →ₗ[R] K) :
    RingHom.ker (algebraMap R K) • (⊤ : Submodule R T) ≤ LinearMap.ker l := by
  apply Submodule.smul_le.mpr
  intro r hr x _
  rw [LinearMap.mem_ker, map_smul, Algebra.smul_def, RingHom.mem_ker.mp hr, zero_mul]

/-- For a continuous integral representation the local constancy in
`Interpolates` follows from openness of the extended maximal ideal.
No topology on the residue field and no choice of lifts are needed. -/
theorem Interpolates.of_continuous [TopologicalSpace T] [IsTopologicalAddGroup T]
    (hopen : IsOpen {t : T | t ∈ RingHom.ker (algebraMap R K) • (⊤ : Submodule R T)})
    (hcont : ∀ i j, Continuous (fun t => (σ t).val i j))
    (hs : ∀ g, (σ g).val.map χ = (ρ g).val)
    (hd : ∀ g, ∃ r : R, (σ g).val.det = algebraMap R T r)
    (hv : ∀ i, v i = w i • (σ (points i)).val.trace) :
    Interpolates χ v points w σ ρ := by
  refine ⟨hs, hd, hv, fun δ => ?_⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  let L := RingHom.ker (algebraMap R K) • (⊤ : Submodule R T)
  let U := ⋂ i, ⋂ j, (fun g => (σ g).val i j - (σ x).val i j) ⁻¹' (L : Set T)
  refine ⟨U, ?_, ?_, ?_⟩
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hopen.preimage ((hcont i j).sub continuous_const)
  · exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun j =>
      Set.mem_preimage.mpr (by rw [sub_self]; exact L.zero_mem)
  intro y hy
  have hl (l : T →ₗ[R] K) : (σ y).val.map l = (σ x).val.map l := by
    ext i j
    exact sub_eq_zero.mp ((map_sub l _ _).symm.trans (LinearMap.mem_ker.mp
      (residual_vanish l (Set.mem_iInter.mp (Set.mem_iInter.mp hy i) j))))
  have he : ρ y = ρ x := Units.ext (by rw [← hs, ← hs]; exact hl χ.toLinearMap)
  rw [coc, coc, Differentiate.matrix, Differentiate.matrix, he, hl δ.val]

end Continuity

end BinaryHecke.GaloisBound
