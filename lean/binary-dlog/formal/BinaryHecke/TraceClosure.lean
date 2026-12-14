import BinaryHecke.TraceLift
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Group.Conj

/-!
# Closedness of the integral trace conditions

On the dense set of Frobenius conjugacy classes, the same normalized
operator gives the generic trace and the old trace. Its joint image in
the two coefficient rings is compact. Closedness therefore gives both
trace identities on every group element, as well as continuity of the
unique integral trace. Density itself is an input.
-/

namespace BinaryHecke.TraceLift

open Topology BinaryHecke.Cocycle

variable {R T S G J : Type*} [CommRing R] [CommRing T] [CommRing S] [Group G]

theorem trace_conjugate (π : G →* (M S)ˣ) {x y : G} (h : IsConj x y) :
    (π x).val.trace = (π y).val.trace := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  rw [map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul,Matrix.trace_units_conj]

section Topology

variable [TopologicalSpace R] [CompactSpace R]
  [Algebra R T] [Module.Finite R T] [TopologicalSpace T] [ContinuousAdd T] [ContinuousSMul R T]

/-- Any compatible topology on a finite module over a compact ring is compact. -/
theorem finite_compact (R T : Type*) [CommRing R] [CommRing T] [TopologicalSpace R]
    [CompactSpace R] [Algebra R T] [Module.Finite R T]
    [TopologicalSpace T] [ContinuousAdd T] [ContinuousSMul R T] : CompactSpace T := by
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R T
  exact hf.compactSpace f.continuous_on_pi

/-- Continuity follows by precomposition with a finite free presentation. -/
theorem finite_continuous [T2Space T] [Algebra R S] [TopologicalSpace S]
    [ContinuousAdd S] [ContinuousSMul R S] (ι : T →ₐ[R] S) : Continuous ι := by
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R T
  have hq := IsQuotientMap.of_surjective_continuous hf f.continuous_on_pi
  exact hq.continuous_iff.mpr (ι.toLinearMap.comp f).continuous_on_pi

end Topology

section Closed

variable [TopologicalSpace R] [T2Space R] [TopologicalSpace S] [T2Space S]
  [TopologicalSpace T] [TopologicalSpace G]

/-- Closed joint image, applied to a pair of continuous class functions. -/
theorem simultaneous_trace [CompactSpace T]
    (ι : T →+* S) (hi : Function.Injective ι) (hc : Continuous ι)
    (aug : T →+* R) (ha : Continuous aug)
    (π : G →* (M S)ˣ) (ρ : G →* (M R)ˣ)
    (hcπ : Continuous fun g => (π g).val.trace)
    (hcρ : Continuous fun g => (ρ g).val.trace)
    (F : J → G) (hd : Dense {g | ∃ j, IsConj (F j) g})
    (hf : ∀ j, ∃ x : T, ι x = (π (F j)).val.trace ∧ aug x = (ρ (F j)).val.trace) :
    ∃ τ : G → T, Continuous τ ∧
      (∀ g, ι (τ g) = (π g).val.trace) ∧ ∀ g, aug (τ g) = (ρ g).val.trace := by
  let P : G → Prop := fun g =>
    ((π g).val.trace,(ρ g).val.trace) ∈ Set.range (fun x : T => (ι x,aug x))
  have hall (g : G) : P g := by
    refine hd.induction (P := P) ?_ ?_ g
    · rintro y ⟨j,hj⟩
      obtain ⟨x,hx,hy⟩ := hf j
      exact ⟨x,Prod.ext (hx.trans (trace_conjugate π hj)) (hy.trans (trace_conjugate ρ hj))⟩
    · exact (isCompact_range (hc.prodMk ha)).isClosed.preimage (hcπ.prodMk hcρ)
  have hboth (g : G) : ∃ x : T, ι x = (π g).val.trace ∧ aug x = (ρ g).val.trace := by
    obtain ⟨x,hx⟩ := hall g
    exact ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩
  choose τ ht hτ using hboth
  refine ⟨τ,?_,ht,hτ⟩
  apply (hc.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
  rwa [show ι ∘ τ = (fun g => (π g).val.trace) from funext ht]

variable [Algebra R T]

omit [TopologicalSpace R] [T2Space R] [TopologicalSpace S] [T2Space S]
  [TopologicalSpace T] [TopologicalSpace G] in
/-- Recover a weighted operator at any representative of its conjugacy class. -/
theorem weighted_of_conjugate (ι : T →+* S) (hi : Function.Injective ι)
    (π : G →* (M S)ˣ) (τ : G → T) (ht : ∀ g, ι (τ g) = (π g).val.trace)
    {g h : G} (hc : IsConj g h) (v : T) (w : R)
    (hv : ι v = ι (algebraMap R T w) * (π g).val.trace) : v = w • τ h := by
  apply hi
  rw [hv,Algebra.smul_def,map_mul,ht,trace_conjugate π hc]

/-- Frobenius normalization, density and compactness imply integral
trace interpolation on the entire group. -/
theorem of_dense_frobenius [CompactSpace R] [IsTopologicalRing R]
    [Module.Finite R T] [T2Space T] [ContinuousAdd T] [ContinuousSMul R T]
    (ι : T →+* S) (hi : Function.Injective ι) (hc : Continuous ι)
    (aug : T →ₐ[R] R) (π : G →* (M S)ˣ) (ρ : G →* (M R)ˣ)
    (hcπ : Continuous fun g => (π g).val.trace)
    (hcρ : Continuous fun g => (ρ g).val.trace)
    (F : J → G) (hd : Dense {g | ∃ j, IsConj (F j) g})
    (v : J → T) (w : J → R) (hw : ∀ j, IsUnit (w j))
    (ht : ∀ j, ι (v j) = ι (algebraMap R T (w j)) * (π (F j)).val.trace)
    (hold : ∀ j, aug (v j) = w j * (ρ (F j)).val.trace) :
    ∃ τ : G → T, Continuous τ ∧ (∀ g, ι (τ g) = (π g).val.trace) ∧
      (∀ g, aug (τ g) = (ρ g).val.trace) ∧ ∀ j, v j = w j • τ (F j) := by
  let := finite_compact R T
  have hf (j : J) : ∃ x : T, ι x = (π (F j)).val.trace ∧ aug x = (ρ (F j)).val.trace := by
    obtain ⟨a,ha⟩ := (hw j).exists_left_inv
    refine ⟨a • v j,?_,?_⟩
    · rw [Algebra.smul_def,map_mul,ht,← mul_assoc,← map_mul,← map_mul,ha,map_one,map_one,one_mul]
    · rw [map_smul,smul_eq_mul,hold,← mul_assoc,ha,one_mul]
  obtain ⟨τ,hτ,hπ,hρ⟩ := simultaneous_trace ι hi hc aug.toRingHom (finite_continuous aug)
    π ρ hcπ hcρ F hd hf
  refine ⟨τ,hτ,hπ,hρ,?_⟩
  intro j
  exact weighted_of_conjugate ι hi π τ hπ (IsConj.refl (F j)) _ _ (ht j)

end Closed

end BinaryHecke.TraceLift
