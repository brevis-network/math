import BinaryHecke.TraceClosure
import Mathlib.Topology.Instances.Matrix

/-!
# Forming one generic representation from an eigenfamily

All characters are taken with values in the same coefficient field, or
more generally in a fixed commutative ring. The family may be infinite.
The only algebraic separation condition on the characters is joint
injectivity, which follows from a faithful module spanned by common
eigenvectors.
-/

noncomputable section

namespace BinaryHecke.TraceLift

open BinaryHecke.Cocycle

variable {R T S G I J : Type*} [CommRing R] [CommRing T] [CommRing S] [Group G]
  [Algebra R T] [Algebra R S]

/-- Joint scalar-valued character of the operator algebra. -/
def joint (χ : J → T →ₐ[R] S) : T →ₐ[R] (J → S) := AlgHom.pi χ

theorem joint_apply (χ : J → T →ₐ[R] S) (t : T) (j : J) :
    joint χ t j = χ j t := rfl

/-- The action of a faithful module suffices. Eigenvalues can repeat. -/
theorem separate_of_span {V : Type*} [AddCommGroup V] [Module T V] [Module S V]
    [SMulCommClass T S V] [FaithfulSMul T V] (χ : J → T →ₐ[R] S) (x : J → V)
    (hspan : Submodule.span S (Set.range x) = ⊤)
    (heig : ∀ j t, t • x j = χ j t • x j) :
    ∀ a b : T, (∀ j, χ j a = χ j b) → a = b := by
  intro a b h
  apply eq_of_smul_eq_smul (α := V)
  intro y
  have hy : y ∈ Submodule.span S (Set.range x) := by rw [hspan]; trivial
  refine Submodule.span_induction (p := fun z _ => a • z = b • z) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨j,rfl⟩
    rw [heig,heig,h]
  · rw [smul_zero,smul_zero]
  · intro z w _ _ hz hw
    rw [smul_add,smul_add,hz,hw]
  · intro c z _ hz
    rw [smul_comm a c,smul_comm b c,hz]

theorem joint_injective (χ : J → T →ₐ[R] S)
    (h : ∀ a b : T, (∀ j, χ j a = χ j b) → a=b) :
    Function.Injective (joint χ) :=
  fun a b he => h a b (congrFun he)

def productMatrix (π : J → G →* (M S)ˣ) : G →* M (J → S) where
  toFun g := Matrix.of fun i k j => (π j g).val i k
  map_one' := by
    ext i k j
    by_cases h : i=k <;> simp [Matrix.one_apply,h]
  map_mul' g h := by
    ext i k j
    simp [Matrix.mul_apply,Fin.sum_univ_two]

/-- Coordinatewise product of the two-dimensional representations. -/
def productRep (π : J → G →* (M S)ˣ) : G →* (M (J → S))ˣ :=
  (productMatrix π).toHomUnits

theorem productRep_apply (π : J → G →* (M S)ˣ) (g : G) (i k : Fin 2) (j : J) :
    (productRep π g).val i k j = (π j g).val i k := rfl

theorem productRep_trace (π : J → G →* (M S)ˣ) (g : G) (j : J) :
    (productRep π g).val.trace j = (π j g).val.trace := by
  rw [Matrix.trace_fin_two,Matrix.trace_fin_two]
  rfl

theorem productRep_det (π : J → G →* (M S)ˣ) (g : G) (j : J) :
    (productRep π g).val.det j = (π j g).val.det := by
  rw [Matrix.det_fin_two,Matrix.det_fin_two]
  rfl

theorem productRep_continuous [TopologicalSpace G] [TopologicalSpace S]
    (π : J → G →* (M S)ˣ) (hc : ∀ j, Continuous (π j)) :
    Continuous (productRep π) := by
  rw [Units.continuous_iff]
  constructor
  · exact continuous_matrix fun i k => continuous_pi fun j =>
      (Units.continuous_val.comp (hc j)).matrix_elem i k
  · apply continuous_matrix
    intro i k
    apply continuous_pi
    intro j
    have h (g : G) : ((productRep π g)⁻¹).val i k j = ((π j g)⁻¹).val i k := by
      rw [← map_inv,← map_inv,productRep_apply]
    simp only [h]
    exact (Units.continuous_coe_inv.comp (hc j)).matrix_elem i k

/-- Generic trace values, common determinant and the marked element's
determinant all descend from coordinatewise identities. -/
theorem of_family [TopologicalSpace R] [CompactSpace R] [TopologicalSpace G]
    [Module.Finite R T] [TopologicalSpace T] [T2Space T] [ContinuousAdd T] [ContinuousSMul R T]
    [TopologicalSpace S] [ContinuousAdd S] [ContinuousSMul R S]
    (χ : J → T →ₐ[R] S) (hsep : ∀ a b : T, (∀ j, χ j a = χ j b) → a=b)
    (π : J → G →* (M S)ˣ) (hc : ∀ j, Continuous (π j))
    (d : G → R) (hd : ∀ j g, (π j g).val.det = algebraMap R S (d g))
    (deck : G) (hone : d deck=1)
    (F : I → G) (v : I → T) (w : I → R)
    (hv : ∀ j i, χ j (v i) = algebraMap R S (w i) * (π j (F i)).val.trace) :
    ∃ (ι : T →+* (J → S)) (σ : G →* (M (J → S))ˣ),
      Function.Injective ι ∧ Continuous ι ∧ Continuous σ ∧
      (∀ g, ∃ x : R, (σ g).val.det = ι (algebraMap R T x)) ∧
      (σ deck).val.det = 1 ∧
      ∀ i, ι (v i) = ι (algebraMap R T (w i)) * (σ (F i)).val.trace := by
  refine ⟨(joint χ).toRingHom, productRep π, joint_injective χ hsep, finite_continuous _,
    productRep_continuous π hc, ?_, ?_, ?_⟩
  · intro g
    refine ⟨d g, ?_⟩
    funext j
    rw [productRep_det,hd]
    exact ((χ j).commutes _).symm
  · funext j
    rw [productRep_det,hd,hone,map_one]
    rfl
  · intro i
    funext j
    change χ j (v i) = χ j (algebraMap R T (w i)) * (productRep π (F i)).val.trace j
    rw [productRep_trace,(χ j).commutes,hv]


theorem continuous_trace [TopologicalSpace G] [TopologicalSpace S] [ContinuousAdd S]
    (σ : G →* (M S)ˣ) (hσ : Continuous σ) :
    Continuous fun g => (σ g).val.trace :=
  (Units.continuous_val.comp hσ).matrix_trace

/-- The family and the old system jointly produce all the trace data
needed to specialize the full operator algebra at any precision. -/
theorem of_family_dense [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R]
    [TopologicalSpace G] [Module.Finite R T] [TopologicalSpace T] [T2Space T]
    [ContinuousAdd T] [ContinuousSMul R T] [TopologicalSpace S] [T2Space S]
    [ContinuousAdd S] [ContinuousSMul R S]
    (χ : J → T →ₐ[R] S) (hsep : ∀ a b : T, (∀ j, χ j a = χ j b) → a=b)
    (π : J → G →* (M S)ˣ) (hc : ∀ j, Continuous (π j))
    (d : G → R) (hd : ∀ j g, (π j g).val.det = algebraMap R S (d g))
    (deck : G) (hone : d deck=1)
    (aug : T →ₐ[R] R) (ρ : G →* (M R)ˣ) (hcρ : Continuous fun g => (ρ g).val.trace)
    (F : I → G) (hdense : Dense {g | ∃ i, IsConj (F i) g})
    (v : I → T) (w : I → R) (hw : ∀ i, IsUnit (w i))
    (hv : ∀ j i, χ j (v i) = algebraMap R S (w i) * (π j (F i)).val.trace)
    (hold : ∀ i, aug (v i) = w i * (ρ (F i)).val.trace) :
    ∃ (ι : T →+* (J → S)) (σ : G →* (M (J → S))ˣ) (τ : G → T),
      Function.Injective ι ∧ Continuous τ ∧ (∀ g, ι (τ g) = (σ g).val.trace) ∧
      (∀ g, aug (τ g) = (ρ g).val.trace) ∧
      (∀ g, ∃ x : R, (σ g).val.det = ι (algebraMap R T x)) ∧
      (σ deck).val.det = 1 ∧ ∀ i, v i = w i • τ (F i) := by
  obtain ⟨ι,σ,hi,hι,hσ,hdet,hdeck,ht⟩ := of_family χ hsep π hc d hd deck hone F v w hv
  obtain ⟨τ,hτ,hg,ha,hw'⟩ := of_dense_frobenius ι hi hι aug σ ρ
    (continuous_trace σ hσ) hcρ F hdense v w hw ht hold
  exact ⟨ι,σ,τ,hi,hτ,hg,ha,hdet,hdeck,hw'⟩

end BinaryHecke.TraceLift
