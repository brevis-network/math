import BinaryHecke.Derivations
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# Perfect coefficient pairings and the cotangent eigensystem

Take an algebra of operators `T` over `R` acting on a module `S`. The scalars of
`S` may be any `R`-algebra `A`, including a quotient. If the coefficient
functional induces a perfect pairing, the simultaneous eigenvector is
uniquely determined by its normalization. The vectors satisfying the first
variation of the eigenvector equations, together with their scalar
variations, form a module canonically isomorphic to scalar-valued derivations.

Only a generating set of operators is needed in either linear system.
-/

noncomputable section

namespace BinaryHecke.Duality

variable {R T A S I : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [CommRing A] [Algebra R A] [AddCommGroup S]
  [Module R S] [Module T S] [Module A S] [IsScalarTower R T S]
  [IsScalarTower R A S] [SMulCommClass T A S]

variable (R T) in
/-- Evaluating the distinguished coefficient after applying every operator. -/
def pair (w : S →ₗ[A] A) : S →ₗ[A] (T →ₗ[R] A) where
  toFun f := {
    toFun := fun t => w (t • f)
    map_add' := by intro t u; rw [add_smul, map_add]
    map_smul' := by intro a t; rw [smul_assoc, w.map_smul_of_tower]; rfl }
  map_add' := by
    intro f g
    ext t
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, smul_add, map_add]
  map_smul' := by
    intro a f
    ext t
    change w (t • a • f) = a • w (t • f)
    rw [smul_comm, map_smul]

@[simp] theorem pair_apply (w : S →ₗ[A] A) (f : S) (t : T) :
    pair R T w f t = w (t • f) := rfl

theorem pair_action (w : S →ₗ[A] A) (f : S) (t u : T) :
    pair R T w (u • f) t = pair R T w f (t*u) := by
  simp only [pair_apply, mul_smul]

/-- Normalization and the eigenvector equations on a set of generators. -/
def Normalized (w : S →ₗ[A] A) (χ : T →ₐ[R] A) (v : I → T) (f : S) : Prop :=
  w f = 1 ∧ ∀ i, v i • f = χ (v i) • f

/-- Eigenvector equations on generators imply all the equations. -/
theorem Normalized.eigen {w : S →ₗ[A] A} {χ : T →ₐ[R] A} {v : I → T} {f : S}
    (hf : Normalized w χ v f) (hv : Algebra.adjoin R (Set.range v) = ⊤) (t : T) :
    t • f = χ t • f := by
  have ht : t ∈ Algebra.adjoin R (Set.range v) := by rw [hv]; trivial
  refine Algebra.adjoin_induction (p := fun x _ => x • f = χ x • f)
    ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨i, rfl⟩
    exact hf.2 i
  · intro r
    rw [χ.commutes, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
  · intro x y _ _ hx hy
    rw [map_add, add_smul, add_smul, hx, hy]
  · intro x y _ _ hx hy
    rw [mul_smul, hy, smul_comm x, hx, map_mul, mul_comm (χ x), mul_smul]

theorem Normalized.pair_eq {w : S →ₗ[A] A} {χ : T →ₐ[R] A} {v : I → T} {f : S}
    (hf : Normalized w χ v f) (hv : Algebra.adjoin R (Set.range v) = ⊤) :
    pair R T w f = χ.toLinearMap := by
  ext t
  rw [pair_apply, hf.eigen hv, map_smul, hf.1, smul_eq_mul, mul_one, AlgHom.toLinearMap_apply]

/-- Applying the pairing sends a normalized eigensystem exactly to its character. -/
theorem normalized_iff (w : S →ₗ[A] A) (χ : T →ₐ[R] A) (v : I → T)
    (hp : Function.Injective (pair R T w)) (hv : Algebra.adjoin R (Set.range v) = ⊤)
    (f : S) : Normalized w χ v f ↔ pair R T w f = χ.toLinearMap := by
  refine ⟨fun hf => hf.pair_eq hv, ?_⟩
  intro h
  constructor
  · have he := DFunLike.congr_fun h 1
    simpa using he
  · intro i
    apply hp
    ext t
    rw [pair_action, map_smul, LinearMap.smul_apply, h]
    simp only [AlgHom.toLinearMap_apply, map_mul, smul_eq_mul, mul_comm (χ t)]

/-- A perfect pairing supplies a unique normalized eigenvector, with no
restriction on zero divisors in the coefficient algebra. -/
theorem normalized_existsUnique (w : S →ₗ[A] A) (χ : T →ₐ[R] A) (v : I → T)
    (hp : Function.Bijective (pair R T w)) (hv : Algebra.adjoin R (Set.range v) = ⊤) :
    ∃! f : S, Normalized w χ v f := by
  obtain ⟨f, hf⟩ := hp.surjective χ.toLinearMap
  exact ⟨f, (normalized_iff w χ v hp.injective hv f).mpr hf,
    fun g hg => hp.injective (((normalized_iff w χ v hp.injective hv g).mp hg).trans hf.symm)⟩


section Generators

/-- An individual variation vector and its listed scalar derivatives. -/
def Tangent (w : S →ₗ[A] A) (χ : T →ₐ[R] A) (v : I → T) (f g : S) (a : I → A) : Prop :=
  w g = 0 ∧ ∀ i, v i • g - χ (v i) • g = a i • f

/-- It suffices to check the Leibniz rule with the second factor a generator. -/
theorem derivation_of_generators (χ : T →ₐ[R] A) (v : I → T)
    (hv : Algebra.adjoin R (Set.range v) = ⊤)
    (δ : T →ₗ[R] A) (h₁ : δ 1 = 0)
    (hgen : ∀ i x, δ (x * v i) = χ x * δ (v i) + χ (v i) * δ x) :
    IsDerivation χ δ := by
  intro t u
  have hu : u ∈ Algebra.adjoin R (Set.range v) := by rw [hv]; trivial
  suffices h : ∀ x, δ (x * u) = χ x * δ u + χ u * δ x from h t
  refine Algebra.adjoin_induction
    (p := fun y _ => ∀ x, δ (x * y) = χ x * δ y + χ y * δ x) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i,rfl⟩
    exact hgen i
  · intro r x
    have hr : δ (algebraMap R T r) = 0 := by
      rw [← mul_one (algebraMap R T r), ← Algebra.smul_def, map_smul, h₁, smul_zero]
    rw [mul_comm x, ← Algebra.smul_def, map_smul, hr, χ.commutes, mul_zero, zero_add,
      Algebra.smul_def]
  · intro y z _ _ hy hz x
    rw [mul_add, map_add, hy, hz, map_add, map_add]
    ring
  · intro y z _ _ hy hz x
    rw [← mul_assoc, hz, hy, hz, map_mul, map_mul]
    ring

theorem Tangent.on_generator {w : S →ₗ[A] A} {χ : T →ₐ[R] A} {v : I → T}
    {f g : S} {a : I → A} (hg : Tangent w χ v f g a) (hf : Normalized w χ v f)
    (i : I) : pair R T w g (v i) = a i := by
  have he := congrArg w (hg.2 i)
  simpa only [map_sub, map_smul, hg.1, hf.1, smul_zero, sub_zero, smul_eq_mul,
    mul_one, mul_zero, pair_apply] using he

theorem Tangent.isDerivation {w : S →ₗ[A] A} {χ : T →ₐ[R] A} {v : I → T}
    {f g : S} {a : I → A} (hg : Tangent w χ v f g a) (hf : Normalized w χ v f)
    (hv : Algebra.adjoin R (Set.range v) = ⊤) : IsDerivation χ (pair R T w g) := by
  apply derivation_of_generators χ v hv
  · rw [pair_apply, one_smul, hg.1]
  · intro i t
    have hi := sub_eq_iff_eq_add.mp (hg.2 i)
    rw [hg.on_generator hf, pair_apply, pair_apply, mul_smul, hi, smul_add,
      smul_comm t (a i), smul_comm t (χ (v i)), hf.eigen hv, map_add, map_smul,
      map_smul, map_smul, hf.1]
    simp only [smul_eq_mul, mul_one, mul_comm (a i)]

end Generators

/-- Membership in the tangent system is equivalent to the derivation identity
and the prescribed values on the chosen generators. -/
theorem tangent_iff (w : S →ₗ[A] A) (χ : T →ₐ[R] A) (v : I → T)
    (hp : Function.Injective (pair R T w)) (hv : Algebra.adjoin R (Set.range v) = ⊤)
    {f : S} (hf : Normalized w χ v f) (g : S) (a : I → A) :
    Tangent w χ v f g a ↔
      IsDerivation χ (pair R T w g) ∧ ∀ i, pair R T w g (v i) = a i := by
  refine ⟨fun hg => ⟨hg.isDerivation hf hv, hg.on_generator hf⟩, ?_⟩
  rintro ⟨hδ, ha⟩
  constructor
  · simpa only [pair_apply, one_smul] using hδ.map_one_eq_zero
  · intro i
    apply hp
    ext t
    rw [map_sub, LinearMap.sub_apply, pair_action, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, hf.pair_eq hv, AlgHom.toLinearMap_apply,
      hδ t (v i), ha i, smul_eq_mul, smul_eq_mul]
    ring

/-- Every derivation gives one and only one variation vector in the prescribed
normalization. The right-hand sides are its generator values. -/
theorem tangent_existsUnique (w : S →ₗ[A] A) (χ : T →ₐ[R] A) (v : I → T)
    (hp : Function.Bijective (pair R T w)) (hv : Algebra.adjoin R (Set.range v) = ⊤)
    {f : S} (hf : Normalized w χ v f) {δ : T →ₗ[R] A} (hδ : IsDerivation χ δ) :
    ∃! g : S, pair R T w g = δ ∧ Tangent w χ v f g (fun i => δ (v i)) := by
  obtain ⟨g, h⟩ := hp.surjective δ
  refine ⟨g, ⟨h, ?_⟩, fun g' hg => hp.injective (hg.1.trans h.symm)⟩
  rw [tangent_iff w χ v hp.injective hv hf, h]
  exact ⟨hδ, fun _ => rfl⟩


section Equivalence

/-- Module of solutions of the normalized derivative equations. Keeping the
scalar coordinates records exactly the numbers accessible to the algorithm. -/
def directions (w : S →ₗ[A] A) (χ : T →ₐ[R] A) (v : I → T) (f : S) :
    Submodule A (S × (I → A)) where
  carrier := {p | Tangent w χ v f p.1 p.2}
  zero_mem' := by
    simp [Tangent]
  add_mem' := by
    rintro ⟨g,a⟩ ⟨g',a'⟩ hg hg'
    constructor
    · change w (g+g') = 0
      rw [map_add, hg.1, hg'.1, add_zero]
    · intro i
      change v i • (g+g') - χ (v i) • (g+g') = (a i + a' i) • f
      rw [smul_add, smul_add, add_smul, ← hg.2 i, ← hg'.2 i]
      abel
  smul_mem' := by
    rintro r ⟨g,a⟩ hg
    constructor
    · change w (r • g) = 0
      rw [map_smul, hg.1, smul_zero]
    · intro i
      change v i • r • g - χ (v i) • r • g = (r * a i) • f
      rw [smul_comm (v i) r, smul_comm (χ (v i)) r, ← smul_sub, hg.2 i, mul_smul]

omit [Module R S] [IsScalarTower R T S] [IsScalarTower R A S] in
@[simp] theorem mem_directions {w : S →ₗ[A] A} {χ : T →ₐ[R] A} {v : I → T}
    {f g : S} {a : I → A} :
    (g,a) ∈ directions w χ v f ↔ Tangent w χ v f g a := Iff.rfl

variable (w : S →ₗ[A] A) (χ : T →ₐ[R] A) (v : I → T)

/-- The coefficient of the operator applied to the varying vector. -/
def tangentMap (hv : Algebra.adjoin R (Set.range v) = ⊤)
    {f : S} (hf : Normalized w χ v f) :
    directions w χ v f →ₗ[A] derivations χ where
  toFun p := ⟨pair R T w p.val.1, Tangent.isDerivation p.property hf hv⟩
  map_add' := by
    intro p p'
    apply Subtype.ext
    exact map_add (pair R T w) p.val.1 p'.val.1
  map_smul' := by
    intro r p
    apply Subtype.ext
    exact map_smul (pair R T w) r p.val.1

theorem tangentMap_bijective
    (hp : Function.Bijective (pair R T w)) (hv : Algebra.adjoin R (Set.range v) = ⊤)
    {f : S} (hf : Normalized w χ v f) :
    Function.Bijective (tangentMap w χ v hv hf) := by
  constructor
  · intro p p' he
    have he' : pair R T w p.val.1 = pair R T w p'.val.1 :=
      congrArg Subtype.val he
    apply Subtype.ext
    apply Prod.ext (hp.injective he')
    funext i
    have h : Tangent w χ v f p.val.1 p.val.2 := p.property
    have h' : Tangent w χ v f p'.val.1 p'.val.2 := p'.property
    rw [← h.on_generator hf i, ← h'.on_generator hf i, he']
  · intro δ
    obtain ⟨g, he, hg⟩ :=
      (tangent_existsUnique w χ v hp hv hf (mem_derivations.mp δ.property)).exists
    exact ⟨⟨(g,fun i => δ.val (v i)), hg⟩, Subtype.ext he⟩

/-- The linear systems compute exactly the scalar-valued derivation module. -/
def tangentEquiv
    (hp : Function.Bijective (pair R T w)) (hv : Algebra.adjoin R (Set.range v) = ⊤)
    {f : S} (hf : Normalized w χ v f) :
    directions w χ v f ≃ₗ[A] derivations χ :=
  LinearEquiv.ofBijective (tangentMap w χ v hv hf) (tangentMap_bijective w χ v hp hv hf)

theorem tangentEquiv_apply
    (hp : Function.Bijective (pair R T w)) (hv : Algebra.adjoin R (Set.range v) = ⊤)
    {f : S} (hf : Normalized w χ v f) (p : directions w χ v f) (t : T) :
    (tangentEquiv w χ v hp hv hf p).val t = w (t • p.val.1) := rfl

theorem tangentEquiv_generator
    (hp : Function.Bijective (pair R T w)) (hv : Algebra.adjoin R (Set.range v) = ⊤)
    {f : S} (hf : Normalized w χ v f) (p : directions w χ v f) (i : I) :
    (tangentEquiv w χ v hp hv hf p).val (v i) = p.val.2 i :=
  Tangent.on_generator p.property hf i

end Equivalence


section Integral

variable [Module.IsReflexive R S]

/-- When individual coefficients span the dual, they separate all vectors. -/
theorem vectors_separated (w : S →ₗ[R] R) (u : I → T)
    (hspan : Submodule.span R (Set.range (fun i => (pair R T w).flip (u i))) = ⊤) :
    Function.Injective (pair R T w) := by
  intro f g he
  apply (Module.evalEquiv R S).injective
  ext L
  have hL : L ∈ Submodule.span R (Set.range (fun i => (pair R T w).flip (u i))) := by
    rw [hspan]
    exact Submodule.mem_top
  change L f = L g
  induction hL using Submodule.span_induction with
  | mem L h =>
    obtain ⟨i, rfl⟩ := h
    exact DFunLike.congr_fun he (u i)
  | zero => rfl
  | add _ _ _ _ he₁ he₂ => rw [LinearMap.add_apply, he₁, he₂, LinearMap.add_apply]
  | smul _ _ _ h => rw [LinearMap.smul_apply, h, LinearMap.smul_apply]

/-- The dual direction of the coefficient pairing is injective by commutativity
and faithful action. Surjectivity comes from the listed coefficients. -/
theorem operators_bijective_of_span [FaithfulSMul T S]
    (w : S →ₗ[R] R) (u : I → T)
    (hspan : Submodule.span R (Set.range (fun i => (pair R T w).flip (u i))) = ⊤) :
    Function.Bijective (pair R T w).flip := by
  constructor
  · intro t t' he
    apply eq_of_smul_eq_smul (α := S)
    intro f
    apply vectors_separated w u hspan
    ext z
    rw [pair_action, pair_action, mul_comm z t, mul_comm z t', ← pair_action,
      ← pair_action]
    exact DFunLike.congr_fun he (z • f)
  · apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hspan]
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨u i, rfl⟩)

/-- A faithful commutative action with a spanning set of coefficient functionals
gives the perfect pairing required above. This applies to finite free modules. -/
theorem pair_bijective_of_span [FaithfulSMul T S]
    (w : S →ₗ[R] R) (u : I → T)
    (hspan : Submodule.span R (Set.range (fun i => (pair R T w).flip (u i))) = ⊤) :
    Function.Bijective (pair R T w) := by
  let E := LinearEquiv.ofBijective (pair R T w).flip (operators_bijective_of_span w u hspan)
  exact ((Module.evalEquiv R S).trans E.dualMap).bijective

/-- The very same finite list spans the operator algebra as an `R`-module. -/
theorem operators_span [FaithfulSMul T S]
    (w : S →ₗ[R] R) (u : I → T)
    (hspan : Submodule.span R (Set.range (fun i => (pair R T w).flip (u i))) = ⊤) :
    Submodule.span R (Set.range u) = ⊤ := by
  let L := (pair R T w).flip
  have hinj := (operators_bijective_of_span w u hspan).injective
  have he : Submodule.map L (Submodule.span R (Set.range u)) = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact hspan
  apply Submodule.eq_top_iff'.mpr
  intro t
  have hm : L t ∈ Submodule.map L (Submodule.span R (Set.range u)) := by
    rw [he]
    exact Submodule.mem_top
  obtain ⟨t', ht', he'⟩ := hm
  rwa [← hinj he']

/-- In particular the list generates the Hecke algebra multiplicatively. -/
theorem operators_adjoin [FaithfulSMul T S]
    (w : S →ₗ[R] R) (u : I → T)
    (hspan : Submodule.span R (Set.range (fun i => (pair R T w).flip (u i))) = ⊤) :
    Algebra.adjoin R (Set.range u) = ⊤ := by
  have he : Submodule.span R (Set.range u) ≤ (Algebra.adjoin R (Set.range u)).toSubmodule :=
    Submodule.span_le.mpr (fun _ h => Algebra.subset_adjoin h)
  rw [operators_span w u hspan] at he
  exact top_unique (fun a _ => he (show a ∈ (⊤ : Submodule R T) from Submodule.mem_top))

end Integral

section Field

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.IsReflexive k V]

/-- Over the residue field, a separating list of coefficient functionals
automatically spans the dual. -/
theorem span_of_separating (a : I → Module.Dual k V)
    (hsep : ∀ x : V, (∀ i, a i x = 0) → x = 0) :
    Submodule.span k (Set.range a) = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro L hL
  obtain ⟨x, rfl⟩ := (Module.evalEquiv k V).surjective L
  have h : x = 0 := by
    apply hsep
    intro i
    exact (Submodule.mem_dualAnnihilator _).mp hL (a i) (Submodule.subset_span ⟨i, rfl⟩)
  rw [h, map_zero]

end Field


end BinaryHecke.Duality
