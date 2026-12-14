import BinaryHecke.Duality
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.LocalRing.Module

/-!
# Coefficient separation modulo the maximal ideal and scalar extension

The duality criterion over a local ring is obtained by Nakayama's lemma
from separation over its residue field. The resulting perfect pairing works
over arbitrary coefficient algebras, including nonreduced prime-power quotients.
We do not require faithful action of the original algebra on the reduced module.
-/

noncomputable section

namespace BinaryHecke.Duality

open Module TensorProduct

variable {R T A S V I : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup S] [Module R S] [Free R S] [Module.Finite R S] [AddCommGroup V]
  [Module R V]

section Nakayama

open IsLocalRing
variable [IsLocalRing R]

variable [Module (ResidueField R) V] [IsScalarTower R (ResidueField R) V]

/-- A family separating the residue module spans the full integral dual. -/
theorem span_of_residue (a : I → Module.Dual R S) {p : S →ₗ[R] V}
    (hp : IsBaseChange (ResidueField R) p)
    (hsep : ∀ y : V, (∀ i, hp.toDual (a i) y = 0) → y = 0) :
    Submodule.span R (Set.range a) = ⊤ := by
  let E := hp.dual.equiv.restrictScalars R
  let : Module.Finite (ResidueField R) V := Module.Finite.of_basis (hp.basis (Free.chooseBasis R S))
  have hs := span_of_separating (fun i => hp.toDual (a i)) hsep
  apply map_tensorProduct_mk_eq_top.mp
  apply (Submodule.map_eq_top_iff (e := E)).mp
  rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
  have he : (E.toLinearMap ∘ (TensorProduct.mk R (ResidueField R) (Dual R S) 1 ∘ a)) =
      fun i => hp.toDual (a i) := by
    funext i
    change hp.dual.equiv (1 ⊗ₜ[R] a i) = _
    rw [hp.dual.equiv_tmul, one_smul]
  rw [he, ← Submodule.restrictScalars_span R (ResidueField R) residue_surjective,
    Submodule.restrictScalars_eq_top_iff]
  exact hs

/-- Equivalent version allowing the reduced coefficient maps to be supplied
directly, with only a compatibility check on reductions of integral vectors. -/
theorem span_of_residue_maps (a : I → Module.Dual R S) {p : S →ₗ[R] V}
    (hp : IsBaseChange (ResidueField R) p) (b : I → Module.Dual (ResidueField R) V)
    (hcompat : ∀ i x, b i (p x) = algebraMap R (ResidueField R) (a i x))
    (hsep : ∀ y : V, (∀ i, b i y = 0) → y = 0) :
    Submodule.span R (Set.range a) = ⊤ := by
  have he (i : I) : b i = hp.toDual (a i) := by
    apply hp.algHom_ext
    intro x
    rw [hcompat, hp.toDual_comp_apply]
  apply span_of_residue a hp
  intro y hy
  exact hsep y (by intro i; rw [he]; exact hy i)

variable {J : Type*} [Module T S] [IsScalarTower R T S] [FaithfulSMul T S]

/-- The integral consequences of coefficient separation. Here `v` denotes
the basic operators, and `u` the operators indexed by bounded divisors. -/
structure IntegralData (w : S →ₗ[R] R) (u : I → T) (v : J → T) : Prop where
  dual : Function.Bijective (pair R T w).flip
  perfect : Function.Bijective (pair R T w)
  finite : Module.Finite R T
  free : Module.Free R T
  span : Submodule.span R (Set.range u) = ⊤
  adjoin : Algebra.adjoin R (Set.range v) = ⊤

/-- Integral coefficient identities up to unit factors and separation after
reduction give all the integral pairing and generation conclusions at once. -/
theorem operators_of_residue_maps (w : S →ₗ[R] R) (u : I → T) (v : J → T)
    (hu : ∀ i, u i ∈ Algebra.adjoin R (Set.range v))
    (a : I → Dual R S) (c : I → R) (hc : ∀ i, IsUnit (c i))
    (hvalue : ∀ i x, w (u i • x) = c i * a i x)
    {p : S →ₗ[R] V} (hp : IsBaseChange (ResidueField R) p)
    (b : I → Dual (ResidueField R) V)
    (hcompat : ∀ i x, b i (p x) = algebraMap R (ResidueField R) (a i x))
    (hsep : ∀ y : V, (∀ i, b i y = 0) → y = 0) : IntegralData w u v := by
  have hs := span_of_residue_maps a hp b hcompat hsep
  have hspan : Submodule.span R (Set.range (fun i => (pair R T w).flip (u i))) = ⊤ := by
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨r, hr⟩ := (hc i).exists_left_inv
    have he : a i = r • (pair R T w).flip (u i) := by
      ext x
      change a i x = r * w (u i • x)
      rw [hvalue, ← mul_assoc, hr, one_mul]
    rw [he]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨i, rfl⟩)
  have hd := operators_bijective_of_span w u hspan
  let E := (LinearEquiv.ofBijective (pair R T w).flip hd).symm
  refine ⟨hd, pair_bijective_of_span w u hspan, Module.Finite.equiv E,
    Module.Free.of_equiv E, operators_span w u hspan, ?_⟩
  apply top_unique
  rw [← operators_adjoin w u hspan]
  exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hu i)

end Nakayama

section Change

variable [CommRing A] [Algebra R A] [Module A V] [IsScalarTower R A V]
  [Module T S] [IsScalarTower R T S] [Module T V] [IsScalarTower R T V]
  [SMulCommClass T A V]

/-- The usual tensor-Hom adjunction specialized to scalar-valued functions. -/
def restrictDual (R T A : Type*) [CommRing R] [CommRing T] [Algebra R T]
    [CommRing A] [Algebra R A] :
    Dual A (A ⊗[R] T) ≃ₗ[A] (T →ₗ[R] A) :=
  (AlgebraTensorModule.lift.equiv R A A A T A).symm.trans
    (LinearMap.ringLmapEquivSelf A A (T →ₗ[R] A))

@[simp] theorem restrictDual_apply (f : Dual A (A ⊗[R] T)) (t : T) :
    restrictDual R T A f t = f (1 ⊗ₜ[R] t) := rfl

/-- Base change of a perfect pairing. The operator algebra on the left of
the integral pairing is not replaced by its image modulo the new modulus. -/
theorem pair_bijective_baseChange (w : S →ₗ[R] R)
    (hdual : Function.Bijective (pair R T w).flip) {p : S →ₗ[R] V}
    (hp : IsBaseChange A p) (w' : V →ₗ[A] A)
    (hact : ∀ (t : T) (x : S), t • p x = p (t • x))
    (hw : ∀ x, w' (p x) = algebraMap R A (w x)) :
    Function.Bijective (pair R T w') := by
  let : Module.Finite A V := Module.Finite.of_basis (hp.basis (Free.chooseBasis R S))
  let : Free A V := Free.of_basis (hp.basis (Free.chooseBasis R S))
  let L := LinearEquiv.ofBijective (pair R T w).flip hdual
  let E : A ⊗[R] T ≃ₗ[A] Dual A V :=
    (LinearEquiv.baseChange R A T (Dual R S) L).trans hp.toDualBaseChange
  let P := ((Module.evalEquiv A V).trans E.dualMap).trans (restrictDual R T A)
  have he : pair R T w' = P.toLinearMap := by
    apply hp.algHom_ext
    intro x
    ext t
    change w' (t • p x) = E (1 ⊗ₜ[R] t) (p x)
    rw [hact, hw]
    simp only [E, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      hp.toDualBaseChange_tmul, one_mul]
    rfl
  rw [he]
  exact P.bijective

end Change

end BinaryHecke.Duality

