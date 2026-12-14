import BinaryHecke.Cotangent
import BinaryHecke.Duality
import BinaryHecke.Reduction

/-!
# Normalized Hecke eigenvectors and their tangent equations

The integral congruence controls the length of the cyclic tangent module.
Together with the perfect pairing it gives a free rank-one solution module
over the entire coefficient algebra. Every generator can be used for the
residual Galois test, even if no specific generator is chosen in advance.
-/

noncomputable section

namespace BinaryHecke.RankOne

open BinaryHecke.Duality

variable {R T A B : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- In a free module of rank one, a unit value under any linear form
certifies that the vector is a basis. -/
theorem basis_of_unit {M : Type*} [AddCommGroup M] [Module A M]
    (e : M ≃ₗ[A] A) (l : M →ₗ[A] A) (x : M) (hu : IsUnit (l x)) (y : M) :
    ∃! a : A, a • x = y := by
  have hx : e x • e.symm 1 = x := by
    apply e.injective
    rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
  have hunit : IsUnit (e x) := by
    apply isUnit_of_mul_isUnit_left (y := l (e.symm 1))
    rw [← smul_eq_mul, ← map_smul, hx]
    exact hu
  obtain ⟨b, hb⟩ := hunit.exists_left_inv
  refine ⟨e y * b, e.injective ?_, fun c hc => hunit.mul_right_cancel ?_⟩
  · rw [map_smul, smul_eq_mul, mul_assoc, hb, mul_one]
  · rw [mul_assoc, hb, mul_one, ← smul_eq_mul, ← map_smul, hc]

section Systems

variable {S I : Type*} [AddCommGroup S]
  [Module R S] [Module T S] [Module A S] [IsScalarTower R T S]
  [IsScalarTower R A S] [SMulCommClass T A S]

/-- Transport the actual generator returned by the linear solver. -/
theorem derivative_generator (w : S →ₗ[A] A) (χ : T →ₐ[R] A) (v : I → T)
    (hp : Function.Bijective (pair R T w)) (hv : Algebra.adjoin R (Set.range v) = ⊤)
    {f : S} (hf : Normalized w χ v f) (p : directions w χ v f)
    (hgen : ∀ q : directions w χ v f, ∃ a : A, a • p = q)
    (δ : derivations χ) :
    ∃ a : A, a • tangentEquiv w χ v hp hv hf p = δ := by
  let e := tangentEquiv w χ v hp hv hf
  obtain ⟨a, ha⟩ := hgen (e.symm δ)
  exact ⟨a, (e.map_smul a p).symm.trans ((congrArg e ha).trans (e.apply_symm_apply δ))⟩

variable (k : Type*) [Field k] [Algebra R k] [IsNoetherianRing R] [Module.Finite R T]
  (w : S →ₗ[A] A) (aug : T →ₐ[R] R) (v : I → T)
  (hp : Function.Bijective (pair R T w)) (hv : Algebra.adjoin R (Set.range v) = ⊤)
  (hs : Function.Surjective (algebraMap R k))
  (hj : RingHom.ker (algebraMap R k) ≤ (⊥ : Ideal R).jacobson)
  (hdim : Module.finrank k (derivations ((Algebra.ofId R k).comp aug)) ≤ 1)
  (hcong : ∀ t ∈ Module.annihilator T (Cotangent.I aug), algebraMap R A (aug t) = 0)

include hp hv hs hj hdim hcong

/-- The tangent system for any normalized solution is free of rank one. -/
theorem tangent_rank_one {f : S}
    (hf : Normalized w ((Algebra.ofId R A).comp aug) v f) :
    Nonempty (directions w ((Algebra.ofId R A).comp aug) v f ≃ₗ[A] A) := by
  obtain ⟨e⟩ := Cotangent.rank_one k A aug hs hj hdim hcong
  exact ⟨(tangentEquiv w _ v hp hv hf).trans e⟩

/-- The two systems can be solved in order. The first solution is unique
and the second solution space is a free copy of the coefficient ring. -/
theorem normalized_rank_one :
    ∃! f : S, Normalized w ((Algebra.ofId R A).comp aug) v f ∧
      Nonempty (directions w ((Algebra.ofId R A).comp aug) v f ≃ₗ[A] A) := by
  obtain ⟨f, hf, huniq⟩ := normalized_existsUnique w ((Algebra.ofId R A).comp aug) v hp hv
  exact ⟨f, ⟨hf, tangent_rank_one k w aug v hp hv hs hj hdim hcong hf⟩,
    fun g hg => huniq g hg.1⟩

/-- One operator in the augmentation ideal gives a scalar coordinate
on all solutions. The solver need not find this operator. -/
theorem tangent_coordinate {f : S}
    (hf : Normalized w ((Algebra.ofId R A).comp aug) v f) :
    ∃ x : T, aug x = 0 ∧
      ∃ e : directions w ((Algebra.ofId R A).comp aug) v f ≃ₗ[A] A,
        ∀ p, e p = w (x • p.val.1) := by
  obtain ⟨x, hx, he⟩ := Cotangent.simultaneous_generator k aug hs hj hdim
  obtain ⟨e, he⟩ := he A hcong
  exact ⟨x, hx, (tangentEquiv w _ v hp hv hf).trans e, fun p => he _⟩

/-- Fixing this coordinate also fixes both the vector and every listed
derivative in the second system. -/
theorem tangent_unique {f : S}
    (hf : Normalized w ((Algebra.ofId R A).comp aug) v f) :
    ∃ x : T, aug x = 0 ∧ ∀ a : A, ∃! p : directions w ((Algebra.ofId R A).comp aug) v f,
      w (x • p.val.1) = a := by
  obtain ⟨x, hx, e, he⟩ := tangent_coordinate k w aug v hp hv hs hj hdim hcong hf
  refine ⟨x, hx, fun a => ⟨e.symm a, ?_, fun p hp' => e.injective ?_⟩⟩
  · exact (he (e.symm a)).symm.trans (e.apply_symm_apply a)
  · rw [e.apply_symm_apply, he, hp']

variable {f : S} (hf : Normalized w ((Algebra.ofId R A).comp aug) v f)
  (p : directions w ((Algebra.ofId R A).comp aug) v f)
  (hgen : ∀ q : directions w ((Algebra.ofId R A).comp aug) v f, ∃ a : A, a • p = q)

include hf hgen

/-- An arbitrary generator has a derivative attaining a unit. -/
theorem generator_unit :
    ∃ x : T, aug x = 0 ∧ IsUnit ((tangentEquiv w _ v hp hv hf p).val x) :=
  Cotangent.generator_unit k A aug hs hj hdim hcong _
    (derivative_generator w _ v hp hv hf p hgen)

omit [Algebra R B] in
/-- An arbitrary generator supplies the nonvanishing witness used by
the inertia test. The coefficient ring map need not be injective. -/
theorem generator_not_zero [Nontrivial B] (red : A →+* B) :
    ∃ x : T, aug x = 0 ∧ red ((tangentEquiv w _ v hp hv hf p).val x) ≠ 0 :=
  Cotangent.generator_not_zero k A aug hs hj hdim hcong _
    (derivative_generator w _ v hp hv hf p hgen) red

/-- The reduced derivative itself is nonzero. -/
theorem generator_residual [Nontrivial B] (red : A →ₐ[R] B) :
    reduce red (tangentEquiv w _ v hp hv hf p) ≠ 0 :=
  reduce_ne_zero red _ (generator_not_zero k w aug v hp hv hs hj hdim hcong hf p hgen
    red.toRingHom)

/-- Every derivative after a coefficient change is a unique multiple of
the derivative obtained from the original generator. -/
theorem generator_basis (red : A →ₐ[R] B)
    (ε : derivations ((Algebra.ofId R B).comp aug)) :
    ∃! b : B, b • reduce red (tangentEquiv w _ v hp hv hf p) = ε := by
  have hc : ∀ t ∈ Module.annihilator T (Cotangent.I aug), algebraMap R B (aug t) = 0 := by
    intro t ht
    rw [← red.commutes, hcong t ht, map_zero]
  obtain ⟨e⟩ := Cotangent.rank_one k B aug hs hj hdim hc
  obtain ⟨x, _, hu⟩ := generator_unit k w aug v hp hv hs hj hdim hcong hf p hgen
  let l : derivations ((Algebra.ofId R B).comp aug) →ₗ[B] B :=
    { toFun := fun δ => δ.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact basis_of_unit e l _ (hu.map red) ε

/-- At least one derivative on the specified algebra generators remains
nonzero. This can be read directly from the scalar part of the solution. -/
theorem generator_detected [Nontrivial B] (red : A →ₐ[R] B) :
    ∃ i : I, red (p.val.2 i) ≠ 0 := by
  by_contra! h
  apply generator_residual k w aug v hp hv hs hj hdim hcong hf p hgen red
  apply derivation_eq_zero v hv
  intro i
  rw [reduce_apply, tangentEquiv_generator, h i]

/-- When nonzero residue detects units, a listed scalar derivative is
itself a unit. -/
theorem generator_unit_coordinate [Nontrivial B] (red : A →ₐ[R] B)
    (hunit : ∀ a : A, red a ≠ 0 → IsUnit a) :
    ∃ i : I, IsUnit (p.val.2 i) := by
  obtain ⟨i, hi⟩ := generator_detected k w aug v hp hv hs hj hdim hcong hf p hgen red
  exact ⟨i, hunit _ hi⟩

end Systems

end BinaryHecke.RankOne
