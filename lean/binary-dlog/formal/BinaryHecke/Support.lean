import BinaryHecke.SupportBasic
import BinaryHecke.Duality

/-!
# Restricting the finite equations to a cusp lattice

The difference of two operators kills constant terms. Its eigenvalue is a
unit. Applying that difference to an eigenvector, or to a tangent vector
after subtracting the derivative times the eigenvector, puts the solution
in the image of the reduced cusp lattice.

All support rows, including the neighbors outside the unknown support,
are tested in the same module. This argument needs no saturation assertion
for a kernel of constant-term equations after reduction.
-/

noncomputable section

namespace BinaryHecke.Support

variable {A V W Z I : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup Z] [Module A Z]
  {R T S : Type*} [CommRing R] [CommRing T] [Algebra R T] [Algebra R A]
  [AddCommGroup S] [Module A S] [Module T S]

/-- The action on the reduced cusp lattice `S` agrees with the support rows.
The two operators in `killer` have a unit difference of eigenvalues. -/
structure Realization (D : Frame A V W Z I) (w : S →ₗ[A] A)
    (χ : T →ₐ[R] A) (v : I → T) where
  incl : S →ₗ[A] V
  injective : Function.Injective incl
  extended : Function.Injective D.extend
  sign : ∀ f, D.sign (incl f) = 0
  coeff : ∀ f, D.coeff (incl f) = w f
  eigenvalues : ∀ i, D.eig i = χ (v i)
  action : ∀ i f, D.op i (incl f) = D.extend (incl (v i • f))
  killer : ∃ i j, IsUnit (D.eig i - D.eig j) ∧
    ∀ x, D.sign x = 0 → ∃ y, D.op i x - D.op j x = D.extend (incl y)

namespace Realization

variable {D : Frame A V W Z I} {w : S →ₗ[A] A} {χ : T →ₐ[R] A} {v : I → T}
  (E : Realization D w χ v)

theorem normalized_iff (f : S) :
    Normalized D (E.incl f) ↔ Duality.Normalized w χ v f := by
  constructor
  · rintro ⟨_, hc, he⟩
    refine ⟨(E.coeff f).symm.trans hc, ?_⟩
    intro i
    apply E.injective
    apply E.extended
    rw [← E.action, he, E.eigenvalues, map_smul, map_smul]
  · rintro ⟨hc, he⟩
    refine ⟨E.sign f, (E.coeff f).trans hc, ?_⟩
    intro i
    rw [E.action, he, map_smul, map_smul, E.eigenvalues]

theorem tangent_iff (f g : S) (a : I → A) :
    Tangent D (E.incl f) (E.incl g) a ↔ Duality.Tangent w χ v f g a := by
  constructor
  · rintro ⟨_, hc, he⟩
    refine ⟨(E.coeff g).symm.trans hc, ?_⟩
    intro i
    apply E.injective
    apply E.extended
    rw [map_sub, map_sub, ← E.action, map_smul, map_smul, map_smul, map_smul,
      ← E.eigenvalues, he]
  · rintro ⟨hc, he⟩
    refine ⟨E.sign g, (E.coeff g).trans hc, ?_⟩
    intro i
    rw [E.action, E.eigenvalues, ← map_smul, ← map_smul, ← map_sub, ← map_sub,
      he, map_smul, map_smul]

/-- Divide a scalar multiple known to lie in the image by a unit. -/
theorem preimage_of_unit (x : V) {a : A} (ha : IsUnit a) (g : S)
    (hg : D.extend (E.incl g) = a • D.extend x) : ∃ f, E.incl f = x := by
  obtain ⟨b,hb⟩ := ha.exists_left_inv
  refine ⟨b • g, E.extended ?_⟩
  rw [map_smul, map_smul, hg, ← mul_smul, hb, one_smul]

/-- Every normalized solution comes from a unique cusp vector. -/
theorem normalized_preimage {x : V} (hx : Normalized D x) :
    ∃! f, E.incl f = x := by
  obtain ⟨i,j,hu,hk⟩ := E.killer
  obtain ⟨g,hg⟩ := hk x hx.1
  rw [hx.2.2, hx.2.2, ← sub_smul] at hg
  obtain ⟨f,hf⟩ := E.preimage_of_unit x hu g hg.symm
  exact ⟨f, hf, fun f' hf' => E.injective (hf'.trans hf.symm)⟩

/-- The derivative term in the difference of the two rows is subtracted
inside the lattice before division by the unit. -/
theorem tangent_preimage {f : S} {y : V} {a : I → A} (hy : Tangent D (E.incl f) y a) :
    ∃! g, E.incl g = y := by
  obtain ⟨i,j,hu,hk⟩ := E.killer
  obtain ⟨z,hz⟩ := hk y hy.1
  have hh : D.extend (E.incl (z - (a i - a j) • f)) =
      (D.eig i - D.eig j) • D.extend y := by
    rw [map_sub, map_sub, ← hz, map_smul, map_smul, sub_smul, sub_smul,
      sub_eq_iff_eq_add.mp (hy.2.2 i), sub_eq_iff_eq_add.mp (hy.2.2 j)]
    abel
  obtain ⟨g,hg⟩ := E.preimage_of_unit y hu _ hh
  exact ⟨g, hg, fun g' hg' => E.injective (hg'.trans hg.symm)⟩

variable [SMulCommClass T A S]

/-- Restriction to the finite rows preserves all derivative coordinates. -/
def directionsMap (f : S) :
    Duality.directions w χ v f →ₗ[A] directions D (E.incl f) where
  toFun p := ⟨(E.incl p.val.1, p.val.2), (E.tangent_iff _ _ _).mpr p.property⟩
  map_add' := by
    intro p q
    apply Subtype.ext
    exact Prod.ext (map_add E.incl p.val.1 q.val.1) rfl
  map_smul' := by
    intro a p
    apply Subtype.ext
    exact Prod.ext (map_smul E.incl a p.val.1) rfl

theorem directionsMap_bijective (f : S) : Function.Bijective (E.directionsMap f) := by
  constructor
  · intro p q he
    have h : (E.incl p.val.1, p.val.2) = (E.incl q.val.1, q.val.2) :=
      congrArg Subtype.val he
    have h₂ := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext (E.injective (congrArg Prod.fst h)) h₂)
  · rintro ⟨⟨y,a⟩,hy⟩
    change Tangent D (E.incl f) y a at hy
    obtain ⟨g,hg⟩ := (E.tangent_preimage hy).exists
    subst y
    exact ⟨⟨(g,a), (E.tangent_iff f g a).mp hy⟩, rfl⟩

/-- The two homogeneous linear systems have the same module of solutions. -/
def directionsEquiv (f : S) :
    Duality.directions w χ v f ≃ₗ[A] directions D (E.incl f) :=
  LinearEquiv.ofBijective (E.directionsMap f) (E.directionsMap_bijective f)

@[simp] theorem directionsEquiv_snd (f : S) (p : Duality.directions w χ v f) :
    (E.directionsEquiv f p).val.2 = p.val.2 := rfl

@[simp] theorem directionsEquiv_symm_snd (f : S) (p : directions D (E.incl f)) :
    ((E.directionsEquiv f).symm p).val.2 = p.val.2 := by
  rw [← E.directionsEquiv_snd f ((E.directionsEquiv f).symm p),
    LinearEquiv.apply_symm_apply]

variable [Module R S] [IsScalarTower R T S] [IsScalarTower R A S]

include E in
/-- Existence and uniqueness for the actual rows tested by the algorithm. -/
theorem normalized_existsUnique (hp : Function.Bijective (Duality.pair R T w))
    (hv : Algebra.adjoin R (Set.range v) = ⊤) : ∃! x, Normalized D x := by
  obtain ⟨f,hf,hu⟩ := Duality.normalized_existsUnique w χ v hp hv
  refine ⟨E.incl f, (E.normalized_iff f).mpr hf, ?_⟩
  intro x hx
  obtain ⟨g, rfl⟩ := (E.normalized_preimage hx).exists
  rw [hu g ((E.normalized_iff g).mp hx)]

/-- The solution module on the finite support computes precisely the
derivations of the integral operator algebra with values in `A`. -/
def tangentEquiv (hp : Function.Bijective (Duality.pair R T w))
    (hv : Algebra.adjoin R (Set.range v) = ⊤)
    {f : S} (hf : Duality.Normalized w χ v f) :
    directions D (E.incl f) ≃ₗ[A] Duality.derivations χ :=
  (E.directionsEquiv f).symm.trans (Duality.tangentEquiv w χ v hp hv hf)

theorem tangentEquiv_generator (hp : Function.Bijective (Duality.pair R T w))
    (hv : Algebra.adjoin R (Set.range v) = ⊤)
    {f : S} (hf : Duality.Normalized w χ v f)
    (p : directions D (E.incl f)) (i : I) :
    (E.tangentEquiv hp hv hf p).val (v i) = p.val.2 i := by
  rw [tangentEquiv, LinearEquiv.trans_apply, Duality.tangentEquiv_generator,
    E.directionsEquiv_symm_snd]

include E in
/-- This version takes an arbitrary normalized solution of the finite
equations, without requiring a chosen cusp preimage. -/
theorem exists_tangentEquiv (hp : Function.Bijective (Duality.pair R T w))
    (hv : Algebra.adjoin R (Set.range v) = ⊤) {x : V} (hx : Normalized D x) :
    ∃ e : directions D x ≃ₗ[A] Duality.derivations χ,
      ∀ p i, (e p).val (v i) = p.val.2 i := by
  obtain ⟨f,rfl⟩ := (E.normalized_preimage hx).exists
  have hf := (E.normalized_iff f).mp hx
  exact ⟨E.tangentEquiv hp hv hf, E.tangentEquiv_generator hp hv hf⟩

end Realization

end BinaryHecke.Support
