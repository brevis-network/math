import BinaryHecke.Derivations
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# Cotangent and congruence modules for a split augmentation

Let `aug : T →ₐ[R] R`, with kernel `I`. For a finite algebra over a
Noetherian base, a one-dimensional upper bound for residual derivations
forces the cotangent module to be cyclic. The annihilator of this module
then equals the image of the annihilator of `I` in `T`. We prove this with
the determinant trick, without assuming that `T` is local.

The final evaluation isomorphism is linear over the target algebra.
It is important to take the annihilator in the original algebra,
before changing the coefficient ring of derivations.
-/

noncomputable section

open scoped Pointwise
open BinaryHecke.Duality

namespace BinaryHecke.Cotangent

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]

/-- The augmentation ideal. -/
abbrev I (aug : T →ₐ[R] R) : Ideal T := RingHom.ker aug

/-- The cotangent module at the chosen point. -/
abbrev C (aug : T →ₐ[R] R) := (I aug).Cotangent

/-- Projection along the base ring into the augmentation ideal. -/
def proj (aug : T →ₐ[R] R) : T →ₗ[R] I aug :=
  (LinearMap.id - (Algebra.linearMap R T).comp aug.toLinearMap).codRestrict
    ((I aug).restrictScalars R) (fun t => by
      change aug (t - algebraMap R T (aug t)) = 0
      rw [map_sub, aug.commutes, Algebra.algebraMap_self_apply, sub_self])

@[simp] theorem coe_proj (aug : T →ₐ[R] R) (t : T) :
    (proj aug t : T) = t - algebraMap R T (aug t) := rfl

@[simp] theorem proj_mem (aug : T →ₐ[R] R) (x : I aug) :
    proj aug (x : T) = x := by
  apply Subtype.ext
  rw [coe_proj, RingHom.mem_ker.mp x.property, map_zero, sub_zero]

/-- The universal first-order difference. -/
def diff (aug : T →ₐ[R] R) : T →ₗ[R] C aug :=
  ((I aug).toCotangent.restrictScalars R).comp (proj aug)

@[simp] theorem diff_mem (aug : T →ₐ[R] R) (x : I aug) :
    diff aug (x : T) = (I aug).toCotangent x := by
  change (I aug).toCotangent (proj aug x) = _
  rw [proj_mem]

theorem diff_surjective (aug : T →ₐ[R] R) : Function.Surjective (diff aug) := by
  intro z
  obtain ⟨x, rfl⟩ := (I aug).toCotangent_surjective z
  exact ⟨x, diff_mem aug x⟩

theorem diff_mul (aug : T →ₐ[R] R) (x y : T) :
    diff aug (x*y) = aug x • diff aug y + aug y • diff aug x := by
  let g := (I aug).toCotangent.restrictScalars R
  change g (proj aug (x*y)) = aug x • g (proj aug y) + aug y • g (proj aug x)
  rw [← map_smul g (aug x), ← map_smul g (aug y), ← map_add g]
  apply (I aug).toCotangent_eq.mpr
  have he : ((proj aug (x*y) : T) -
      ↑(aug x • proj aug y + aug y • proj aug x : I aug)) =
      (proj aug x : T) * (proj aug y : T) := by
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      coe_proj, coe_proj, coe_proj, map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
    ring
  rw [he, pow_two]
  exact Ideal.mul_mem_mul (proj aug x).property (proj aug y).property

/-- A cyclic cotangent generator locally generates the ideal after
multiplying by a single element of augmentation one. -/
theorem denominator (aug : T →ₐ[R] R) (x : I aug)
    (hfg : (I aug).FG)
    (hx : ∀ y : C aug, ∃ r : R, r • (I aug).toCotangent x = y) :
    ∃ b : T, aug b = 1 ∧ ∀ y ∈ I aug, b*y ∈ Ideal.span {(x : T)} := by
  have hle : I aug ≤ Ideal.span {(x : T)} ⊔ I aug • (I aug) := by
    intro y hy
    obtain ⟨r, hr⟩ := hx ((I aug).toCotangent ⟨y, hy⟩)
    have hr' : (I aug).toCotangent (r • x) = (I aug).toCotangent ⟨y, hy⟩ :=
      (map_smul ((I aug).toCotangent.restrictScalars R) r x).trans hr
    have hs := (I aug).toCotangent_eq.mp hr'.symm
    refine Submodule.mem_sup.mpr ⟨↑(r • x), ?_, y - ↑(r • x), ?_, add_sub_cancel _ _⟩
    · rw [Submodule.coe_smul_of_tower, Algebra.smul_def, Ideal.mem_span_singleton]
      exact dvd_mul_left _ _
    · rw [Ideal.smul_eq_mul, ← pow_two]
      exact hs
  obtain ⟨b, hb, hb'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hfg le_rfl hle
  refine ⟨b, ?_, fun y hy => hb' (Submodule.smul_mem_pointwise_smul y b (I aug) hy)⟩
  rw [I, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hb
  exact hb

/-- The determinant trick, valid before any scalar reduction. -/
theorem lift_annihilator (aug : T →ₐ[R] R) (x : I aug)
    (hfg : (I aug).FG)
    (hx : ∀ y : C aug, ∃ r : R, r • (I aug).toCotangent x = y)
    {r : R} (hr : r • (I aug).toCotangent x = 0) :
    ∃ t ∈ Module.annihilator T (I aug), aug t = r := by
  obtain ⟨b, hb, hmul⟩ := denominator aug x hfg hx
  have hs : algebraMap R T r * (x:T) ∈ I aug * I aug := by
    rw [← pow_two, ← Algebra.smul_def, ← Submodule.coe_smul_of_tower]
    apply ((I aug).toCotangent_eq_zero _).mp
    exact (map_smul ((I aug).toCotangent.restrictScalars R) r x).trans hr
  have hh : Ideal.span {b} * I aug ≤ Ideal.span {(x:T)} := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    exact hmul z hz
  have hz : b * (algebraMap R T r * (x:T)) ∈ Ideal.span {(x:T)} * I aug := by
    apply Ideal.mul_mono_left hh
    rw [mul_assoc]
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton b)) hs
  obtain ⟨z, hz, he⟩ := Ideal.mem_span_singleton_mul.mp hz
  refine ⟨(b * algebraMap R T r - z) * b, Module.mem_annihilator.mpr ?_, ?_⟩
  · intro y
    apply Subtype.ext
    change (b * algebraMap R T r - z) * b * (y:T) = 0
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hmul y y.property)
    rw [mul_assoc, hv, ← mul_assoc, sub_mul, mul_assoc, ← he, mul_comm (x:T) z,
      sub_self, zero_mul]
  · rw [map_mul, map_sub, map_mul, hb, aug.commutes, Algebra.algebraMap_self_apply,
      RingHom.mem_ker.mp hz, one_mul, sub_zero, mul_one]

/-- Equality of the annihilator of a cyclic cotangent module and the
congruence ideal, expressed elementwise to avoid choosing an ideal map. -/
theorem ann_iff (aug : T →ₐ[R] R) (x : I aug) (hfg : (I aug).FG)
    (hx : ∀ y : C aug, ∃ r : R, r • (I aug).toCotangent x = y) (r : R) :
    r ∈ Module.annihilator R (C aug) ↔
      ∃ t ∈ Module.annihilator T (I aug), aug t = r := by
  refine ⟨fun h => lift_annihilator aug x hfg hx (Module.mem_annihilator.mp h _), ?_⟩
  rintro ⟨t, ht, rfl⟩
  apply Module.mem_annihilator.mpr
  intro y
  obtain ⟨v, rfl⟩ := (I aug).toCotangent_surjective y
  have h := Ideal.Cotangent.smul_eq_zero_of_mem (proj aug t).property
    ((I aug).toCotangent v)
  rw [coe_proj, sub_smul, ← map_smul (I aug).toCotangent t,
    Module.mem_annihilator.mp ht v, map_zero, zero_sub, neg_eq_zero,
    IsScalarTower.algebraMap_smul] at h
  exact h

/-- Factoring a linear map through a surjection with smaller kernel. -/
theorem factor_linear {M N B : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup B]
    [Module R M] [Module R N] [Module R B] (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (g : M →ₗ[R] B) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ l : N →ₗ[R] B, ∀ x, l (f x) = g x := by
  let e := f.quotKerEquivOfSurjective hf
  refine ⟨((LinearMap.ker f).liftQ g h).comp e.symm.toLinearMap, fun x => ?_⟩
  have he : e.symm (f x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]
    exact (LinearMap.quotKerEquivOfSurjective_apply_mk f hf x).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, Submodule.liftQ_apply]

section Dual

variable (A : Type*) [CommRing A] [Algebra R A]

/-- Universal cotangent pairing with values in the coefficient algebra. -/
def toDerivation (aug : T →ₐ[R] R) :
    (C aug →ₗ[R] A) →ₗ[A] derivations ((Algebra.ofId R A).comp aug) where
  toFun l := ⟨l.comp (diff aug), by
    intro x y
    rw [LinearMap.comp_apply, diff_mul, map_add, map_smul, map_smul, Algebra.smul_def,
      Algebra.smul_def]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toDerivation_injective (aug : T →ₐ[R] R) :
    Function.Injective (toDerivation A aug) := by
  intro f g h
  ext y
  obtain ⟨x, rfl⟩ := diff_surjective aug y
  exact DFunLike.congr_fun (congrArg Subtype.val h) x

theorem derivation_ker (aug : T →ₐ[R] R)
    (δ : derivations ((Algebra.ofId R A).comp aug)) :
    LinearMap.ker (diff aug) ≤ LinearMap.ker δ.val := by
  intro t ht
  have hδ := mem_derivations.mp δ.property
  have hs : (proj aug t : T) ∈ I aug • I aug := by
    rw [Ideal.smul_eq_mul, ← pow_two]
    exact ((I aug).toCotangent_eq_zero (proj aug t)).mp ht
  have hz : δ.val (proj aug t) = 0 := by
    refine Submodule.smul_induction_on (p := fun v : T => δ.val v = 0) hs ?_ ?_
    · intro x hx y hy
      rw [smul_eq_mul, hδ, AlgHom.comp_apply, AlgHom.comp_apply, RingHom.mem_ker.mp hx,
        RingHom.mem_ker.mp hy, map_zero, zero_mul, zero_mul, add_zero]
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]
  have hc : δ.val (algebraMap R T (aug t)) = 0 := by
    rw [← mul_one (algebraMap R T (aug t)), ← Algebra.smul_def, map_smul,
      hδ.map_one_eq_zero, smul_zero]
  rw [coe_proj, map_sub, hc, sub_zero] at hz
  exact hz

theorem toDerivation_surjective (aug : T →ₐ[R] R) :
    Function.Surjective (toDerivation A aug) := by
  intro δ
  obtain ⟨l, hl⟩ := factor_linear _ (diff_surjective aug) δ.val (derivation_ker A aug δ)
  exact ⟨l, Subtype.ext (LinearMap.ext hl)⟩

/-- Scalar-valued derivations are precisely the linear dual of the
cotangent module with those coefficients. -/
def dualEquiv (aug : T →ₐ[R] R) :
    (C aug →ₗ[R] A) ≃ₗ[A] derivations ((Algebra.ofId R A).comp aug) :=
  LinearEquiv.ofBijective (toDerivation A aug)
    ⟨toDerivation_injective A aug, toDerivation_surjective A aug⟩

/-- Evaluation at a generator of a cyclic module, when the relations
annihilate the coefficient algebra. -/
theorem eval_bijective {M : Type*} [AddCommGroup M] [Module R M] (v : M)
    (hv : ∀ m : M, ∃ r : R, r • v = m)
    (he : ∀ r : R, r • v = 0 → algebraMap R A r = 0) :
    Function.Bijective (fun f : M →ₗ[R] A => f v) := by
  constructor
  · intro f g h
    change f v = g v at h
    ext y
    obtain ⟨r, rfl⟩ := hv y
    rw [map_smul, map_smul, h]
  · intro a
    let q := LinearMap.toSpanSingleton R M v
    let l := LinearMap.toSpanSingleton R A a
    have hle : LinearMap.ker q ≤ LinearMap.ker l := by
      intro r hr
      change r • a = 0
      rw [Algebra.smul_def, he r hr, zero_mul]
    obtain ⟨f, hf⟩ := factor_linear q hv l hle
    refine ⟨f, ?_⟩
    simpa only [q, l, LinearMap.toSpanSingleton_apply, one_smul] using hf 1

end Dual

section Residue

variable (k : Type*) [Field k] [Algebra R k]

private theorem generator_reduced {M Q : Type*}
    [AddCommGroup M] [AddCommGroup Q] [Module R M] [Module R Q]
    [Module k Q] [IsScalarTower R k Q] [Module.Finite k Q]
    (hs : Function.Surjective (algebraMap R k))
    (π : M →ₗ[R] Q) (hπ : Function.Surjective π)
    (hfin : Module.Finite k (M →ₗ[R] k))
    (h : Module.finrank k (M →ₗ[R] k) ≤ 1) :
    ∃ v : M, Function.Surjective (π.comp (LinearMap.toSpanSingleton R M v)) := by
  let lin : Module.Dual k Q →ₗ[k] (M →ₗ[R] k) :=
    { toFun := fun f => (f.restrictScalars R).comp π
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective lin := by
    intro f g he
    refine LinearMap.ext fun z => ?_
    obtain ⟨u, rfl⟩ := hπ z
    exact DFunLike.congr_fun he u
  have hdim : Module.finrank k Q ≤ 1 := by
    rw [← Subspace.dual_finrank_eq]
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans h
  obtain ⟨x, hx⟩ := finrank_le_one_iff.mp hdim
  obtain ⟨v, rfl⟩ := hπ x
  refine ⟨v, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := hx y
  obtain ⟨r, rfl⟩ := hs a
  refine ⟨r, ?_⟩
  change π (r • v) = algebraMap R k r • π v
  rw [map_smul, IsScalarTower.algebraMap_smul]

/-- Nakayama applied using the *dual* of the reduced module. The field
can be presented by any surjective coefficient map with Jacobson kernel. -/
theorem cyclic_of_dual {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M]
    (hs : Function.Surjective (algebraMap R k))
    (hj : RingHom.ker (algebraMap R k) ≤ (⊥ : Ideal R).jacobson)
    (hfin : Module.Finite k (M →ₗ[R] k))
    (h : Module.finrank k (M →ₗ[R] k) ≤ 1) :
    ∃ v : M, ∀ y : M, ∃ r : R, r • v = y := by
  let m := RingHom.ker (algebraMap R k)
  let N := m • (⊤ : Submodule R M)
  let Q := M ⧸ N
  let E := RingHom.quotientKerEquivOfSurjective hs
  let : Module k Q := Module.compHom Q E.symm.toRingHom
  let : IsScalarTower R k Q := IsScalarTower.of_algebraMap_smul (fun r x => by
    change E.symm (algebraMap R k r) • x = r • x
    have hE : E.symm (algebraMap R k r) = algebraMap R (R ⧸ m) r := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    rw [hE, IsScalarTower.algebraMap_smul])
  have : Module.Finite k Q := Module.Finite.of_restrictScalars_finite R k Q
  obtain ⟨v, hv⟩ := generator_reduced k hs N.mkQ N.mkQ_surjective hfin h
  exact ⟨v, LinearMap.surjective_of_surjective_comp_mkQ
    (LinearMap.toSpanSingleton R M v) m hj hv⟩

/-- The finite-generation input for the residual dual. -/
theorem finite_dual {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] : Module.Finite k (M →ₗ[R] k) := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := R) (M := M))
  let F : (M →ₗ[R] k) →ₗ[k] (↥s → k) :=
    { toFun := fun f i => f i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective F ?_
  intro f g hfg
  refine LinearMap.ext_on hs ?_
  intro v hv
  exact congrFun hfg ⟨v, hv⟩

/-- The desired cyclicity is detected by the dimension of residual
derivations. -/
theorem cyclic [Module.Finite R T] (aug : T →ₐ[R] R)
    (hs : Function.Surjective (algebraMap R k))
    (hj : RingHom.ker (algebraMap R k) ≤ (⊥ : Ideal R).jacobson)
    (h : Module.finrank k (derivations ((Algebra.ofId R k).comp aug)) ≤ 1) :
    ∃ x : I aug, ∀ y : C aug, ∃ r : R, r • (I aug).toCotangent x = y := by
  have : Module.Finite R (C aug) := Module.Finite.of_surjective _ (diff_surjective aug)
  rw [← (dualEquiv k aug).finrank_eq] at h
  obtain ⟨v, hv⟩ := cyclic_of_dual k hs hj (finite_dual k) h
  obtain ⟨x, rfl⟩ := (I aug).toCotangent_surjective v
  exact ⟨x, hv⟩

end Residue

section Main

/-- The square-zero quotient of the ideal, reduced modulo a coefficient
ideal, is a copy of the corresponding quotient of the base ring. -/
theorem reduced_cotangent_of_generator (aug : T →ₐ[R] R) (x : I aug) (hfg : (I aug).FG)
    (hx : ∀ y : C aug, ∃ r : R, r • (I aug).toCotangent x = y)
    (J : Ideal R) (hcong : ∀ t ∈ Module.annihilator T (I aug), aug t ∈ J) :
    Nonempty (((C aug) ⧸ (J • (⊤ : Submodule R (C aug)))) ≃ₗ[R] (R ⧸ J)) := by
  let q := LinearMap.toSpanSingleton R (C aug) ((I aug).toCotangent x)
  let P := J • (⊤ : Submodule R (C aug))
  let f := P.mkQ.comp q
  have hsq : Function.Surjective q := hx
  have hsf : Function.Surjective f := P.mkQ_surjective.comp hsq
  have hle : LinearMap.ker q ≤ J := by
    intro r hr
    obtain ⟨t, ht, et⟩ := lift_annihilator aug x hfg hx (r := r) hr
    exact et ▸ hcong t ht
  have hker : LinearMap.ker f = J := by
    rw [show f = P.mkQ.comp q from rfl, LinearMap.ker_comp, Submodule.ker_mkQ]
    change Submodule.comap q (J • (⊤ : Submodule R (C aug))) = J
    rw [Submodule.comap_smul_top_of_surjective J q hsq]
    have he : J • (⊤ : Submodule R R) = J := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
    rw [he, sup_eq_left.mpr hle]
  exact ⟨(f.quotKerEquivOfSurjective hsf).symm.trans
    ((LinearMap.ker f).quotEquivOfEq J hker)⟩

variable (k : Type*) [Field k] [Algebra R k] [IsNoetherianRing R] [Module.Finite R T]

/-- The integral congruence bound and the residual dimension bound give
the full quotient, without working with a reduced annihilator. -/
theorem reduced_cotangent (aug : T →ₐ[R] R)
    (hs : Function.Surjective (algebraMap R k))
    (hj : RingHom.ker (algebraMap R k) ≤ (⊥ : Ideal R).jacobson)
    (hdim : Module.finrank k (derivations ((Algebra.ofId R k).comp aug)) ≤ 1)
    (J : Ideal R) (hcong : ∀ t ∈ Module.annihilator T (I aug), aug t ∈ J) :
    Nonempty (((C aug) ⧸ (J • (⊤ : Submodule R (C aug)))) ≃ₗ[R] (R ⧸ J)) := by
  obtain ⟨x, hx⟩ := cyclic k aug hs hj hdim
  have : IsNoetherianRing T := IsNoetherianRing.of_finite R T
  exact reduced_cotangent_of_generator aug x (IsNoetherian.noetherian _) hx J hcong

variable (A : Type*) [CommRing A] [Algebra R A]

/-- A derivative is read off by evaluation on one element of the
augmentation ideal. This same element works for every coefficient algebra
which kills the congruence ideal. -/
theorem simultaneous_generator (aug : T →ₐ[R] R)
    (hs : Function.Surjective (algebraMap R k))
    (hj : RingHom.ker (algebraMap R k) ≤ (⊥ : Ideal R).jacobson)
    (hdim : Module.finrank k (derivations ((Algebra.ofId R k).comp aug)) ≤ 1) :
    ∃ x : T, aug x = 0 ∧
      ∀ (B : Type*) [CommRing B] [Algebra R B],
      (∀ t ∈ Module.annihilator T (I aug), algebraMap R B (aug t) = 0) →
      ∃ e : derivations ((Algebra.ofId R B).comp aug) ≃ₗ[B] B,
        ∀ δ, e δ = δ.val x := by
  obtain ⟨x, hx⟩ := cyclic k aug hs hj hdim
  have : IsNoetherianRing T := IsNoetherianRing.of_finite R T
  refine ⟨x, RingHom.mem_ker.mp x.property, ?_⟩
  intro B _ _ hcong
  let ev : (C aug →ₗ[R] B) →ₗ[B] B :=
    { toFun := fun f => f ((I aug).toCotangent x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hv : Function.Bijective ev := by
    refine eval_bijective B _ hx ?_
    intro r hr
    obtain ⟨t, ht, et⟩ := lift_annihilator aug x (IsNoetherian.noetherian _) hx hr
    rw [← et]
    exact hcong t ht
  let e := dualEquiv B aug
  refine ⟨e.symm.trans (LinearEquiv.ofBijective ev hv), fun δ => ?_⟩
  obtain ⟨l, rfl⟩ := e.surjective δ
  rw [LinearEquiv.trans_apply, e.symm_apply_apply]
  change l ((I aug).toCotangent x) = l (diff aug x)
  rw [diff_mem]

/-- Prime-power derivative rank. Here k may be given as a prime residue
field and A as a prime-power residue ring. -/
theorem rank_one (aug : T →ₐ[R] R)
    (hs : Function.Surjective (algebraMap R k))
    (hj : RingHom.ker (algebraMap R k) ≤ (⊥ : Ideal R).jacobson)
    (hdim : Module.finrank k (derivations ((Algebra.ofId R k).comp aug)) ≤ 1)
    (hcong : ∀ t ∈ Module.annihilator T (I aug), algebraMap R A (aug t) = 0) :
    Nonempty (derivations ((Algebra.ofId R A).comp aug) ≃ₗ[A] A) := by
  obtain ⟨x, _, hx⟩ := simultaneous_generator k aug hs hj hdim
  exact ⟨(hx A hcong).choose⟩

/-- Every generator remains a nonzero derivation after reduction to any
nonzero coefficient algebra. In particular the residual inertia test can
be applied to an arbitrary generator produced by the linear algebra. -/
theorem generator_unit (aug : T →ₐ[R] R)
    (hs : Function.Surjective (algebraMap R k))
    (hj : RingHom.ker (algebraMap R k) ≤ (⊥ : Ideal R).jacobson)
    (hdim : Module.finrank k (derivations ((Algebra.ofId R k).comp aug)) ≤ 1)
    (hcong : ∀ t ∈ Module.annihilator T (I aug), algebraMap R A (aug t) = 0)
    (δ : derivations ((Algebra.ofId R A).comp aug))
    (hδ : ∀ ε : derivations ((Algebra.ofId R A).comp aug), ∃ a : A, a • δ = ε) :
    ∃ x : T, aug x = 0 ∧ IsUnit (δ.val x) := by
  obtain ⟨x, hx, h⟩ := simultaneous_generator k aug hs hj hdim
  obtain ⟨e, he⟩ := h A hcong
  obtain ⟨a, ha⟩ := hδ (e.symm 1)
  refine ⟨x, hx, IsUnit.of_mul_eq_one_right a ?_⟩
  rw [← he, ← smul_eq_mul, ← map_smul, ha, e.apply_symm_apply]

theorem generator_not_zero (aug : T →ₐ[R] R)
    (hs : Function.Surjective (algebraMap R k))
    (hj : RingHom.ker (algebraMap R k) ≤ (⊥ : Ideal R).jacobson)
    (hdim : Module.finrank k (derivations ((Algebra.ofId R k).comp aug)) ≤ 1)
    (hcong : ∀ t ∈ Module.annihilator T (I aug), algebraMap R A (aug t) = 0)
    (δ : derivations ((Algebra.ofId R A).comp aug))
    (hδ : ∀ ε : derivations ((Algebra.ofId R A).comp aug), ∃ a : A, a • δ = ε)
    {B : Type*} [CommRing B] [Nontrivial B] (red : A →+* B) :
    ∃ x : T, aug x = 0 ∧ red (δ.val x) ≠ 0 := by
  obtain ⟨x, hx, hu⟩ := generator_unit k A aug hs hj hdim hcong δ hδ
  exact ⟨x, hx, (hu.map red).ne_zero⟩

end Main

end BinaryHecke.Cotangent
