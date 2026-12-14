import BinaryHecke.GaloisResidues
import BinaryHecke.LocalFactor

/-!
# Full integral operator algebra and the local Galois representation

Let p project the integral algebra T to the factor B supporting the
augmentation. The pairing and its computed derivative live on T. All
interpolation data can be taken over B. The idempotent cutting out B
lifts a local annihilator to the full algebra, so the same congruence
bound and the same computed generator apply to the local calculation.
-/

noncomputable section

namespace BinaryHecke

open scoped Pointwise
open Duality

variable {R T A B K : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {p : T →ₐ[R] B} {aug : B →ₐ[R] R}

namespace LocalFactor.Projects

/-- A projection satisfying the pointwise kernel condition admits a
single idempotent supported on its image. -/
theorem idempotent [IsNoetherianRing T] (hp : LocalFactor.Projects p) :
    ∃ e : T, p e = 1 ∧ e * e = e ∧ ∀ x, p x = 0 → e*x = 0 := by
  let J := RingHom.ker p
  have hs : J ≤ (⊥ : Ideal T) ⊔ J • J := by
    rw [bot_sup_eq, Ideal.smul_eq_mul]
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hp.kill x (RingHom.mem_ker.mp hx)
    have h₁ : 1-y ∈ J := RingHom.mem_ker.mpr (by rw [map_sub, map_one, hy, sub_self])
    have h₂ := Ideal.mul_mem_mul hx h₁
    rw [mul_sub, mul_one, hxy, sub_zero] at h₂
    exact h₂
  obtain ⟨e,he,he'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian J) le_rfl hs
  have hk (x : T) (hx : p x = 0) : e*x = 0 :=
    (he' (Submodule.smul_mem_pointwise_smul x e J
      (RingHom.mem_ker.mpr hx)))
  have hp₁ := RingHom.mem_ker.mp he
  have hsq := hk (e-1) hp₁
  rw [mul_sub, mul_one, sub_eq_zero] at hsq
  rw [map_sub, map_one, sub_eq_zero] at hp₁
  exact ⟨e, hp₁, hsq, hk⟩

/-- The valuation lower bound on the full annihilator also holds on the
factor used for the Galois lift. -/
theorem congruence [IsNoetherianRing R] [Module.Finite R T] (hp : LocalFactor.Projects p)
    (hcong : ∀ t ∈ Module.annihilator T (Cotangent.I (aug.comp p)),
      algebraMap R A (aug (p t)) = 0) :
    ∀ b ∈ Module.annihilator B (Cotangent.I aug), algebraMap R A (aug b) = 0 := by
  have : IsNoetherianRing T := IsNoetherianRing.of_finite R T
  obtain ⟨e,he,_,hk⟩ := hp.idempotent
  intro b hb
  obtain ⟨t, rfl⟩ := hp.onto b
  have ht : e*t ∈ Module.annihilator T (Cotangent.I (aug.comp p)) := by
    apply Module.mem_annihilator.mpr
    intro x
    apply Subtype.ext
    change e*t*x.val = 0
    rw [mul_assoc]
    apply hk
    rw [map_mul]
    exact congrArg Subtype.val (Module.mem_annihilator.mp hb
      ⟨p x.val, RingHom.mem_ker.mpr (RingHom.mem_ker.mp x.property)⟩)
  have h := hcong (e*t) ht
  rwa [map_mul, he, one_mul] at h

/-- The unique local variation with the prescribed global values. -/
def descend (hp : LocalFactor.Projects p)
    (δ : derivations ((Algebra.ofId R A).comp (aug.comp p))) :
    derivations ((Algebra.ofId R A).comp aug) :=
  (hp.equiv ((Algebra.ofId R A).comp aug)).symm δ

@[simp] theorem descend_apply (hp : LocalFactor.Projects p)
    (δ : derivations ((Algebra.ofId R A).comp (aug.comp p))) (t : T) :
    (hp.descend δ).val (p t) = δ.val t :=
  hp.equiv_symm_apply ((Algebra.ofId R A).comp aug) δ t

theorem descend_generator (hp : LocalFactor.Projects p)
    (δ : derivations ((Algebra.ofId R A).comp (aug.comp p)))
    (hδ : ∀ ε : derivations ((Algebra.ofId R A).comp (aug.comp p)), ∃ a : A, a • δ = ε) :
    ∀ ε : derivations ((Algebra.ofId R A).comp aug), ∃ a : A, a • hp.descend δ = ε := by
  intro ε
  let e := hp.equiv ((Algebra.ofId R A).comp aug)
  obtain ⟨a,ha⟩ := hδ (e ε)
  exact ⟨a, (e.symm.map_smul a δ).symm.trans ((congrArg e.symm ha).trans
    (e.symm_apply_apply ε))⟩

end LocalFactor.Projects

namespace GaloisBound

open Cocycle Residues

variable {I G Q : Type*} [Group G] [TopologicalSpace G] [Group Q] [Fintype Q]
  [Field K] [Algebra R K]
  {π : G →* Q} {ρ : G →* (M K)ˣ} {q : Kˣ} {f s z : G} {degree : G → K}
  {σ : G →* (M B)ˣ} {ρA : G →* (M A)ˣ}
  {v : I → T} {points : I → G} {w : I → R}

theorem Hyp.full_residual_dimension
    (h : Hyp π ρ q f s z degree) (hp : LocalFactor.Projects p)
    (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (interp : Interpolates ((Algebra.ofId R K).comp aug) (p ∘ v) points w σ ρ) :
    Module.finrank K (derivations ((Algebra.ofId R K).comp (aug.comp p))) ≤ 1 :=
  (hp.finrank ((Algebra.ofId R K).comp aug)).le.trans
    (h.residual_dimension (hp.generators v hgen) interp)

theorem Hyp.full_generator_inertia [IsNoetherianRing R] [Module.Finite R T]
    (h : Hyp π ρ q f s z degree) (hp : LocalFactor.Projects p)
    (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (interp : Interpolates ((Algebra.ofId R K).comp aug) (p ∘ v) points w σ ρ)
    (hA : ∀ g, (σ g).val.map ((Algebra.ofId R A).comp aug) = (ρA g).val)
    (hs : Function.Surjective (algebraMap R K))
    (hj : RingHom.ker (algebraMap R K) ≤ (⊥ : Ideal R).jacobson)
    (hcong : ∀ t ∈ Module.annihilator T (Cotangent.I (aug.comp p)),
      algebraMap R A (aug (p t)) = 0)
    (red : A →ₐ[R] K)
    (δ : derivations ((Algebra.ofId R A).comp (aug.comp p)))
    (hδ : ∀ ε : derivations ((Algebra.ofId R A).comp (aug.comp p)), ∃ a : A, a • δ = ε) :
    red (upper ρA (Differentiate.matrix σ (hp.descend δ).val) z) ≠ 0 := by
  have : Module.Finite R B := Module.Finite.of_surjective p.toLinearMap hp.onto
  exact h.generator_inertia (hp.generators v hgen) interp hA hs hj (hp.congruence hcong)
    red _ (hp.descend_generator δ hδ)


variable {E D F H : Type*} [AddCommGroup E] [AddCommGroup D] [CommGroup F] [CommGroup H]
  [Finite H] [IsCyclic H]

/-- A global generator, the integral congruence bound and a Galois lift on
one factor suffice. The values in the answer use only the global generator. -/
theorem Hyp.full_generator_table [IsNoetherianRing R] [Module.Finite R T]
    (h : Hyp π ρ q f s z degree) (hp : LocalFactor.Projects p)
    (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (interp : Interpolates ((Algebra.ofId R K).comp aug) (p ∘ v) points w σ ρ)
    (hA : ∀ g, (σ g).val.map ((Algebra.ofId R A).comp aug) = (ρA g).val)
    (hs : Function.Surjective (algebraMap R K))
    (hj : RingHom.ker (algebraMap R K) ≤ (⊥ : Ideal R).jacobson)
    (hcong : ∀ t ∈ Module.annihilator T (Cotangent.I (aug.comp p)),
      algebraMap R A (aug (p t)) = 0)
    (red : A →ₐ[R] K) [IsLocalHom red.toRingHom]
    (δ : derivations ((Algebra.ofId R A).comp (aug.comp p)))
    (hδ : ∀ ε : derivations ((Algebra.ofId R A).comp (aug.comp p)), ∃ a : A, a • δ = ε)
    (u : Rˣ) (φ : E → I) (div : F → D) (b : D →+ A) (pt : E → D)
    (hpt : ∀ U, ∃ g : G, (ρA g).val = swap A ∧
      p (v (φ U)) = u.val • (σ g).val.trace ∧
      b (pt U) = upper ρA (Differentiate.matrix σ (hp.descend δ).val) (g^2))
    (hin : upper ρA (Differentiate.matrix σ (hp.descend δ).val) z ∈
      AddSubgroup.closure (Set.range (b ∘ div)))
    {r : F →* Four H} {pull : F → F} {q₀ : ℕ} {unitQ : Aˣ} {L : H → A}
    (ray : Ray r pull q₀ unitQ L (b ∘ div)) (ho : 4 < orderOf (red unitQ.val)) :
    ∃ c : A, IsUnit c ∧ ∀ (U : E) (t : F),
      div t = pt U + pt (-U) - 2 • pt 0 → (r t).2.1 = (r t).1 ^ q₀ →
      pairValue (normalized δ.val u v ∘ φ) U = 2*c*L (r t).1 := by
  have : Module.Finite R B := Module.Finite.of_surjective p.toLinearMap hp.onto
  have hu : normalized (hp.descend δ).val u (p ∘ v) = normalized δ.val u v := by
    funext i
    simp only [normalized, Function.comp_apply, hp.descend_apply]
  rw [← hu]
  exact h.generator_table (hp.generators v hgen) interp hA hs hj (hp.congruence hcong)
    red _ (hp.descend_generator δ hδ) u φ div b pt hpt hin ray ho

end GaloisBound
end BinaryHecke
