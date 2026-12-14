import BinaryHecke.Bridge
import BinaryHecke.GaloisLocal

/-!
# A local component from a trace representation

This is an interface for the integral, Galois and geometric inputs.  Its
conclusion concerns only the two matrices and a point-indexed target.
The old-system augmentation is allowed to factor through a summand of the
full algebra, as does the interpolating representation.
-/

namespace BinaryHecke.Bridge

open Cocycle Residues GaloisBound Duality

variable {R A T B k G Q E I : Type*} [CommRing R] [CommRing A] [Field k] [CommRing T]
  [CommRing B] [Algebra R A] [Algebra R k] [Algebra R T] [Algebra R B]
  [Group G] [TopologicalSpace G] [Group Q] [Fintype Q] [AddCommGroup E]

/-- An unknown constant unit in the local formula remains an unknown
constant unit after undoing the normalization of rational operators. -/
theorem unscale (φ : E → I) (t : E → A) (v : I → T) (δ : T →ₗ[R] A) (u : Rˣ)
    {b : A} (hb : IsUnit b)
    (he : ∀ x, x ≠ 0 → pairValue (normalized δ u v ∘ φ) x = b * t x) :
    Relative φ (δ ∘ v) t := by
  have hx (i : I) : algebraMap R A u.val * normalized δ u v i = δ (v i) := by
    rw [normalized, ← Algebra.smul_def, smul_smul, Units.mul_inv, one_smul]
  refine ⟨algebraMap R A u.val * b, (u.isUnit.map _).mul hb, fun x hn => ?_⟩
  rw [mul_assoc, ← he x hn]
  simp only [pairValue, Function.comp_apply, mul_sub, mul_add, hx]
  rw [mul_left_comm (algebraMap R A u.val) 2, hx]

variable {F X Y S : Type*} [Fintype F] [AddCommGroup S] [Module R S] [Module T S]
  [IsScalarTower R T S] [Module A S] [SMulCommClass T A S] [IsScalarTower R A S]
  [IsNoetherianRing R] [Module.Finite R T]
  {p : T →ₐ[R] B} {aug : B →ₐ[R] R} {v : I → T} {w : S →ₗ[A] A}
  {sys : Sparse.System A F X Y I} {π : G →* Q} {ρ : G →* (M k)ˣ} {q : kˣ}
  {f s z : G} {deg : G → k} {σ : G →* (M B)ˣ} {ρA : G →* (M A)ˣ}
  {points : I → G} {weights : I → R}
  {Fun H Div : Type*} [CommGroup Fun] [CommGroup H] [Finite H] [IsCyclic H]
  [AddCommGroup Div] {r : Fun →* Four H} {pull : Fun → Fun} {q₀ : ℕ} {unitQ : Aˣ}
  {L : H → A} {φ : E → I} {t : E → A}

/-- From a trace lift on the local factor of a finite algebra and a ray
character of the covering curve, obtain the matrix component at one
prime power. No rank, cyclicity or unit log readout is assumed. -/
theorem of_trace
    (ev : Support.Realization sys.frame w ((Algebra.ofId R A).comp (aug.comp p)) v)
    (hp : Function.Bijective (Duality.pair R T w))
    (hv : Algebra.adjoin R (Set.range v) = ⊤)
    (hs : Function.Surjective (algebraMap R k))
    (hj : RingHom.ker (algebraMap R k) ≤ (⊥ : Ideal R).jacobson)
    (hcong : ∀ a ∈ Module.annihilator T (Cotangent.I (aug.comp p)), algebraMap R A (aug (p a)) = 0)
    (h : Hyp π ρ q f s z deg) (proj : LocalFactor.Projects p)
    (interp : Interpolates ((Algebra.ofId R k).comp aug) (p ∘ v) points weights σ ρ)
    (hA : ∀ g, (σ g).val.map ((Algebra.ofId R A).comp aug) = (ρA g).val)
    (red : A →ₐ[R] k) [IsLocalHom red.toRingHom]
    (u : Rˣ) (div : Fun → Div) (pt : E → Div)
    (ho : 4 < orderOf (red unitQ.val))
    (hh : ∀ x, x ≠ 0 → ∃ a, div a = pt x + pt (-x) - 2 • pt 0 ∧
      (r a).2.1 = (r a).1^q₀ ∧ L (r a).1 = t x)
    (hpoint : ∀ x, ∃ g : G, (ρA g).val = swap A ∧ p (v (φ x)) = u.val • (σ g).val.trace)
    (hrec : ∀ δ : derivations ((Algebra.ofId R A).comp aug),
      ∃ b : Div →+ A, Ray r pull q₀ unitQ L (b ∘ div) ∧
        (∀ x g, (ρA g).val = swap A → p (v (φ x)) = u.val • (σ g).val.trace →
          b (pt x) = upper ρA (Differentiate.matrix σ δ.val) (g^2)) ∧
        upper ρA (Differentiate.matrix σ δ.val) z ∈ AddSubgroup.closure (Set.range (b ∘ div))) :
    Component sys φ t := by
  apply component k ev hp hv hs hj (h.full_residual_dimension proj hv interp) hcong
  intro δ hδ
  obtain ⟨b,ray,hb,hin⟩ := hrec (proj.descend δ)
  have hpt (x : E) : ∃ g : G, (ρA g).val = swap A ∧ p (v (φ x)) = u.val • (σ g).val.trace ∧
      b (pt x) = upper ρA (Differentiate.matrix σ (proj.descend δ).val) (g^2) := by
    obtain ⟨g,hg,hr⟩ := hpoint x
    exact ⟨g,hg,hr,hb x g hg hr⟩
  obtain ⟨c,hc,vals⟩ := h.full_generator_table proj hv interp hA hs hj hcong red δ hδ u φ
    div b pt hpt hin ray ho
  have h2 : IsUnit (2:A) := (isUnit_map_iff red.toRingHom _).mp (by
    rw [map_ofNat]; exact isUnit_iff_ne_zero.mpr h.two)
  apply unscale φ t v δ.val u (h2.mul hc)
  intro x hx
  obtain ⟨a,hd,hr,he⟩ := hh x hx
  rw [vals x a hd hr, he]

end BinaryHecke.Bridge
