import BinaryHecke.BridgeLocal
import BinaryHecke.DirectInertia

/-!
# One prime-power component from the full integral trace

At the residual and prime-power levels the two realizations are
independent. The residual cohomology bound controls both the dimension
of scalar derivatives and nonvanishing on inertia after reduction.
Reciprocity can then be applied to the derivative itself.
-/

namespace BinaryHecke.Bridge

open Cocycle Residues GaloisBound Duality

variable {R A T k G Q E I : Type*} [CommRing R] [CommRing A] [Field k] [CommRing T]
  [Algebra R A] [Algebra R k] [Algebra R T]
  [Group G] [TopologicalSpace G] [Group Q] [Fintype Q] [AddCommGroup E]
  {F X Y S : Type*} [Fintype F] [AddCommGroup S] [Module R S] [Module T S]
  [IsScalarTower R T S] [Module A S] [SMulCommClass T A S] [IsScalarTower R A S]
  [IsNoetherianRing R] [Module.Finite R T]
  {aug : T →ₐ[R] R} {v : I → T} {w : S →ₗ[A] A}
  {sys : Sparse.System A F X Y I} {π : G →* Q} {ρ : G →* (M k)ˣ} {q : kˣ}
  {f s z : G} {deg : G → k} {ρA : G →* (M A)ˣ}
  {points : I → G} {weights : I → R} {τ : G → T}
  {Fun H Div : Type*} [CommGroup Fun] [CommGroup H] [Finite H] [IsCyclic H]
  [AddCommGroup Div] {r : Fun →* Four H} {pull : Fun → Fun} {q₀ : ℕ} {unitQ : Aˣ}
  {L : H → A} {φ : E → I} {t : E → A}

/-- A prime-power component from the full integral algebra. Both
`Direct` hypotheses follow from `Direct.of_generic` at their respective
precisions. No factorization of the augmentation is needed. -/
theorem of_direct
    (ev : Support.Realization sys.frame w ((Algebra.ofId R A).comp aug) v)
    (hp : Function.Bijective (Duality.pair R T w))
    (hv : Algebra.adjoin R (Set.range v) = ⊤)
    (hs : Function.Surjective (algebraMap R k))
    (hj : RingHom.ker (algebraMap R k) ≤ (⊥ : Ideal R).jacobson)
    (hcong : ∀ a ∈ Module.annihilator T (Cotangent.I aug), algebraMap R A (aug a) = 0)
    (h : Hyp π ρ q f s z deg)
    (hτ : ∀ i, v i = weights i • τ (points i))
    (hk : Direct ((Algebra.ofId R k).comp aug) τ ρ)
    (hA : Direct ((Algebra.ofId R A).comp aug) τ ρA)
    (red : A →ₐ[R] k) [IsLocalHom red.toRingHom] (hred : ∀ g, (ρA g).val.map red = (ρ g).val)
    (u : Rˣ) (div : Fun → Div) (pt : E → Div) (frob : E → G)
    (ho : 4 < orderOf (red unitQ.val))
    (hh : ∀ x, x ≠ 0 → ∃ a, div a = pt x + pt (-x) - 2 • pt 0 ∧
      (r a).2.1 = (r a).1^q₀ ∧ L (r a).1 = t x)
    (hpoint : ∀ x, (ρA (frob x)).val = swap A ∧ v (φ x) = u.val • τ (frob x))
    (hrec : ∀ D : G → M A, Deriv ρA D → IsLocallyConstant (coc ρA D) →
      ∃ b : Div →+ A, Ray r pull q₀ unitQ L (b ∘ div) ∧
        (∀ x, b (pt x) = upper ρA D (frob x ^ 2)) ∧
        upper ρA D z ∈ AddSubgroup.closure (Set.range (b ∘ div))) :
    Component sys φ t := by
  have hdim := h.direct_dimension hv hτ hk
  apply component k ev hp hv hs hj hdim hcong
  intro δ hδ
  obtain ⟨D,hD,hc,htr⟩ := hA δ
  obtain ⟨b,ray,hb,hin⟩ := hrec D hD hc
  obtain ⟨c,hu,vals⟩ := h.direct_generator_table hv hτ hdim hs hj hcong red hred δ hδ
    hD hc htr u φ div b pt frob hpoint hb hin ray ho
  have h2 : IsUnit (2:A) := (isUnit_map_iff red.toRingHom _).mp (by
    rw [map_ofNat]; exact isUnit_iff_ne_zero.mpr h.two)
  apply unscale φ t v δ.val u (h2.mul hu)
  intro x hx
  obtain ⟨a,hd,hr,he⟩ := hh x hx
  rw [vals x a hd hr,he]

end BinaryHecke.Bridge
