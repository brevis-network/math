import BinaryHecke.TraceDerivative
import BinaryHecke.GaloisResidues

/-!
# Inertia detected by a derivative of the full trace

A different first-order representation can be used for each derivation.
Its reduction is tested by the residual cohomology inequality itself,
so the two coefficient rings need no compatible choices of eigenvectors.
-/

namespace BinaryHecke.GaloisBound

open Cocycle Duality Residues

variable {R T A K I G : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [CommRing A] [Algebra R A] [Field K] [Algebra R K] [Group G] [TopologicalSpace G]

/-- Each scalar derivation admits a matrix derivative with the indicated
traces. The only required topological condition is on the cocycle. -/
def Direct (χ : T →ₐ[R] A) (t : G → T) (ρ : G →* (M A)ˣ) : Prop :=
  ∀ δ : derivations χ, ∃ D : G → M A, Deriv ρ D ∧ IsLocallyConstant (coc ρ D) ∧
    ∀ g, dtrace D g = δ.val (t g)

theorem Direct.of_generic {S : Type*} [CommRing S] [ContinuousMul G]
    [TopologicalSpace T] [IsTopologicalAddGroup T]
    (ι : T →+* S) (hi : Function.Injective ι)
    (χ : T →ₐ[R] A) (π : G →* (M S)ˣ) (π₀ : G →* (M A)ˣ) (t : G → T)
    (hcont : Continuous t)
    (ht : ∀ g, ι (t g) = (π g).val.trace)
    (ht₀ : ∀ g, χ (t g) = (π₀ g).val.trace)
    (h s : G) (u : Aˣ) (hd : (π h).val.det = 1)
    (hh : (π₀ h).val = diag u) (hs : (π₀ s).val = swap A)
    (hu : IsUnit (u.val - (u⁻¹).val))
    (hdet : ∀ g, ∃ r : R, (π g).val.det = ι (algebraMap R T r))
    (hopen : IsOpen ((RingHom.ker (algebraMap R A) • (⊤ : Submodule R T) : Submodule R T) : Set T)) :
    Direct χ t π₀ :=
  fun δ => TraceLift.direct_derivative ι hi χ π π₀ t hcont ht ht₀ h s u hd hh hs hu
    hdet hopen δ.val (mem_derivations.mp δ.property)

variable {χ : T →ₐ[R] K} {t : G → T} {ρ : G →* (M K)ˣ} {ρA : G →* (M A)ˣ}
  {v : I → T} {points : I → G} {w : I → R}

theorem Direct.realized (H : Direct χ t ρ)
    (hv : ∀ i, v i = w i • t (points i)) :
    Realized (V := ↥(derivations χ)) ρ (coordinates χ v) points
      (fun i => algebraMap R K (w i)) := by
  intro δ
  obtain ⟨D,hD,hc,htr⟩ := H δ
  refine ⟨D,hD,hc,?_⟩
  intro i
  rw [coordinates_apply,hv,map_smul,htr,Algebra.smul_def]

variable {Q : Type*} [Group Q] [Fintype Q] {π : G →* Q} {q : Kˣ}
  {f s z : G} {degree : G → K} {aug : T →ₐ[R] R}

theorem Hyp.direct_dimension (h : Hyp π ρ q f s z degree)
    (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (hv : ∀ i, v i = w i • t (points i)) (H : Direct χ t ρ) :
    Module.finrank K (derivations χ) ≤ 1 :=
  h.derivations_finrank χ v hgen _ _ (H.realized hv)

section Reduction

variable {D : G → M A}

omit [TopologicalSpace G] in
theorem map_derivative (red : A →ₐ[R] K)
    (hred : ∀ g, (ρA g).val.map red = (ρ g).val) (hD : Deriv ρA D) :
    Deriv ρ (fun g => (D g).map red) := by
  constructor
  · intro g k
    rw [hD.leibniz, Matrix.map_add, Matrix.map_mul, Matrix.map_mul, hred, hred]
    exact map_add red
  · intro g
    rw [← hred]
    simpa [ddet] using congrArg red (hD.detzero g)

omit [TopologicalSpace G] in
theorem map_cocycle (red : A →ₐ[R] K)
    (hred : ∀ g, (ρA g).val.map red = (ρ g).val) (D : G → M A) (g : G) :
    (coc ρA D g).map red = coc ρ (fun x => (D x).map red) g := by
  have hi : ((ρA g)⁻¹).val.map red = ((ρ g)⁻¹).val := by rw [← map_inv,hred,map_inv]
  rw [coc, coc, Matrix.map_mul, hi]

omit [Group G] [TopologicalSpace G] in
theorem map_dtrace (red : A →ₐ[R] K) (D : G → M A) (g : G) :
    dtrace (fun x => (D x).map red) g = red (dtrace D g) := by
  rw [dtrace,dtrace,Matrix.trace_fin_two,Matrix.trace_fin_two,map_add]
  rfl

/-- A nonzero reduced scalar derivation forces a nonzero value on the
chosen generator of tame inertia for any of its first-order realizations. -/
theorem Hyp.direct_inertia (h : Hyp π ρ q f s z degree)
    (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (hv : ∀ i, v i = w i • t (points i))
    (red : A →ₐ[R] K) (hred : ∀ g, (ρA g).val.map red = (ρ g).val)
    (δ : derivations ((Algebra.ofId R A).comp aug))
    (hne : RankOne.reduce red δ ≠ 0)
    (hD : Deriv ρA D) (hc : IsLocallyConstant (coc ρA D))
    (htr : ∀ g, dtrace D g = δ.val (t g)) : red (upper ρA D z) ≠ 0 := by
  have hc' : IsLocallyConstant (coc ρ (fun g => (D g).map red)) := by
    rw [show coc ρ (fun g => (D g).map red) = (fun x : M A => x.map red) ∘ coc ρA D
      from funext fun g => (map_cocycle red hred D g).symm]
    exact hc.comp _
  rw [upper, ← Matrix.map_apply (f := red), map_cocycle red hred]
  refine h.derivation_inertia hne v hgen points (fun i => algebraMap R K (w i))
    (map_derivative red hred hD) hc' ?_
  intro i
  rw [RankOne.reduce_apply,hv,map_smul,map_smul,Algebra.smul_def,map_dtrace,htr]

theorem Hyp.direct_generator_inertia [IsNoetherianRing R] [Module.Finite R T]
    (h : Hyp π ρ q f s z degree)
    (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (hv : ∀ i, v i = w i • t (points i))
    (hdim : Module.finrank K (derivations ((Algebra.ofId R K).comp aug)) ≤ 1)
    (hs : Function.Surjective (algebraMap R K))
    (hj : RingHom.ker (algebraMap R K) ≤ (⊥ : Ideal R).jacobson)
    (hcong : ∀ x ∈ Module.annihilator T (Cotangent.I aug), algebraMap R A (aug x) = 0)
    (red : A →ₐ[R] K) (hred : ∀ g, (ρA g).val.map red = (ρ g).val)
    (δ : derivations ((Algebra.ofId R A).comp aug))
    (hδ : ∀ ε : derivations ((Algebra.ofId R A).comp aug), ∃ a : A, a • δ = ε)
    (hD : Deriv ρA D) (hc : IsLocallyConstant (coc ρA D))
    (htr : ∀ g, dtrace D g = δ.val (t g)) : red (upper ρA D z) ≠ 0 := by
  apply h.direct_inertia hgen hv red hred δ _ hD hc htr
  apply RankOne.reduce_ne_zero
  exact Cotangent.generator_not_zero K A aug hs hj hdim hcong δ hδ red.toRingHom

end Reduction


section Table

variable {D : G → M A}
  {E Fun H Div : Type*} [AddCommGroup E] [AddCommGroup Div] [CommGroup Fun] [CommGroup H]
  [Finite H] [IsCyclic H]

omit [TopologicalSpace G] in
/-- Evaluate the first-order representation on a lifted Frobenius. -/
theorem direct_point_value (hD : Deriv ρA D) (δ : T →ₗ[R] A)
    (htr : ∀ g, dtrace D g = δ (t g)) (u : Rˣ) (i : I) (g : G)
    (hs : (ρA g).val = swap A) (hv : v i = u.val • t g) :
    upper ρA D (g^2) = normalized δ u v i := by
  rw [hD.upper_sq g hs,htr,normalized,hv,map_smul,smul_smul,Units.inv_mul,one_smul]

/-- The reduction of inertia supplies one unit simultaneously for
every nonzero point on the covering curve. -/
theorem Hyp.direct_generator_table [IsNoetherianRing R] [Module.Finite R T]
    (h : Hyp π ρ q f s z degree)
    (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (hv : ∀ i, v i = w i • t (points i))
    (hdim : Module.finrank K (derivations ((Algebra.ofId R K).comp aug)) ≤ 1)
    (hs : Function.Surjective (algebraMap R K))
    (hj : RingHom.ker (algebraMap R K) ≤ (⊥ : Ideal R).jacobson)
    (hcong : ∀ x ∈ Module.annihilator T (Cotangent.I aug), algebraMap R A (aug x) = 0)
    (red : A →ₐ[R] K) [IsLocalHom red.toRingHom] (hred : ∀ g, (ρA g).val.map red = (ρ g).val)
    (δ : derivations ((Algebra.ofId R A).comp aug))
    (hδ : ∀ ε : derivations ((Algebra.ofId R A).comp aug), ∃ a : A, a • δ = ε)
    (hD : Deriv ρA D) (hc : IsLocallyConstant (coc ρA D))
    (htr : ∀ g, dtrace D g = δ.val (t g))
    (u : Rˣ) (φ : E → I) (div : Fun → Div) (b : Div →+ A) (pt : E → Div) (frob : E → G)
    (hpt : ∀ x, (ρA (frob x)).val = swap A ∧ v (φ x) = u.val • t (frob x))
    (hb : ∀ x, b (pt x) = upper ρA D (frob x ^ 2))
    (hin : upper ρA D z ∈ AddSubgroup.closure (Set.range (b ∘ div)))
    {r : Fun →* Four H} {pull : Fun → Fun} {q₀ : ℕ} {unitQ : Aˣ} {L : H → A}
    (ray : Ray r pull q₀ unitQ L (b ∘ div)) (ho : 4 < orderOf (red unitQ.val)) :
    ∃ c : A, IsUnit c ∧ ∀ (U : E) (a : Fun),
      div a = pt U + pt (-U) - 2 • pt 0 → (r a).2.1 = (r a).1 ^ q₀ →
      pairValue (normalized δ.val u v ∘ φ) U = 2*c*L (r a).1 := by
  have hn := h.direct_generator_inertia hgen hv hdim hs hj hcong red hred δ hδ hD hc htr
  refine point_table div b pt _ ?_ ray red.toRingHom ho
    (principal_nonzero red.toRingHom (b ∘ div) hin hn)
  intro x
  exact (hb x).trans (direct_point_value hD δ.val htr u (φ x) (frob x)
    (hpt x).1 (hpt x).2)

end Table

end BinaryHecke.GaloisBound
