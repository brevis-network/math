import BinaryHecke.GaloisArithmetic
import BinaryHecke.GaloisLocal
import BinaryHecke.Parameters

/-!
# The integral length bound from one extra digit

Let the degree of the cyclic cover be 2m. At the marked degree-two point
the upper diagonal entry of the old Frobenius is an m-th root of unity.
If an infinitesimal variation over A has a unit upper inertia entry, the
tame relation forces q^(2m) = 1 in A. We apply this with A of characteristic
p^(e+1), one digit beyond the exact p-part of q^(2m)-1.

This proves the upper bound on the *integral* cotangent module. Together
with the independent congruence lower bound, it determines that module
before reduction. The proof works with a representation on the local
factor of the integral algebra, allowing the algebra itself to have
other factors.
-/

noncomputable section

namespace BinaryHecke.InertiaBound

open Cocycle GaloisBound Duality

variable {G Q R T A K : Type*} [Group G] [TopologicalSpace G]
  [CommRing R] [CommRing T] [Algebra R T] [CommRing A]

section Tame

variable {ρA : G →* (M A)ˣ} {D : G → M A}

/-- The old diagonal entry at Frobenius is called u. In the notation
of the paper this u is the square of the chosen d-th root. -/
structure Marked (ρA : G →* (M A)ˣ) (f z : G) (u : Aˣ) (q m : ℕ) : Prop where
  inertia : ρA z = 1
  frob : (ρA f).val = diag u
  period : u.val^m = 1
  wild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2)

variable {f z : G} {u : Aˣ} {q m : ℕ}

theorem Marked.tame (H : Marked ρA f z u q m)
    (hD : Deriv ρA D) (hc : IsLocallyConstant (coc ρA D)) (h2 : IsUnit (2:A)) :
    (q:A)^2 * upper ρA D z = u.val^2 * upper ρA D z := by
  have ha : AddOn ρA (upper ρA D) := fun g t hg _ => hD.upper_add g t hg
  have hu : IsLocallyConstant (upper ρA D) := hc.comp (fun X => X 0 1)
  exact (ha.tame hu h2 H.inertia H.wild).symm.trans (hD.upper_conj f z H.frob H.inertia)

/-- Raising the tame identity to the half-degree bypasses the need to
compute the valuation of the difference of the two eigenvalues. -/
theorem Marked.period_of_unit (H : Marked ρA f z u q m)
    (hD : Deriv ρA D) (hc : IsLocallyConstant (coc ρA D)) (h2 : IsUnit (2:A))
    (hz : IsUnit (upper ρA D z)) : (q:A)^(2*m) = 1 := by
  rw [pow_mul, hz.mul_right_cancel (H.tame hD hc h2), ← pow_mul, Nat.mul_comm,
    pow_mul, H.period, one_pow]

/-- The obstruction at one extra digit follows from the elementary
integer valuation, without using any p-adic lifting properties. -/
theorem extra_digit {p e : ℕ} [CharP A (p^(e+1))]
    (hq : 0 < q) (he : ¬p^(e+1) ∣ q^(2*m)-1) :
    (q:A)^(2*m) ≠ 1 := by
  intro h
  apply he
  rw [← CharP.cast_eq_zero_iff A, Nat.cast_sub (Nat.one_le_pow _ _ hq),
    Nat.cast_pow, Nat.cast_one, h, sub_self]

open Parameters

theorem retained_extra_digit {n a s N C : ℕ} (H : Good n a s q N C)
    (p : (remaining n q C).primeFactors)
    [CharP A ((p:ℕ)^((remaining n q C).factorization (p:ℕ) + 1))] :
    (q:A)^(2*n) ≠ 1 := by
  apply extra_digit H.q_pos
  rw [← H.N_eq]
  exact (H.prime_power p).2

end Tame

section Annihilator

variable {p : R} {e : ℕ}

/-- The only divisibility property required of the uniformizer. -/
theorem dvd_pow (hp : ∀ x : R, ¬p ∣ x → IsUnit x) {x : R}
    (hx : ¬p^(e+1) ∣ x) : x ∣ p^e := by
  induction e generalizing x with
  | zero =>
    rw [pow_one] at hx
    exact (hp x hx).dvd
  | succ e ih =>
    by_cases h : p ∣ x
    · obtain ⟨y,rfl⟩ := h
      have hy : ¬p^(e+1) ∣ y := fun hy =>
        hx (by rw [pow_succ']; exact mul_dvd_mul_left _ hy)
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih hy)
    · exact (hp x h).dvd

variable [Field K] [Algebra R K] [IsNoetherianRing R] [Module.Finite R T]
  {aug : T →ₐ[R] R}

/-- A witness in the congruence ideal not divisible by the next power
gives the upper bound on the whole cotangent module. -/
theorem annihilates (K : Type*) [Field K] [Algebra R K]
    (hs : Function.Surjective (algebraMap R K))
    (hj : RingHom.ker (algebraMap R K) ≤ (⊥ : Ideal R).jacobson)
    (hdim : Module.finrank K (derivations ((Algebra.ofId R K).comp aug)) ≤ 1)
    (hp : ∀ x : R, ¬p ∣ x → IsUnit x)
    (hu : ∃ t ∈ Module.annihilator T (Cotangent.I aug), ¬p^(e+1) ∣ aug t) :
    p^e ∈ Module.annihilator R (Cotangent.C aug) := by
  obtain ⟨x,hx⟩ := Cotangent.cyclic K aug hs hj hdim
  obtain ⟨t,ht,he⟩ := hu
  have : IsNoetherianRing T := IsNoetherianRing.of_finite R T
  refine Ideal.mem_of_dvd _ (dvd_pow hp he) ?_
  exact (Cotangent.ann_iff aug x (IsNoetherian.noetherian _) hx _).mpr ⟨t,ht,rfl⟩

/-- Exact integral quotient from matching divisibility bounds. -/
theorem exact_of_bounds (K : Type*) [Field K] [Algebra R K]
    (hs : Function.Surjective (algebraMap R K))
    (hj : RingHom.ker (algebraMap R K) ≤ (⊥ : Ideal R).jacobson)
    (hdim : Module.finrank K (derivations ((Algebra.ofId R K).comp aug)) ≤ 1)
    (hp : ∀ x : R, ¬p ∣ x → IsUnit x)
    (hu : ∃ t ∈ Module.annihilator T (Cotangent.I aug), ¬p^(e+1) ∣ aug t)
    (hl : ∀ t ∈ Module.annihilator T (Cotangent.I aug), p^e ∣ aug t) :
    Nonempty (Cotangent.C aug ≃ₗ[R] (R ⧸ Ideal.span {p^e})) := by
  have hkill := annihilates K hs hj hdim hp hu
  obtain ⟨x,hx⟩ := Cotangent.cyclic K aug hs hj hdim
  have : IsNoetherianRing T := IsNoetherianRing.of_finite R T
  let g := LinearMap.toSpanSingleton R (Cotangent.C aug) ((Cotangent.I aug).toCotangent x)
  have hsurj : Function.Surjective g := hx
  have hk : LinearMap.ker g = Ideal.span {p^e} := by
    apply le_antisymm
    · intro r hr
      obtain ⟨t,ht,htr⟩ := Cotangent.lift_annihilator aug x (IsNoetherian.noetherian _)
        hx (r := r) hr
      rw [Ideal.mem_span_singleton, ← htr]
      exact hl t ht
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact Module.mem_annihilator.mp hkill _
  exact ⟨(g.quotKerEquivOfSurjective hsurj).symm.trans
    ((LinearMap.ker g).quotEquivOfEq _ hk)⟩

end Annihilator

section Integral

variable {B I : Type*} [CommRing B] [Algebra R B] [Algebra R A]
  [Field K] [Algebra R K] [Group Q] [Fintype Q] [IsNoetherianRing R] [Module.Finite R T]
  {π : G →* Q} {ρ : G →* (M K)ˣ} {qbar : Kˣ} {f s z : G} {degree : G → K}
  {j : T →ₐ[R] B} {aug : B →ₐ[R] R} {σ : G →* (M B)ˣ} {ρA : G →* (M A)ˣ}
  {v : I → T} {points : I → G} {w : I → R}
  {u : Aˣ} {q m e : ℕ} {p : R}

/-- Data at the next coefficient precision. Continuity concerns the
locally constant finite-valued reductions of the integral matrices.
The reduction map is local, so a nonzero residual value detects a unit. -/
structure Next (aug : B →ₐ[R] R) (σ : G →* (M B)ˣ) (ρA : G →* (M A)ˣ)
    (f z : G) (u : Aˣ) (q m : ℕ) : Prop where
  specialize : ∀ g, (σ g).val.map ((Algebra.ofId R A).comp aug) = (ρA g).val
  locally : ∀ δ : derivations ((Algebra.ofId R A).comp aug),
    IsLocallyConstant (coc ρA (Differentiate.matrix σ δ.val))
  marked : Marked ρA f z u q m
  gap : (q:A)^(2*m) ≠ 1

omit [IsNoetherianRing R] in
/-- Continuity of the integral entries suffices, with no topology on
the coefficient ring A. Each finite quotient used for A has open kernel
in the coefficient module. -/
theorem Next.of_continuous [TopologicalSpace B] [IsTopologicalAddGroup B]
    (hopen : IsOpen {b : B | b ∈ RingHom.ker (algebraMap R A) •
      (⊤ : Submodule R B)})
    (hc : ∀ i j, Continuous (fun g => (σ g).val i j))
    (hs : ∀ g, (σ g).val.map ((Algebra.ofId R A).comp aug) = (ρA g).val)
    (hm : Marked ρA f z u q m) (hg : (q:A)^(2*m) ≠ 1) :
    Next aug σ ρA f z u q m := by
  refine ⟨hs, fun δ => ?_, hm, hg⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  let J := RingHom.ker (algebraMap R A) • (⊤ : Submodule R B)
  let U := ⋂ i, ⋂ j, {g | (σ g).val i j - (σ x).val i j ∈ J}
  refine ⟨U, ?_, ?_, ?_⟩
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hopen.preimage ((hc i j).sub continuous_const)
  · exact Set.mem_iInter.mpr fun _ => Set.mem_iInter.mpr fun _ =>
      by simp only [Set.mem_ofPred, sub_self, J.zero_mem]
  intro y hy
  have he (l : B →ₗ[R] A) : (σ y).val.map l = (σ x).val.map l := by
    have hz : J ≤ LinearMap.ker l := by
      apply Submodule.smul_le.mpr
      intro r hr b _
      rw [LinearMap.mem_ker, map_smul, Algebra.smul_def, RingHom.mem_ker.mp hr, zero_mul]
    ext i j
    exact sub_eq_zero.mp ((map_sub l _ _).symm.trans (LinearMap.mem_ker.mp
      (hz (Set.mem_iInter.mp (Set.mem_iInter.mp hy i) j))))
  have hρ : ρA y = ρA x := Units.ext (by
    rw [← hs, ← hs]
    exact he ((Algebra.ofId R A).comp aug).toLinearMap)
  rw [coc, coc, Differentiate.matrix, Differentiate.matrix, hρ, he δ.val]

omit [IsNoetherianRing R] in
/-- No derivation at the next precision can reduce to a nonzero
derivation in the residue field. -/
theorem Next.reduce_zero
    (N : Next aug σ ρA f z u q m) (H : Hyp π ρ qbar f s z degree)
    {b : I → B} (hgen : Algebra.adjoin R (Set.range b) = ⊤)
    (interp : Interpolates ((Algebra.ofId R K).comp aug) b points w σ ρ)
    (red : A →ₐ[R] K) [IsLocalHom red.toRingHom]
    (δ : derivations ((Algebra.ofId R A).comp aug)) :
    RankOne.reduce red δ = 0 := by
  by_contra hn
  have he := H.inertia_of_reduction hgen interp N.specialize red δ hn
  have hu : IsUnit (upper ρA (Differentiate.matrix σ δ.val) z) :=
    isUnit_of_map_unit red.toRingHom _ he.isUnit
  have h2 : IsUnit (2:A) := by
    apply isUnit_of_map_unit red.toRingHom
    rw [map_ofNat]
    exact H.two.isUnit
  have hD := Differentiate.derivative (mem_derivations.mp δ.property) N.specialize
    interp.determinant
  exact N.gap (N.marked.period_of_unit hD (N.locally δ) h2 hu)

/-- The image of the annihilator in the full operator algebra cannot
be contained in the next power of the uniformizer. Otherwise a generator
over A would remain nonzero in the residue field. -/
theorem Next.witness
    (N : Next aug σ ρA f z u q m) (H : Hyp π ρ qbar f s z degree)
    (hj : LocalFactor.Projects j) (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (interp : Interpolates ((Algebra.ofId R K).comp aug) (j ∘ v) points w σ ρ)
    (red : A →ₐ[R] K) [IsLocalHom red.toRingHom]
    (hs : Function.Surjective (algebraMap R K))
    (hr : RingHom.ker (algebraMap R K) ≤ (⊥ : Ideal R).jacobson)
    (hzero : algebraMap R A (p^(e+1)) = 0) :
    ∃ t ∈ Module.annihilator T (Cotangent.I (aug.comp j)), ¬p^(e+1) ∣ aug (j t) := by
  by_contra! h
  have hcong : ∀ t ∈ Module.annihilator T (Cotangent.I (aug.comp j)),
      algebraMap R A (aug (j t)) = 0 := by
    intro t ht
    obtain ⟨r,hr'⟩ := h t ht
    rw [hr', map_mul, hzero, zero_mul]
  have : Module.Finite R B := Module.Finite.of_surjective j.toLinearMap hj.onto
  have hg := hj.generators v hgen
  have hd := H.residual_dimension hg interp
  have hl := hj.congruence (A := A) hcong
  obtain ⟨E⟩ := Cotangent.rank_one K A aug hs hr hd hl
  let δ := E.symm 1
  have hδ : ∀ ε : derivations ((Algebra.ofId R A).comp aug), ∃ a : A, a • δ = ε := by
    intro ε
    refine ⟨E ε, E.injective ?_⟩
    rw [map_smul, show E δ = 1 from E.apply_symm_apply _, smul_eq_mul, mul_one]
  have hn := RankOne.reduce_ne_zero red δ
    (Cotangent.generator_not_zero K A aug hs hr hd hl δ hδ red.toRingHom)
  exact hn (N.reduce_zero H hg interp red δ)

/-- Integral upper bound on the whole cotangent module, using the
representation over the local factor of the Hecke algebra. -/
theorem Next.upper_bound
    (N : Next aug σ ρA f z u q m) (H : Hyp π ρ qbar f s z degree)
    (hj : LocalFactor.Projects j) (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (interp : Interpolates ((Algebra.ofId R K).comp aug) (j ∘ v) points w σ ρ)
    (red : A →ₐ[R] K) [IsLocalHom red.toRingHom]
    (hs : Function.Surjective (algebraMap R K))
    (hr : RingHom.ker (algebraMap R K) ≤ (⊥ : Ideal R).jacobson)
    (hp : ∀ x : R, ¬p ∣ x → IsUnit x) (hzero : algebraMap R A (p^(e+1)) = 0) :
    p^e ∈ Module.annihilator R (Cotangent.C (aug.comp j)) :=
  annihilates K hs hr (H.full_residual_dimension hj hgen interp) hp
    (N.witness H hj hgen interp red hs hr hzero)

/-- The integral cotangent module itself, with the lower bound supplied
by a congruence in the full algebra. -/
theorem Next.exact_cotangent
    (N : Next aug σ ρA f z u q m) (H : Hyp π ρ qbar f s z degree)
    (hj : LocalFactor.Projects j) (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (interp : Interpolates ((Algebra.ofId R K).comp aug) (j ∘ v) points w σ ρ)
    (red : A →ₐ[R] K) [IsLocalHom red.toRingHom]
    (hs : Function.Surjective (algebraMap R K))
    (hr : RingHom.ker (algebraMap R K) ≤ (⊥ : Ideal R).jacobson)
    (hp : ∀ x : R, ¬p ∣ x → IsUnit x) (hzero : algebraMap R A (p^(e+1)) = 0)
    (hl : ∀ t ∈ Module.annihilator T (Cotangent.I (aug.comp j)), p^e ∣ aug (j t)) :
    Nonempty (Cotangent.C (aug.comp j) ≃ₗ[R] (R ⧸ Ideal.span {p^e})) :=
  exact_of_bounds K hs hr (H.full_residual_dimension hj hgen interp) hp
    (N.witness H hj hgen interp red hs hr hzero) hl

end Integral

end BinaryHecke.InertiaBound
