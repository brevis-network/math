import BinaryHecke.Cotangent
import BinaryHecke.Sparse
import BinaryHecke.Support

/-!
# From the local Hecke algebra to a single composite matrix

The local argument uses a perfect pairing and a realization of the
operator rows on the cusp lattice. The solver uses only the composite
matrix. Its actual scalar columns determine a unique generating
derivation at every prime power.
-/

namespace BinaryHecke.Sparse.System

open Matrix

variable {F X Y I : Type*} [Fintype F]
  {R T S : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup S] [Module R S] [Module T S] [IsScalarTower R T S]

section Local

variable {A : Type*} [CommRing A] (D : System A F X Y I)

/-- The precise local hypotheses of the two composite solves. -/
def LocalInputs : Prop :=
  (∃! f, Support.Normalized D.frame f) ∧
    ∀ f, Support.Normalized D.frame f →
      Nonempty (Support.directions D.frame f ≃ₗ[A] A)

variable [Algebra R A] [Module A S] [SMulCommClass T A S] [IsScalarTower R A S]
  {w : S →ₗ[A] A} {v : I → T}

/-- Derive the local hypotheses without choosing a lift of an eigenvector
or a basis for the tangent directions. -/
theorem local_inputs (k : Type*) [Field k] [Algebra R k]
    [IsNoetherianRing R] [Module.Finite R T] {aug : T →ₐ[R] R}
    (E : Support.Realization D.frame w ((Algebra.ofId R A).comp aug) v)
    (hp : Function.Bijective (Duality.pair R T w))
    (hv : Algebra.adjoin R (Set.range v) = ⊤)
    (hs : Function.Surjective (algebraMap R k))
    (hj : RingHom.ker (algebraMap R k) ≤ (⊥ : Ideal R).jacobson)
    (hdim : Module.finrank k (Duality.derivations ((Algebra.ofId R k).comp aug)) ≤ 1)
    (hcong : ∀ t ∈ Module.annihilator T (Cotangent.I aug), algebraMap R A (aug t) = 0) :
    D.LocalInputs := by
  refine ⟨E.normalized_existsUnique hp hv, fun f hf => ?_⟩
  obtain ⟨e, _⟩ := E.exists_tangentEquiv hp hv hf
  obtain ⟨d⟩ := Cotangent.rank_one k A aug hs hj hdim hcong
  exact ⟨e.trans d⟩

/-- Any generating direction on the support gives a generating derivation.
Its scalar coordinates are precisely the values on the operators. -/
theorem direction_derivation {χ : T →ₐ[R] A}
    (E : Support.Realization D.frame w χ v)
    (hp : Function.Bijective (Duality.pair R T w))
    (hv : Algebra.adjoin R (Set.range v) = ⊤)
    {f : F → A} (hf : Support.Normalized D.frame f)
    (z : Support.directions D.frame f)
    (hz : ∀ y : Support.directions D.frame f, ∃ a : A, a • z = y) :
    ∃ δ : Duality.derivations χ, (∀ ε : Duality.derivations χ, ∃ a : A, a • δ = ε) ∧
      ∀ i, δ.val (v i) = z.val.2 i := by
  obtain ⟨e, he⟩ := E.exists_tangentEquiv hp hv hf
  refine ⟨e z, fun ε => ?_, he z⟩
  obtain ⟨a, ha⟩ := hz (e.symm ε)
  exact ⟨a, (e.map_smul a z).symm.trans ((congrArg e ha).trans (e.apply_symm_apply ε))⟩

end Local

section Global

variable {L : ℕ} [NeZero L] [Fintype I] [DecidableEq I] (D : System (ZMod L) F X Y I)

/-- Local inputs may come from different integral Hecke algebras at
different primes. Only the finite matrices are shared. -/
theorem solve_of_local (h : ∀ p : L.primeFactors, (D.map (CRT.red p)).LocalInputs) :
    ∃! f : F → ZMod L, D.main *ᵥ f = rhs (ZMod L) X Y I ∧
      Nonempty (CRT.solution (D.tangent f) ≃ₗ[ZMod L] ZMod L) ∧
      ∃ z : CRT.solution (D.tangent f), CRT.Generates L z :=
  D.solve (fun p => (h p).1) (fun p => (h p).2)

variable (p : L.primeFactors)
  [Algebra R (ZMod (CRT.modN p))] [Module (ZMod (CRT.modN p)) S]
  [SMulCommClass T (ZMod (CRT.modN p)) S] [IsScalarTower R (ZMod (CRT.modN p)) S]
  {w : S →ₗ[ZMod (CRT.modN p)] ZMod (CRT.modN p)} {v : I → T}
  {χ : T →ₐ[R] ZMod (CRT.modN p)}
  (E : Support.Realization (D.map (CRT.red p)).frame w χ v)
  (hp : Function.Bijective (Duality.pair R T w))
  (hv : Algebra.adjoin R (Set.range v) = ⊤)
  (f : F → ZMod L) (hf : D.main *ᵥ f = rhs (ZMod L) X Y I)
  (z : CRT.solution (D.tangent f)) (hz : CRT.Generates L z)

include E hp hv hf hz

/-- The actual global generator, restricted to one prime power, gives
a generating local derivation with exactly the scalar column readouts. -/
theorem global_derivation :
    ∃ δ : Duality.derivations χ, CRT.Generates (CRT.modN p) δ ∧
      ∀ i, δ.val (v i) = CRT.red p (z.val (.inr i)) :=
  (D.map (CRT.red p)).direction_derivation E hp hv (D.normalized_at_prime f hf p)
    (D.localDirection f z p) (D.local_generator f z hz p)

/-- Any other construction of a derivation with these readouts gives
the same element. -/
theorem global_derivation_unique :
    ∃! δ : Duality.derivations χ, CRT.Generates (CRT.modN p) δ ∧
      ∀ i, δ.val (v i) = CRT.red p (z.val (.inr i)) := by
  obtain ⟨δ, hδ, hread⟩ := D.global_derivation p E hp hv f hf z hz
  refine ⟨δ, ⟨hδ, hread⟩, fun ε hε => ?_⟩
  exact Duality.derivation_ext v hv fun i => (hε.2 i).trans (hread i).symm

end Global

end BinaryHecke.Sparse.System
