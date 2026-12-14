import BinaryHecke.Finish
import BinaryHecke.Residues
import BinaryHecke.SparseBridge

/-!
# Joining local Hecke calculations to the binary-field solver

Two finite matrices over the retained composite modulus are used. The
input to the decoder consists solely of three entries of the second
solution for each point, with multiplicities.  Neither a local
representation nor a logarithm witness is an algorithmic input.
-/

namespace BinaryHecke

namespace Elliptic.Data

variable {q d : ℕ} {E K : Type*} [AddCommGroup E] [Field K] (D : Data q d E K)

/-- The rational points of the quadratic twist. -/
def twist : AddSubgroup E where
  carrier := {x | D.π x = -x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change D.π x = -x at hx
    change D.π y = -y at hy
    change D.π (x+y) = -(x+y)
    rw [map_add,hx,hy,neg_add]
  neg_mem' := by
    intro x hx
    change D.π x = -x at hx
    change D.π (-x) = - -x
    rw [map_neg,hx]

@[simp] theorem mem_twist (x : E) : x ∈ D.twist ↔ D.π x = -x := Iff.rfl

end Elliptic.Data

namespace Bridge

open Matrix CRT BinaryKummer Residues Parameters

variable {A E I : Type*} [CommRing A] [AddCommGroup E]

/-- A single scale works on all nonzero points. There is no required
value of a logarithm at the origin. -/
def Relative (φ : E → I) (v : I → A) (t : E → A) : Prop :=
  ∃ b : A, IsUnit b ∧ ∀ x, x ≠ 0 → pairValue (v ∘ φ) x = b * t x

variable {F X Y : Type*} [Fintype F]

/-- The two properties of one prime-power component used by the
assembly. These are proved from the integral algebra separately. -/
structure Component (B : Sparse.System A F X Y I) (φ : E → I) (t : E → A) : Prop where
  input : B.LocalInputs
  values : ∀ f, Support.Normalized B.frame f → ∀ z : Support.directions B.frame f,
    (∀ y, ∃ a : A, a • z = y) → Relative φ z.val.2 t

section Local

variable {R T S : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [Algebra R A] [AddCommGroup S] [Module R S] [Module T S] [IsScalarTower R T S]
  [Module A S] [SMulCommClass T A S] [IsScalarTower R A S]
  [IsNoetherianRing R] [Module.Finite R T]
  {w : S →ₗ[A] A} {aug : T →ₐ[R] R} {v : I → T}
  {B : Sparse.System A F X Y I} {φ : E → I} {t : E → A}

/-- A perfect integral realization, a residual upper bound, the old-line
congruence and the values of a generating derivation suffice. -/
theorem component (k : Type*) [Field k] [Algebra R k]
    (ev : Support.Realization B.frame w ((Algebra.ofId R A).comp aug) v)
    (hp : Function.Bijective (Duality.pair R T w))
    (hv : Algebra.adjoin R (Set.range v) = ⊤)
    (hs : Function.Surjective (algebraMap R k))
    (hj : RingHom.ker (algebraMap R k) ≤ (⊥ : Ideal R).jacobson)
    (hdim : Module.finrank k (Duality.derivations ((Algebra.ofId R k).comp aug)) ≤ 1)
    (hcong : ∀ a ∈ Module.annihilator T (Cotangent.I aug), algebraMap R A (aug a) = 0)
    (hread : ∀ δ : Duality.derivations ((Algebra.ofId R A).comp aug),
      (∀ ε, ∃ a : A, a • δ = ε) → Relative φ (δ.val ∘ v) t) :
    Component B φ t := by
  refine ⟨B.local_inputs k ev hp hv hs hj hdim hcong, ?_⟩
  intro f hf z hz
  obtain ⟨δ,hδ,hvδ⟩ := B.direction_derivation ev hp hv hf z hz
  rw [show z.val.2 = δ.val ∘ v by exact (funext hvδ).symm]
  exact hread δ hδ

end Local

variable {L : ℕ} [NeZero L]
  [DecidableEq I] [Fintype I] (B : Sparse.System (ZMod L) F X Y I)

/-- Existence and exact rank for the two matrices at once. -/
theorem systems {φ : E → I} {t : E → ZMod L}
    (h : ∀ p : L.primeFactors, Component (B.map (red p)) φ (red p ∘ t)) :
    ∃! f : F → ZMod L, B.main *ᵥ f = Sparse.rhs (ZMod L) X Y I ∧
      Nonempty (solution (B.tangent f) ≃ₗ[ZMod L] ZMod L) ∧
      ∃ z : solution (B.tangent f), Generates L z :=
  B.solve_of_local (fun p => (h p).input)

/-- Unit multiples obtained locally turn into one unit for the actual
scalar columns over the composite ring. -/
theorem relative {φ : E → I} {t : E → ZMod L}
    (h : ∀ p : L.primeFactors, Component (B.map (red p)) φ (red p ∘ t))
    (f : F → ZMod L) (hf : B.main *ᵥ f = Sparse.rhs (ZMod L) X Y I)
    (z : solution (B.tangent f)) (hz : Generates L z) :
    Relative φ (z.val ∘ Sum.inr) t := by
  have hp (p : L.primeFactors) := (h p).values _ (B.normalized_at_prime f hf p)
    (B.localDirection f z p) (B.local_generator f z hz p)
  choose b hb he using hp
  refine ⟨glue b,glue_unit b hb,fun x hx => CRT.ext fun p => ?_⟩
  simpa only [pairValue,Function.comp_apply,map_sub,map_add,map_mul,map_ofNat,
    Sparse.System.localDirection_scalar, red_glue] using he p x hx

section Elliptic

variable {q N : ℕ} {K : Type*} [Field K] {D : Elliptic.Data q N E K}

/-- The three-column readout. Outside the twist it is zero by convention. -/
def extract [DecidableEq E] (D : Elliptic.Data q N E K) (φ : D.twist → I)
    (v : I → A) (x : E) : A :=
  if h : D.π x = -x then pairValue (v ∘ φ) (⟨x,h⟩ : D.twist) else 0

/-- The logarithm witness is used only in the proof. -/
def target (D : Elliptic.Data q N E K) (W : Projection K (q^N-1) L)
    (x : D.twist) : ZMod L := W.log (D.alpha + D.x x.val)

theorem readout [DecidableEq E] (φ : D.twist → I) (W : Projection K (q^N-1) L)
    (h : ∀ p : L.primeFactors, Component (B.map (red p)) φ (red p ∘ target D W))
    (f : F → ZMod L) (hf : B.main *ᵥ f = Sparse.rhs (ZMod L) X Y I)
    (z : solution (B.tangent f)) (hz : Generates L z) :
    Finish.Relative D W (extract D φ (z.val ∘ Sum.inr)) := by
  obtain ⟨b,hb,he⟩ := relative B h f hf z hz
  refine ⟨b,hb,fun x hx hπ => ?_⟩
  rw [extract, dif_pos hπ]
  exact he ⟨x,hπ⟩ (fun h₀ => hx (congrArg Subtype.val h₀))

end Elliptic

end Bridge

end BinaryHecke
