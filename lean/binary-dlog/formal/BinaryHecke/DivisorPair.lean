import BinaryHecke.Divisor
import BinaryHecke.FirstRow
import BinaryHecke.FinitePair

/-!
# From geometric modification charts to the bounded operator pairing

The inputs are finite extension spaces, the two local branches of the
modification correspondence, and the comparison of integral functions
with their reductions. A transverse fiber can be parametrized from any
starting lift. There is no requirement of compatibility among those
choices. We obtain the integral pairing for explicit products of Hecke
polynomials at the places of the prescribed list.
-/

namespace BinaryHecke.Divisor

open Fourier Module

universe u

variable {k R E X Y U : Type*} [Field k] [CommRing R]

section Torsor

variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U]
  [Module k X] [Module k Y] [Module k U] [Fintype U]

/-- Different choices of the origin of a transverse fiber give the
same sum, even for a connecting map with nonzero kernel. -/
theorem transverse_lifts (p : Y →ₗ[k] X) (δ : U →ₗ[k] Y)
    (hp : Function.Surjective p) (hδ : LinearMap.range δ = LinearMap.ker p) :
    ∃ L : X × U →ₗ[k] Y, Function.Surjective L ∧ (∀ x t, p (L (x,t)) = x) ∧
      ∀ (G : Y → R) x y, p y = x → ∑ t, G (y + δ t) = ∑ t, G (L (x,t)) := by
  obtain ⟨σ,hσ⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hs : ∀ x, p (σ x) = x := fun x => DFunLike.congr_fun hσ x
  have lift (x : X) (y : Y) (hy : p y = x) : ∃ t, δ t = y - σ x := by
    have h : y - σ x ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker,map_sub,hy,hs,sub_self]
    rwa [← hδ] at h
  refine ⟨σ.coprod δ,?_,?_,?_⟩
  · intro y
    obtain ⟨t,ht⟩ := lift (p y) y rfl
    exact ⟨(p y,t),by change σ (p y) + δ t = y; rw [ht,add_sub_cancel]⟩
  · intro x t
    have ht : δ t ∈ LinearMap.ker p := hδ ▸ LinearMap.mem_range_self δ t
    change p (σ x + δ t) = x
    rw [map_add,hs,LinearMap.mem_ker.mp ht,add_zero]
  · intro G x y hy
    obtain ⟨b,hb⟩ := lift x y hy
    apply Fintype.sum_equiv (Equiv.addLeft b)
    intro t
    change G (y + δ t) = G (σ x + δ (b+t))
    rw [map_add,← add_assoc,hb,add_sub_cancel]

end Torsor

/-- Geometric local maps for adding one copy of a good place of
degree r. The transverse map p is pushforward along the subline.
The map s gives the single aligned direction. -/
structure Branch (M N : Model k E) (r : ℕ) where
  U : Type u
  Z : Type u
  [addU : AddCommGroup U]
  [addZ : AddCommGroup Z]
  [modU : Module k U]
  [modZ : Module k Z]
  [finU : Fintype U]
  [finZ : Fintype Z]
  residue : Module.finrank k U = r
  p : N.X →ₗ[k] M.X
  δ : U →ₗ[k] N.X
  onto : Function.Surjective p
  exact_range : LinearMap.range δ = LinearMap.ker p
  phase : ∀ y, N.phase y = M.phase (p y)
  s : M.X →ₗ[k] Z
  onto_s : Function.Surjective s
  edge : Z → E

attribute [instance] Branch.addU Branch.addZ Branch.modU Branch.modZ Branch.finU Branch.finZ

section Charts

variable {I J S T : Type*} [AddCommGroup S] [Module R S] [CharP k 2]

/-- The normalized integral or residual coefficient for each model. -/
def Averages (M : I → Model k E) (ev : S → E → R) (a : I → Dual R S) : Prop :=
  ∀ i f, ∑ x, traceSign R ((M i).phase x) * ev f ((M i).edge x) =
    (Fintype.card (M i).X:R) * a i f

variable [Fintype J] [DecidableEq J] {d : J → ℕ} {N : ℕ}
  [CommRing T] [Module T S]

/-- A pointwise Hecke sum over a torsor and a single remaining
direction. The canonical phase on the latter descends exactly when
the predecessor divisor contains the selected place. -/
def Modifications (χ : J → R) (v : J → T)
    (M : Index d N → Model k E) (ev : S → E → R) : Prop :=
  ∀ (m : Index d N) j, 0 < m.val j →
    let a := lower m j
    let b := lower a j
    ∃ H : Branch.{u} (M a) (M m) (d j),
      (∀ f x, ∃ y, H.p y = x ∧
        ev (v j • f) ((M a).edge x) =
          (∑ t, ev f ((M m).edge (y + H.δ t))) + χ j * ev f (H.edge (H.s x))) ∧
      ((a.val j = 0 ∧ ¬LinearMap.ker H.s ≤ LinearMap.ker (M a).phase) ∨
        (0 < a.val j ∧ ∃ e : H.Z ≃ₗ[k] (M b).X,
          (∀ x, (M b).phase (e (H.s x)) = (M a).phase x) ∧
          ∀ z, H.edge z = (M b).edge (e z)))

variable [Fintype k] {χ : J → R} {v : J → T}
  {M : Index d N → Model k E} {ev : S → E → R} {a : Index d N → Dual R S}

/-- Averaging the geometric modifications yields all of the local
coefficient identities required for bounded divisors. -/
theorem local_of_charts (h₂ : IsUnit (2:R)) (ha : Averages M ev a)
    (hmod : Modifications χ v M ev) :
    Local (Fintype.card k:R) χ v a := by
  intro m j hj f
  let c := lower m j
  let b := lower c j
  obtain ⟨H,hpt,hcase⟩ := hmod m j hj
  obtain ⟨L,hL,hp,hl⟩ := transverse_lifts (R:=R) H.p H.δ H.onto H.exact_range
  have hcard : (Fintype.card H.U:R) = (Fintype.card k:R) ^ d j := by
    rw [Module.card_eq_pow_finrank (K:=k), H.residue,Nat.cast_pow]
  rw [← hcard]
  apply Whittaker.local_value (ω:=χ j) h₂ (sign_trace k R) L hL H.s H.onto_s
    (M c).phase (M m).phase (fun x t => by rw [H.phase,hp])
    (fun x => ev (v j • f) ((M c).edge x)) (fun y => ev f ((M m).edge y))
    (fun z => ev f (H.edge z)) _ (ha c (v j • f)) (ha m f)
  · rcases hcase with ⟨hz,hn⟩ | ⟨hpos,e,he,hedge⟩
    · exact Or.inr ⟨if_pos hz,hn⟩
    · refine Or.inl ⟨if_neg hpos.ne', (M b).phase.comp e.toLinearMap, he, ?_⟩
      change ∑ z, traceSign R ((M b).phase (e z)) * ev f (H.edge z) =
        (Fintype.card H.Z:R) * a b f
      rw [Fintype.card_congr e.toEquiv,← ha b f]
      apply Fintype.sum_equiv e.toEquiv
      intro z
      rw [hedge]
      rfl
  · intro x
    obtain ⟨y,hy,hf⟩ := hpt f x
    exact hf.trans (congrArg (· + χ j * ev f (H.edge (H.s x)))
      (hl (fun z => ev f ((M m).edge z)) x y hy))

end Charts

section Pairing

open IsLocalRing

variable {I J S T V B : Type*} [Fintype k] [CharP k 2]
  [AddCommGroup S] [Module R S] [AddCommGroup B]

/-- The explicit trace sign and the finite space average both commute
with coefficient reduction. -/
theorem Averages.compatible {A : Type*} [CommRing A] [Module A B]
    {M : I → Model k E} {ev : S → E → R} {ev' : B → E → A}
    {a : I → Dual R S} {b : I → Dual A B}
    (ha : Averages M ev a) (hb : Averages M ev' b)
    (ρ : R →+* A) (p : S → B) (h₂ : IsUnit (2:R))
    (he : ∀ f z, ev' (p f) z = ρ (ev f z)) :
    ∀ i f, b i (p f) = ρ (a i f) := by
  intro i f
  apply Duality.map_average (k:=k) ρ h₂ _ (ha i f)
  simpa only [map_mul,map_traceSign,he] using hb i (p f)

variable [Fintype J] [DecidableEq J] {d : J → ℕ} {N : ℕ}
  [CommRing T] [Algebra R T] [Module T S] [IsScalarTower R T S]
  [Free R S] [Module.Finite R S] [IsLocalRing R] [FaithfulSMul T S]
  [Module R B] [Module (ResidueField R) B] [IsScalarTower R (ResidueField R) B]

/-- The geometric input consists of the pointwise modifications,
the comparison of function values, and the aligned charts for pairs
of reversed flags. Neither the divisor operators nor their pairing
identities are assumed. -/
theorem integral_of_charts {χ : J → R} {v : J → T}
    {M : Index d N → Model k E} {G : Graph V E}
    {ev : S → E → R} {ev' : B → E → ResidueField R}
    {a : Index d N → Dual R S} {b : Index d N → Dual (ResidueField R) B}
    {p : S →ₗ[R] B} {σ : V → (ResidueField R)ˣ}
    (hd : ∀ j, 0 < d j) (h₂ : IsUnit (2:R))
    (ha : Averages M ev a) (hb : Averages M ev' b) (hmod : Modifications χ v M ev)
    (hp : IsBaseChange (ResidueField R) p)
    (he : ∀ f z, ev' (p f) z = algebraMap R (ResidueField R) (ev f z))
    (hinj : ∀ f : B, (∀ e, ev' f e = 0) → f = 0)
    (hs : ∀ f, HasSign G σ (ev' f))
    (hbound : ∀ f e, 2 < G.height (G.source e) → ev' f e = 0)
    (halign : Aligned G (traceSign (k:=k) (ResidueField R)) ev' b) :
    Duality.IntegralData (a (empty d N)) (hecke (d:=d) (N:=N) (Fintype.card k:R) χ v) v := by
  have hr := rule (Fintype.card k:R) χ v hd a (local_of_charts h₂ ha hmod)
  exact Duality.integral_of_fourier h₂ hr hp (ha.compatible hb _ p h₂ he)
    (sign_trace k (ResidueField R)) hinj hs hbound halign

end Pairing

end BinaryHecke.Divisor
