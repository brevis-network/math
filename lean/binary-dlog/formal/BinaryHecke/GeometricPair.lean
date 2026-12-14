import BinaryHecke.DivisorPair

/-!
# Pointwise hypotheses for the integral pairing

The actual normalized coefficient functionals are constructed here,
including their two-entry degree-zero row. For a pair of reversed flags
the inputs are evaluation of global sections at the marked fiber and
transport of the aligned extension chart by a section of its dual.
The degree inequality, the Fourier comparison, the integral pairing
and generation by the bounded good operators then follow.
-/

namespace BinaryHecke.Divisor

open Fourier Module

universe u

variable {k R E S I : Type*} [Field k] [CommRing R]

section Average

variable [Fintype k] [CharP k 2] [AddCommGroup S] [Module R S]

/-- The normalized trace coefficient constructed from the pointwise
evaluation map. -/
noncomputable def normalized (h₂ : IsUnit (2:R)) (M : I → Model k E)
    (ev : S →ₗ[R] (E → R)) (i : I) : Dual R S :=
  let h := space_unit (k:=k) (X:=(M i).X) h₂
  (h.unit⁻¹:Rˣ).val • ∑ x, traceSign R ((M i).phase x) •
    (LinearMap.proj (φ:=fun _ : E => R) ((M i).edge x)).comp ev

theorem normalized_spec (h₂ : IsUnit (2:R)) (M : I → Model k E)
    (ev : S →ₗ[R] (E → R)) : Averages M ev (normalized h₂ M ev) := by
  intro i f
  let h := space_unit (k:=k) (X:=(M i).X) h₂
  simp only [normalized,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,smul_eq_mul]
  have hu := Units.mul_inv h.unit
  rw [h.unit_spec] at hu
  rw [← mul_assoc,hu,one_mul]

/-- The empty divisor has a one-dimensional chart. A nonzero phase
and invariance under rescaling identify the first row. -/
theorem normalized_first {F : Type*} [Fintype F] [DecidableEq F]
    (h₂ : IsUnit (2:R)) (M : I → Model k E) (ev : S →ₗ[R] (E → R)) (i : I)
    (hd : Module.finrank k (M i).X = 1) (hp : ∃ x, (M i).phase x ≠ 0)
    (s n : F) (v : F → R) {r : R} (hr : r * (Fintype.card k:R) = 1)
    (f : S) (hs : ev f ((M i).edge 0) = v s)
    (hn : ∃ x, x ≠ 0 ∧ ev f ((M i).edge x) = v n)
    (hscale : ∀ a : k, a ≠ 0 → ∀ x, ev f ((M i).edge (a • x)) = ev f ((M i).edge x)) :
    Whittaker.firstRow s n r ⬝ᵥ v = normalized h₂ M ev i f := by
  let e := LinearEquiv.ofBijective (M i).phase (Whittaker.phase_bijective _ hp hd)
  let g := fun x => ev f ((M i).edge x)
  apply Whittaker.firstRow_value h₂ (sign_trace k R) e s n v hr g hs _
    (normalized_spec h₂ M ev i f)
  obtain ⟨y,hy,he⟩ := hn
  intro x hx
  exact (Whittaker.nonsplit_value e g hscale x hx).trans
    ((Whittaker.nonsplit_value e g hscale y hy).symm.trans he)

end Average

/-- Evaluation of global sections of the twisted source bundle at the
marked point. The two proper subspaces are the directions to avoid. -/
structure FlagSections (k : Type*) [Field k] where
  H : Type u
  F : Type u
  [addH : AddCommGroup H]
  [addF : AddCommGroup F]
  [modH : Module k H]
  [modF : Module k F]
  value : H →ₗ[k] F
  onto : Function.Surjective value
  left : Submodule k F
  right : Submodule k F
  left_proper : left ≠ ⊤
  right_proper : right ≠ ⊤

attribute [instance] FlagSections.addH FlagSections.addF FlagSections.modH FlagSections.modF

/-- The two reversed extensions are in the same aligned chart.
The map ι includes the sections divisible by the marked point. -/
structure Reversed (k E : Type*) [Field k] where
  chart : Chart.{u} k E
  W : Type u
  [addW : AddCommGroup W]
  [modW : Module k W]
  ι : W →ₗ[k] chart.Y
  Q : W →ₗ[k] chart.Z →ₗ[k] k
  dual : ∀ w x, chart.P (ι w) x = Q w (chart.π x)
  initial : ℤ
  line : ℤ
  quotient : ℤ
  bound : initial ≤ 1
  saturated : -4 ≤ line
  degree_eq : line + quotient = initial + 2

attribute [instance] Reversed.addW Reversed.modW

section Comparison

variable {J V : Type*} [Fintype J] {d : J → ℕ} {N : ℕ}

/-- Tensoring by the quotient and rescaling the section identify the
extension space with the model indexed by its zero divisor. -/
def Transport (M : Index d N → Model k E) (ev : S → E → R) (c : Reversed k E) : Prop :=
  ∀ y, y ∉ LinearMap.range c.ι → c.quotient - c.line ≤ (N:ℤ) →
    ∃ (m : Index d N) (r : R) (e : c.chart.X ≃ (M m).X),
      (size m:ℤ) = c.quotient - c.line ∧
      (∀ x, (M m).phase (e x) = c.chart.P y x) ∧
      ∀ f x, ev f (c.chart.edge x) = r * ev f ((M m).edge (e x))

/-- The common extension data for a pair of flags are supplied by
saturating a section which avoids both directions. -/
def Geometry (M : Index d N → Model k E) (ev : S → E → R) (G : Graph V E) : Prop :=
  ∀ e e', G.source e = G.source e' → G.height (G.source e) ≤ 2 →
    ∃ H : FlagSections.{u} k, ∀ x, H.value x ∉ H.left → H.value x ∉ H.right →
      ∃ c : Reversed.{u} k E, Transport M ev c ∧
        ∃ z z', c.chart.π z = c.chart.π z' ∧
          c.chart.edge z = G.reverse e ∧ c.chart.edge z' = G.reverse e'

variable [CharP k 2] [AddCommGroup S] [Module R S]

/-- Geometric transport gives the precise finite Fourier comparison,
including the degree cut-off. -/
theorem Geometry.aligned {M : Index d N → Model k E} {ev : S → E → R}
    {G : Graph V E} {a : Index d N → Dual R S}
    (h : Geometry.{u} M ev G) (hN : 11 ≤ N) (ha : Averages M ev a) :
    Aligned.{u} G (traceSign (k:=k) R) ev a := by
  intro e e' hs he
  obtain ⟨H,hH⟩ := h e e' hs he
  obtain ⟨x,hx,hx'⟩ := avoid_two H.value H.onto H.left H.right H.left_proper H.right_proper
  obtain ⟨c,hc,hl⟩ := hH x hx hx'
  refine ⟨c.chart,?_,hl⟩
  apply measured_of_transport c.chart _ ev a M ha c.ι c.Q c.dual
  intro y hy
  have hb := extension_bound c.bound c.saturated c.degree_eq
  obtain ⟨m,r,g,_,hg,hg'⟩ := hc y hy (by omega)
  exact ⟨m,r,g,hg,hg'⟩

end Comparison

section Integral

open IsLocalRing

variable {J T V B : Type*} [Fintype k] [CharP k 2]
  [AddCommGroup S] [Module R S] [Fintype J] [DecidableEq J]
  {d : J → ℕ} {N : ℕ} [CommRing T] [Algebra R T] [Module T S] [IsScalarTower R T S]
  [Free R S] [Module.Finite R S] [IsLocalRing R] [FaithfulSMul T S]
  [AddCommGroup B] [Module R B] [Module (ResidueField R) B] [IsScalarTower R (ResidueField R) B]

/-- Pairing and generation from pointwise geometric data. No Fourier
coefficient hypothesis or matrix spanning hypothesis remains. -/
theorem integral_of_geometry {χ : J → R} {v : J → T}
    {M : Index d N → Model k E} {G : Graph V E}
    {ev : S →ₗ[R] (E → R)} {ev' : B →ₗ[ResidueField R] (E → ResidueField R)}
    {p : S →ₗ[R] B} {σ : V → (ResidueField R)ˣ}
    (hd : ∀ j, 0 < d j) (hN : 11 ≤ N) (h₂ : IsUnit (2:R))
    (hmod : Modifications χ v M ev) (hgeo : Geometry M ev' G)
    (hp : IsBaseChange (ResidueField R) p)
    (he : ∀ f z, ev' (p f) z = algebraMap R (ResidueField R) (ev f z))
    (hinj : Function.Injective ev') (hs : ∀ f, HasSign G σ (ev' f))
    (hbound : ∀ f e, 2 < G.height (G.source e) → ev' f e = 0) :
    Duality.IntegralData (normalized h₂ M ev (empty d N))
      (hecke (d:=d) (N:=N) (Fintype.card k:R) χ v) v := by
  have h₂' : IsUnit (2:ResidueField R) := by
    simpa only [map_ofNat] using h₂.map (algebraMap R (ResidueField R))
  have hb := normalized_spec h₂' M ev'
  refine integral_of_charts hd h₂ (normalized_spec h₂ M ev) hb hmod hp he ?_
    hs hbound (hgeo.aligned hN hb)
  intro f hf
  apply hinj
  rw [map_zero]
  exact funext hf

end Integral

end BinaryHecke.Divisor
