import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Separation by low-degree Fourier coefficients at the marked point

The coefficient ring need only have 2 invertible. The extension classes
and their duals are vector spaces over a finite field of characteristic
two. A character that vanishes on the kernel of pushing out an extension
gives the same phase on any two lifts. Fourier inversion therefore shows
that a function whose other frequencies vanish cannot distinguish these
lifts.

The geometric inputs in the last section are a chart of aligned
extensions for each pair of inverse modifications, a bound on the
support, and the existence of an outgoing modification increasing the
instability. The proof of separation works on the resulting graph
without any assumption of connectedness.
-/

namespace BinaryHecke.Fourier

variable {k R : Type*} [Field k] [CommRing R]

/-- An additive character with values in signs in the coefficient ring. -/
structure Sign (ψ : k → R) : Prop where
  zero : ψ 0 = 1
  add : ∀ u v, ψ (u + v) = ψ u * ψ v
  minus : ∃ u, ψ u = -1

section Sums

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y]

/-- Unnormalized Fourier coefficient of a function on the extension space. -/
def coeff [Fintype X] (ψ : k → R) (P : Y →ₗ[k] X →ₗ[k] k) (f : X → R) (y : Y) : R :=
  ∑ x, ψ (P y x) * f x

theorem space_unit [Fintype k] [CharP k 2] [Fintype X] (h₂ : IsUnit (2:R)) :
    IsUnit (Fintype.card X : R) := by
  obtain ⟨n,_,hn⟩ := FiniteField.card k 2
  rw [Module.card_eq_pow_finrank (K:=k), hn, Nat.cast_pow, Nat.cast_pow, Nat.cast_two]
  exact (h₂.pow n).pow _

variable {ψ : k → R} {P : Y →ₗ[k] X →ₗ[k] k}

/-- Orthogonality follows from a translation whose sign is minus one. -/
theorem orthogonal [Fintype Y] (h₂ : IsUnit (2:R)) (hψ : Sign ψ)
    (hP : ∀ x : X, x ≠ 0 → ∃ y, P y x ≠ 0)
    {x : X} (hx : x ≠ 0) : ∑ y, ψ (P y x) = 0 := by
  obtain ⟨y,hy⟩ := hP x hx
  obtain ⟨a,ha⟩ := hψ.minus
  let z := (a / P y x) • y
  have hz : ψ (P z x) = -1 := by
    unfold z
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,
      div_mul_cancel₀ _ hy,ha]
  have ht : ∑ w, ψ (P w x) = -(∑ w, ψ (P w x)) := by
    symm
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv (Equiv.addLeft z)
    intro w
    change -ψ (P w x) = ψ (P (z+w) x)
    rw [map_add,LinearMap.add_apply,hψ.add,hz,neg_one_mul]
  apply h₂.mul_right_eq_zero.mp
  rw [two_mul, ← eq_neg_iff_add_eq_zero]
  exact ht

/-- Fourier inversion after multiplication by the number of frequencies. -/
theorem inversion [Fintype X] [Fintype Y] (h₂ : IsUnit (2:R)) (hψ : Sign ψ)
    (hP : ∀ x : X, x ≠ 0 → ∃ y, P y x ≠ 0) (f : X → R) (x : X) :
    ∑ y, ψ (P y (-x)) * coeff ψ P f y = (Fintype.card Y : R) * f x := by
  simp only [coeff,Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_eq_single x]
  · simp only [← mul_assoc,← hψ.add,← map_add, neg_add_cancel, map_zero,
      hψ.zero,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · intro w hw
    have hn : -x + w ≠ 0 := by
      intro he
      apply hw
      rw [← neg_eq_iff_add_eq_zero, neg_neg] at he
      exact he.symm
    simp only [← mul_assoc,← hψ.add,← map_add, ← Finset.sum_mul,
      orthogonal h₂ hψ hP hn, zero_mul]

/-- A dual vector annihilating the kernel of the pushforward takes equal
values on any two representatives of the same pushforward class. -/
theorem factors_on_fiber {Z : Type*} [AddCommGroup Z] [Module k Z]
    (π : X →ₗ[k] Z) (u : X →ₗ[k] k) (h : LinearMap.ker π ≤ LinearMap.ker u)
    {x x' : X} (he : π x = π x') : u x = u x' := by
  have hk : x-x' ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker,map_sub,he,sub_self]
  have ht := h hk
  rwa [LinearMap.mem_ker,map_sub,sub_eq_zero] at ht

/-- If the only nonzero frequencies descend to the image of π, then
the function also descends. -/
theorem constant_on_fibers [Fintype k] [CharP k 2] [Fintype X] [Fintype Y]
    (h₂ : IsUnit (2:R)) (hψ : Sign ψ)
    (hP : ∀ x : X, x ≠ 0 → ∃ y, P y x ≠ 0)
    {Z : Type*} [AddCommGroup Z] [Module k Z] (π : X →ₗ[k] Z)
    (f : X → R)
    (h : ∀ y : Y, ¬LinearMap.ker π ≤ LinearMap.ker (P y) → coeff ψ P f y = 0)
    {x x' : X} (he : π x = π x') : f x = f x' := by
  apply (space_unit (k:=k) (X:=Y) h₂).mul_left_cancel
  rw [← inversion h₂ hψ hP, ← inversion h₂ hψ hP]
  apply Fintype.sum_congr
  intro y
  by_cases hy : LinearMap.ker π ≤ LinearMap.ker (P y)
  · rw [map_neg,map_neg, factors_on_fiber π _ hy he]
  · rw [h y hy, mul_zero, mul_zero]

end Sums

section Graph

variable {V E : Type*}

/-- A flagged bundle is an edge. The reverse edge is the Atkin-Lehner
modification. A subline attaining the maximal degree, with the flag
along that subline, gives the increasing step. The signed instability
is the maximal degree gap between a line and its quotient. -/
structure Graph (V E : Type*) where
  source : E → V
  reverse : E → E
  height : V → ℤ
  step : ∀ v, height v ≤ 2 → ∃ e, source e = v ∧
    height v + 2 ≤ height (source (reverse e))

/-- The sign may absorb the central twist used to normalize each vertex.
The same scalar must be used for all the flags above that vertex. -/
def HasSign (G : Graph V E) (σ : V → Rˣ) (u : E → R) : Prop :=
  ∀ e, u (G.reverse e) = (σ (G.source e) : R) * u e

/-- Equality at the reversed flags implies equality at the flags. -/
theorem flag_independent {G : Graph V E} {σ : V → Rˣ} {u : E → R}
    (hs : HasSign G σ u) {e e' : E} (hd : G.source e = G.source e')
    (hr : u (G.reverse e) = u (G.reverse e')) : u e = u e' := by
  rw [hs e,hs e',hd] at hr
  exact (σ (G.source e')).isUnit.mul_left_cancel hr

/-- A flag-independent function of bounded instability with the
prescribed sign vanishes. Only increasing modifications are used. -/
theorem escape {G : Graph V E} {σ : V → Rˣ} {u : E → R}
    (hs : HasSign G σ u)
    (hbound : ∀ e, 2 < G.height (G.source e) → u e = 0)
    (hf : ∀ e e', G.source e = G.source e' → G.height (G.source e) ≤ 2 → u e = u e') :
    ∀ e, u e = 0 := by
  have go : ∀ n : ℕ, ∀ e, 2 < G.height (G.source e) + (n:ℤ) → u e = 0 := by
    intro n
    induction n with
    | zero =>
      intro e he
      exact hbound e (by simpa using he)
    | succ n ih =>
      intro e he
      by_cases hb : 2 < G.height (G.source e)
      · exact hbound e hb
      obtain ⟨a,ha,hg⟩ := G.step _ (not_lt.mp hb)
      rw [hf e a ha.symm (not_lt.mp hb)]
      apply (σ (G.source a)).isUnit.mul_right_eq_zero.mp
      rw [← hs a]
      exact ih _ (by omega)
  intro e
  exact go (3 - G.height (G.source e)).toNat e (by omega)

/-- The degree bound for an inverse modification when the common
saturated subline has degree at least -4. -/
theorem extension_bound {normalized subline quotient : ℤ}
    (hn : normalized ≤ 1) (hl : -4 ≤ subline)
    (he : subline + quotient = normalized + 2) : quotient - subline ≤ 11 := by
  omega

end Graph

universe u

/-- A finite Fourier chart, for example the aligned extension classes
H¹(L/M) and their dual space H⁰(M/L). The linear map π pushes out the
extension by the modification at the marked point. -/
structure Chart (k E : Type*) [Field k] where
  X : Type u
  Y : Type u
  Z : Type u
  [addX : AddCommGroup X]
  [addY : AddCommGroup Y]
  [addZ : AddCommGroup Z]
  [modX : Module k X]
  [modY : Module k Y]
  [modZ : Module k Z]
  [finX : Fintype X]
  [finY : Fintype Y]
  P : Y →ₗ[k] X →ₗ[k] k
  nondeg : ∀ x : X, x ≠ 0 → ∃ y, P y x ≠ 0
  π : X →ₗ[k] Z
  edge : X → E

attribute [instance] Chart.addX Chart.addY Chart.addZ Chart.modX Chart.modY Chart.modZ
  Chart.finX Chart.finY

section Separation

variable {S V E I : Type*} [AddCommGroup S] [Module R S]

/-- A frequency that does not descend through π is measured by one
of the displayed coefficient functionals. A scalar permits a choice
of Fourier normalization or of central twist. -/
def Measured (c : Chart k E) (ψ : k → R) (ev : S → E → R)
    (a : I → Module.Dual R S) : Prop :=
  ∀ y, ¬LinearMap.ker c.π ≤ LinearMap.ker (c.P y) →
    ∃ (i : I) (r : R), ∀ f : S,
      coeff ψ c.P (fun x => ev f (c.edge x)) y = r * a i f

/-- Geometric interface for a pair of flags. Both inverse modifications
are points of a common aligned chart with the same pushforward. -/
def Aligned (G : Graph V E) (ψ : k → R) (ev : S → E → R)
    (a : I → Module.Dual R S) : Prop :=
  ∀ e e', G.source e = G.source e' → G.height (G.source e) ≤ 2 →
    ∃ c : Chart.{u} k E, Measured c ψ ev a ∧
      ∃ x x', c.π x = c.π x' ∧ c.edge x = G.reverse e ∧ c.edge x' = G.reverse e'

variable [Fintype k] [CharP k 2]

/-- Fourier descent on every relevant pair of flags, followed by escape
from bounded support, proves separation of the full space. -/
theorem separating {G : Graph V E} {ψ : k → R} {σ : V → Rˣ} {ev : S → E → R}
    {a : I → Module.Dual R S}
    (h₂ : IsUnit (2:R)) (hψ : Sign ψ)
    (hinj : ∀ f : S, (∀ e, ev f e = 0) → f = 0)
    (hs : ∀ f, HasSign G σ (ev f))
    (hb : ∀ f e, 2 < G.height (G.source e) → ev f e = 0)
    (ha : Aligned G ψ ev a) :
    ∀ f : S, (∀ i, a i f = 0) → f = 0 := by
  intro f hf
  apply hinj f
  apply escape (hs f) (hb f)
  intro e e' hd hlow
  apply flag_independent (hs f) hd
  obtain ⟨c,hc,x,x',he,hx,hx'⟩ := ha e e' hd hlow
  rw [← hx,← hx']
  refine constant_on_fibers h₂ hψ c.nondeg c.π (fun t => ev f (c.edge t)) ?_ he
  intro y hy
  obtain ⟨i,r,hr⟩ := hc y hy
  rw [hr f,hf,mul_zero]

end Separation

section Sections

variable {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [AddCommGroup W] [Module k X] [Module k Y] [Module k Z] [Module k W]

/-- A section coming from the modified dual space induces a phase
that vanishes on the pushforward kernel. -/
theorem ker_of_range (p : X →ₗ[k] Z) (ι : W →ₗ[k] Y)
    (P : Y →ₗ[k] X →ₗ[k] k) (Q : W →ₗ[k] Z →ₗ[k] k)
    (hdual : ∀ w x, P (ι w) x = Q w (p x))
    {y : Y} (hy : y ∈ LinearMap.range ι) :
    LinearMap.ker p ≤ LinearMap.ker (P y) := by
  obtain ⟨w,rfl⟩ := hy
  intro x hx
  rw [LinearMap.mem_ker,hdual,LinearMap.mem_ker.mp hx,map_zero]

/-- Conversely, with perfect duality a phase descends precisely
when the corresponding section lies in the image of the dual map. -/
theorem ker_iff_range (p : X →ₗ[k] Z) (ι : W →ₗ[k] Y)
    (P : Y →ₗ[k] X →ₗ[k] k) (Q : W →ₗ[k] Z →ₗ[k] k)
    (hdual : ∀ w x, P (ι w) x = Q w (p x))
    (hp : Function.Surjective p) (hP : Function.Injective P)
    (hQ : Function.Surjective Q) (y : Y) :
    LinearMap.ker p ≤ LinearMap.ker (P y) ↔ y ∈ LinearMap.range ι := by
  refine ⟨?_, ker_of_range p ι P Q hdual⟩
  intro hy
  obtain ⟨σ,hσ⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  obtain ⟨w,hw⟩ := hQ ((P y).comp σ)
  refine ⟨w,hP ?_⟩
  ext x
  rw [hdual,hw,LinearMap.comp_apply]
  exact factors_on_fiber p (P y) hy (DFunLike.congr_fun hσ (p x))

/-- A surjective evaluation map gives a section avoiding any two
flag directions. This also works over a field with only two elements. -/
theorem avoid_two (ev : X →ₗ[k] Z) (he : Function.Surjective ev)
    (L M : Submodule k Z) (hL : L ≠ ⊤) (hM : M ≠ ⊤) :
    ∃ x, ev x ∉ L ∧ ev x ∉ M := by
  obtain ⟨u,hu⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hL)
  obtain ⟨v,hv⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hM)
  by_cases huM : u ∈ M
  · by_cases hvL : v ∈ L
    · obtain ⟨x,hx⟩ := he (u+v)
      refine ⟨x, ?_, ?_⟩
      · rw [hx]
        intro h
        exact hu.2 (by simpa using L.sub_mem h hvL)
      · rw [hx]
        intro h
        exact hv.2 (by simpa using M.sub_mem h huM)
    · obtain ⟨x,rfl⟩ := he v
      exact ⟨x,hvL,hv.2⟩
  · obtain ⟨x,rfl⟩ := he u
    exact ⟨x,hu.2,huM⟩

end Sections

/-- The model aligned chart for one effective divisor away from D.
The phase corresponds to its canonical section. -/
structure Model (k E : Type*) [Field k] where
  X : Type u
  [addX : AddCommGroup X]
  [modX : Module k X]
  [finX : Fintype X]
  phase : X →ₗ[k] k
  edge : X → E

attribute [instance] Model.addX Model.modX Model.finX

section Transport

variable {S E I : Type*} [AddCommGroup S] [Module R S]

/-- Reduction by transport of extensions. A frequency not divisible
by the marked point is represented by a model chart after rescaling
the section and twisting by the quotient line. The latter contributes
the same scalar for every extension in the chart. -/
theorem measured_of_transport (c : Chart k E) (ψ : k → R)
    (ev : S → E → R) (a : I → Module.Dual R S) (m : I → Model k E)
    (havg : ∀ i f, ∑ z, ψ ((m i).phase z) * ev f ((m i).edge z) =
      (Fintype.card (m i).X:R) * a i f)
    {W : Type*} [AddCommGroup W] [Module k W]
    (ι : W →ₗ[k] c.Y) (Q : W →ₗ[k] c.Z →ₗ[k] k)
    (hdual : ∀ w x, c.P (ι w) x = Q w (c.π x))
    (ht : ∀ y, y ∉ LinearMap.range ι →
      ∃ (i : I) (r : R) (e : c.X ≃ (m i).X),
        (∀ x, (m i).phase (e x) = c.P y x) ∧
        ∀ f x, ev f (c.edge x) = r * ev f ((m i).edge (e x))) :
    Measured c ψ ev a := by
  intro y hy
  obtain ⟨i,r,e,hp,he⟩ := ht y (fun h => hy (ker_of_range c.π ι c.P Q hdual h))
  refine ⟨i, r * (Fintype.card (m i).X:R), ?_⟩
  intro f
  rw [mul_assoc,← havg i f,Finset.mul_sum]
  apply Fintype.sum_equiv e
  intro x
  simp only [hp,he]
  exact mul_left_comm _ _ _

end Transport

end BinaryHecke.Fourier
