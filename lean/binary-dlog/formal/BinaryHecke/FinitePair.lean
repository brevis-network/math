import BinaryHecke.Whittaker
import BinaryHecke.Change
import BinaryHecke.Support

/-!
# From finite Fourier charts to the two linear systems

This combines the bounded Fourier separation argument, the divisor recursion,
the lifting of spanning by Nakayama's lemma, and scalar extension of the
operator pairing. It also identifies the resulting finite-support equations
with the normalized eigensystem and the full module of derivations.
-/

namespace BinaryHecke.Duality

open Module IsLocalRing

variable {R T S I J : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup S] [Module R S] [Module T S] [IsScalarTower R T S]
  [Free R S] [Module.Finite R S]

section Fourier

variable {k B V E : Type*} [Field k] [Fintype k] [CharP k 2]

/-- Normalized averages on a finite extension space commute with change
of coefficients whenever its characteristic-two cardinality is a unit. -/
theorem map_average {A X : Type*} [CommRing A] [Fintype X] [AddCommGroup X] [Module k X]
    (ρ : R →+* A) (h₂ : IsUnit (2:R)) (F : X → R) {a : R} {b : A}
    (ha : ∑ x, F x = (Fintype.card X : R) * a)
    (hb : ∑ x, ρ (F x) = (Fintype.card X : A) * b) :
    b = ρ a := by
  have hx := (Fourier.space_unit (k := k) (X := X) h₂).map ρ
  rw [map_natCast] at hx
  apply hx.mul_left_cancel
  rw [← hb, ← map_sum, ha, map_mul, map_natCast]

variable [IsLocalRing R] [FaithfulSMul T S] [AddCommGroup B] [Module R B]
  [Module (ResidueField R) B] [IsScalarTower R (ResidueField R) B]

/-- The chart conditions and the integral recursion imply the full pairing
and generation statements for the bounded set of good operators. -/
theorem integral_of_fourier {w : Dual R S} {a : I → Dual R S} {d : I → ℕ}
    {v : J → T} {u : I → T} {p : S →ₗ[R] B}
    {b : I → Dual (ResidueField R) B} {G : Fourier.Graph V E}
    {ψ : k → ResidueField R} {σ : V → (ResidueField R)ˣ} {ev : B → E → ResidueField R}
    (h₂ : IsUnit (2:R))
    (hr : Whittaker.Rule (Fintype.card k : R) d w a v u)
    (hp : IsBaseChange (ResidueField R) p)
    (hcompat : ∀ i x, b i (p x) = algebraMap R (ResidueField R) (a i x))
    (hψ : Fourier.Sign ψ)
    (hinj : ∀ f : B, (∀ e, ev f e = 0) → f = 0)
    (hs : ∀ f, Fourier.HasSign G σ (ev f))
    (hb : ∀ f e, 2 < G.height (G.source e) → ev f e = 0)
    (ha : Fourier.Aligned G ψ ev b) :
    IntegralData w u v := by
  have hq := Fourier.space_unit (k := k) (X := k) h₂
  have h₂' : IsUnit (2 : ResidueField R) := by
    simpa only [map_ofNat] using h₂.map (algebraMap R (ResidueField R))
  exact operators_of_residue_maps w u v hr.adjoin a (fun i => (Fintype.card k : R) ^ d i)
    (fun i => hq.pow _) hr.value hp b hcompat (Fourier.separating h₂' hψ hinj hs hb ha)

end Fourier

variable {A S' : Type*} [CommRing A] [Algebra R A] [AddCommGroup S']
  [Module A S'] [Module T S'] [Module R S'] [IsScalarTower R A S'] [IsScalarTower R T S']
  [SMulCommClass T A S']
  {w : Dual R S} {u : I → T} {v : J → T} {p : S →ₗ[R] S'}

/-- The two hypotheses for normalized eigensystems and their tangent
equations after extension to an arbitrary coefficient algebra. -/
theorem IntegralData.afterChange (h : IntegralData w u v)
    (hp : IsBaseChange A p) (w' : Dual A S')
    (hact : ∀ t : T, ∀ x, t • p x = p (t • x))
    (hw : ∀ x, w' (p x) = algebraMap R A (w x)) :
    Function.Bijective (pair R T w') ∧ Algebra.adjoin R (Set.range v) = ⊤ :=
  ⟨pair_bijective_baseChange w h.dual hp w' hact hw, h.adjoin⟩

/-- The two systems on the actual support rows. The second conclusion
retains the values on the listed operators, so it is compatible with
selecting a generator by linear algebra. -/
theorem IntegralData.support {V W Z : Type*}
    [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    [AddCommGroup Z] [Module A Z] {D : Support.Frame A V W Z J}
    {χ : T →ₐ[R] A} (h : IntegralData w u v) (hp : IsBaseChange A p)
    (w' : Dual A S') (hact : ∀ t : T, ∀ x, t • p x = p (t • x))
    (hw : ∀ x, w' (p x) = algebraMap R A (w x))
    (E : Support.Realization D w' χ v) :
    (∃! x, Support.Normalized D x) ∧
    ∀ x, Support.Normalized D x →
      ∃ e : Support.directions D x ≃ₗ[A] derivations χ,
        ∀ z i, (e z).val (v i) = z.val.2 i := by
  obtain ⟨hpair,hv⟩ := h.afterChange hp w' hact hw
  exact ⟨E.normalized_existsUnique hpair hv, fun _ hx => E.exists_tangentEquiv hpair hv hx⟩

end BinaryHecke.Duality
