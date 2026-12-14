import BinaryCircle.Spherical
import BinaryCircle.Rigid

/-!
# A single geometric evaluation and the rational Hecke operator

The source dimension exceeds the evaluation kernel dimension by one.
The image line gives the unique exceptional modification. Geometric
duality and Frobenius equivariance then place that exception among the
rational directions. This applies separately to each character summand.
-/

noncomputable section

namespace BinaryCircle

open LinearMap Module

universe u

variable {F : Type*} [Field F]

/-- A model of one evaluation on geometric sections. The dimension
relation is the Riemann-Roch and duality input. -/
structure SingleEvaluation (F : Type*) [Field F] where
  V : Type u
  [add : AddCommGroup V]
  [mod : Module F V]
  [finite : FiniteDimensional F V]
  ev : V →ₗ[F] F × F
  dim : finrank F V = finrank F ev.ker + 1

attribute [instance] SingleEvaluation.add SingleEvaluation.mod SingleEvaluation.finite

namespace SingleEvaluation

variable (D : SingleEvaluation F)

/-- Dimension left after modification in a geometric direction. -/
def m (x : Option F) : ℕ := finrank F ((Rank.row x).comp D.ev).ker

theorem exceptional :
    ∃ x, D.m x = finrank F D.ev.ker + 1 ∧ ∀ y, y ≠ x → D.m y = finrank F D.ev.ker := by
  have hd : finrank F D.ev.range = 1 := by
    have h := D.ev.finrank_range_add_finrank_ker
    rw [D.dim] at h
    omega
  have hn : D.ev.range ≠ ⊥ := by
    intro h
    rw [Submodule.finrank_eq_zero.mpr h] at hd
    exact Nat.zero_ne_one hd
  obtain ⟨v,hv,hvn⟩ := (Submodule.ne_bot_iff _).mp hn
  obtain ⟨x,hx⟩ := Rank.row_exists v
  have he (w : D.V) : Rank.row x (D.ev w) = 0 := by
    have hw := LinearMap.mem_range_self D.ev w
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hd hv hvn] at hw
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hw
    rw [← ha,map_smul,hx,smul_zero]
  refine ⟨x,?_,?_⟩
  · have ht : ((Rank.row x).comp D.ev).ker = ⊤ := by
      rw [ker_eq_top]
      exact LinearMap.ext he
    rw [m,ht,finrank_top,D.dim]
  · intro y hy
    have hk : ((Rank.row y).comp D.ev).ker = D.ev.ker := by
      ext w
      rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.comp_apply]
      constructor
      · intro h
        by_contra hne
        exact hy (Rank.row_unique hne h (he w))
      · intro h
        rw [h,map_zero]
    rw [m,hk]

end SingleEvaluation

/-- A rational projective line has exactly `q+1` direction classes. -/
theorem rational_directions [IsAlgClosed F] {q : ℕ} (hq : 1 < q) (hc : (q:F)=0)
    (μ : Finset (Option F)) (hμ : ∀ x, x ∈ μ ↔ Rank.σ q x = x) : μ.card = q+1 := by
  apply Rank.Projectivity.count (LinearEquiv.refl F (F × F)) hq hc
  intro x
  rw [hμ]
  constructor
  · intro hx
    rw [Rank.Graph,hx,LinearEquiv.refl_apply,Rank.row_vec]
  · intro hx
    exact Rank.row_unique (Rank.vec_ne x) hx (Rank.row_vec x)

variable {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- Rational-place vanishing starting from the evaluation maps, with
no input asserting a count of exceptional rational modifications. -/
theorem rational_operator_of_maps [IsAlgClosed F]
    (q : ℕ) (χ : Γ → Rˣ) (σ : Γ →+ Γ) (δ : Γ)
    (μ : Finset (Option F)) (W : Option F → Γ → ℕ)
    (hq : 1 < q) (hc : (q:F)=0)
    (hμ : ∀ x, x ∈ μ ↔ Rank.σ q x = x)
    (hz : ∑ t ∈ normFiber σ δ, (χ t).val = 0)
    (hinv : Function.Involutive σ)
    (hdual : ∀ x t, W x t = W x (δ-t))
    (hfrob : ∀ x t, W (Rank.σ q x) (σ t) = W x t)
    (heval : ∀ t ∈ normFiber σ δ,
      ∃ D : SingleEvaluation.{u} F, ∀ x, W x t = D.m x) :
    ∑ x ∈ μ, phi (q:R) χ σ δ (W x) = 0 := by
  refine rational_operator_of_symmetry q χ σ δ μ (Rank.σ q) W hz
    (rational_directions hq hc μ hμ) hμ ?_ ?_
  · intro t ht x
    exact (sym_dim σ hinv δ _ _ (hdual x) (hfrob x) ht).1
  · intro t ht
    obtain ⟨D, hD⟩ := heval t ht
    obtain ⟨x,hx,ho⟩ := D.exceptional
    exact ⟨_,x, (hD x).trans hx, fun y hy => (hD y).trans (ho y hy)⟩

end BinaryCircle
