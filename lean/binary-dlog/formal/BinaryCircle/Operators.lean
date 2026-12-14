import BinaryCircle.DoubleEvaluation
import BinaryCircle.Rational
import BinaryCircle.Rank

/-!
# Hecke equations directly from the two geometric evaluations

The rank calculation applies to arbitrary geometric pairs of directions.
Only after deducing the required symmetry from the dimension identities
do we restrict it to rational pairs on the conjugate diagonal.
-/

namespace BinaryCircle

open Module Finset

universe u

variable {F R Γ H : Type*} [Field F] [CommRing R] [AddCommGroup Γ] [Fintype Γ]
  [DecidableEq Γ] {q : ℕ}

/-- The data refer to dimensions before quotienting by the common kernel.
Duality and Frobenius transport are on the full geometric parameter space. -/
structure DoubleModel (q : ℕ) (σ : Γ →+ Γ) (δ A : Γ) (m : Γ → ℕ)
    (W : Option F → Option F → Γ → ℕ) : Prop where
  invol : Function.Involutive σ
  dual : ∀ x y t, W x y t = W x y (δ-t)
  frob : ∀ x y t, W (Rank.σ q y) (Rank.σ q x) (σ t) = W x y t
  evaluations : ∀ t ∈ normFiber σ δ,
    ∃ D : DoubleEvaluation.{u} F,
      (∀ x y, W x y t = D.m x y) ∧
      m (t+A) = finrank F D.plus.ker ∧ m (t-A) = finrank F D.minus.ker

variable [IsAlgClosed F] {σ : Γ →+ Γ} {δ A : Γ} {m : Γ → ℕ}
  {W : Option F → Option F → Γ → ℕ}

namespace DoubleModel

variable (M : DoubleModel q σ δ A m W)

include M in
/-- After the common-kernel reduction, the plane count from the four
rank cases restores the full unweighted dimension sum. -/
theorem restored (R : Type*) [CommRing R] (μ : Finset (Option F))
    (hμ : Rank.Rational q μ) (hq : 1 < q) (hc : (q:F)=0)
    (hi : Function.Injective (Rank.σ (F := F) q)) (t : Γ) (ht : t ∈ normFiber σ δ) :
    ∑ x ∈ μ, f (q:R) (W x (Rank.σ q x) t) =
      (q:R)+1 - q*(f (q:R) (m (t+A)) + f (q:R) (m (t-A))) := by
  obtain ⟨D,hD,hp,hn⟩ := M.evaluations t ht
  have hsym (x y) : D.m x y = D.m (Rank.σ q y) (Rank.σ q x) := by
    have he := sym_dim σ M.invol δ _ _ (M.dual x y) (M.frob x y) ht
    rw [← hD,← hD]
    exact he.1.symm
  obtain ⟨E,B,hk,hs,hp',hn',hb⟩ := D.symmetric_reduce hsym
  simp only [hD,hb,hp,hn,hp',hn']
  exact Rank.restored R hμ hq hc hi hk hs D.c

include M in
/-- An equivalent form for a finite enumeration of the directions. -/
theorem restored_enum (R : Type*) [CommRing R] [Fintype H] (ρ : H → Option F)
    (hρ : Function.Injective ρ)
    (hfix : ∀ x, x ∈ Set.range ρ ↔ Rank.σ q (Rank.σ q x) = x)
    (hq : 1 < q) (hc : (q:F)=0) (hi : Function.Injective (Rank.σ (F := F) q))
    (t : Γ) (ht : t ∈ normFiber σ δ) :
    ∑ x, f (q:R) (W (ρ x) (Rank.σ q (ρ x)) t) =
      (q:R)+1 - q*(f (q:R) (m (t+A)) + f (q:R) (m (t-A))) := by
  classical
  let μ := Finset.univ.image ρ
  have hμ : Rank.Rational q μ := by
    intro x
    rw [← hfix]
    simp [μ,Set.mem_range]
  have he := M.restored R μ hμ hq hc hi t ht
  unfold μ at he
  rw [Finset.sum_image hρ.injOn] at he
  exact he

end DoubleModel

/-- Degree-two Hecke eigenvalue, with neither a rank-count hypothesis
nor an eigenvalue hypothesis on the spherical function. -/
theorem double_operator_of_maps (χ : Γ → Rˣ) (u : Rˣ)
    (μ : Finset (Option F)) (M : DoubleModel q σ δ A m W)
    (hadd : ∀ x y, χ (x+y) = χ x * χ y) (ha : σ A = -A)
    (hmark : χ A = u^2 ∨ (χ A)⁻¹ = u^2) (hu : IsUnit (u.val^2-1))
    (hμ : Rank.Rational q μ) (hq : 1 < q) (hc : (q:F)=0)
    (hi : Function.Injective (Rank.σ (F := F) q)) :
    -(∑ x ∈ μ, phi (q:R) χ σ δ (W x (Rank.σ q x))) =
      (q:R)*(u.val^2+(u⁻¹).val^2)*phi (q:R) χ σ δ m :=
  double_operator q χ σ δ μ (fun x => W x (Rank.σ q x)) m A u hadd ha hmark
    (zero_sum χ hadd σ ha (marked_unit hmark hu) δ) (M.restored R μ hμ hq hc hi)

/-- Local model for a rational-place row. -/
structure SingleModel (q : ℕ) (σ : Γ →+ Γ) (δ : Γ) (W : Option F → Γ → ℕ) : Prop where
  invol : Function.Involutive σ
  dual : ∀ x t, W x t = W x (δ-t)
  frob : ∀ x t, W (Rank.σ q x) (σ t) = W x t
  evaluations : ∀ t ∈ normFiber σ δ,
    ∃ D : SingleEvaluation.{u} F, ∀ x, W x t = D.m x

omit [IsAlgClosed F] in
/-- Unique exceptional direction, expressed on a finite enumeration. -/
theorem SingleModel.exceptional {V : Option F → Γ → ℕ} (M : SingleModel q σ δ V)
    (ρ : H → Option F) (hρ : Function.Injective ρ)
    (hfix : ∀ x, x ∈ Set.range ρ ↔ Rank.σ q x = x)
    (t : Γ) (ht : t ∈ normFiber σ δ) :
    ∃ r i, V (ρ i) t = r+1 ∧ ∀ j, j ≠ i → V (ρ j) t = r := by
  obtain ⟨D,hD⟩ := M.evaluations t ht
  obtain ⟨x,hx,ho⟩ := D.exceptional
  have hf : Rank.σ q x = x := by
    by_contra hne
    have he := (sym_dim σ M.invol δ _ _ (M.dual x) (M.frob x) ht).1
    rw [hD,hD,hx,ho _ hne] at he
    omega
  obtain ⟨i,rfl⟩ := (hfix x).mpr hf
  exact ⟨_,i, (hD _).trans hx, fun j hj => (hD _).trans (ho _ (hρ.ne hj))⟩

end BinaryCircle
