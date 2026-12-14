import BinaryHermite.OddSums
import BinaryCircle.Operators
import BinaryCircle.RankFields

/-!
# Supplying the odd finite comparison from evaluation maps

The spherical support uses the two simultaneous evaluation maps on the
degree-two fibers. Each rational row uses two single evaluation maps,
one for each endpoint. The assumptions specify the geometric Hom
dimensions, duality and Frobenius transport, with no local rank sums,
distinguished rational directions, or spherical eigen-equations as input.
-/

noncomputable section

namespace BinaryHermite.OddHecke

open BinaryCircle BinaryHecke Matrix

universe u

variable {R Γ X E H F I Y K : Type*} [CommRing R] [AddCommGroup Γ] [Fintype Γ]
  [DecidableEq Γ] [DecidableEq X] [DecidableEq E] [Fintype H]
  [Field K] [CharP K 2] [IsAlgClosed K] {q : ℕ} {u₀ : Rˣ}

namespace Sphere

variable (D : Sphere Γ X q u₀)

/-- The map `ρ` enumerates the rational flags geometrically. The
incidence counts in `hdir` may use different local bases at each source. -/
def flagsOfMaps (σ : Γ →+ Γ) (A : Γ) (ha : σ A = -A)
    (hm : D.η A = u₀^2 ∨ (D.η A)⁻¹ = u₀^2) (hu : IsUnit (u₀.val^2-1))
    (w : E → R) (src : E → X) (flip : E ≃ E) (hf : Function.Involutive flip)
    (hw : ∀ e, w (flip e) = w e) (hc : Fintype.card H = q^2+1)
    (hq : 1 < q) (hp : ∃ n : ℕ, q=2^n)
    (ρ : H → Option K) (hρ : Function.Injective ρ)
    (hfix : ∀ x, x ∈ Set.range ρ ↔ Rank.σ q (Rank.σ q x) = x)
    (hdir : ∀ x, D.F x ≠ 0 → ∃ r : H → E, (∀ j, src (r j) = x) ∧
      (∀ e, src e = x → w e = ((Finset.univ.filter fun i => r i = e).card:R) * D.b x) ∧
      ∃ (δ : Γ) (m : Γ → ℕ) (W : Option K → Option K → Γ → ℕ),
        D.F x = phi (q:R) D.η σ δ m ∧
        (∀ i, D.F (src (flip (r i))) = phi (q:R) D.η σ δ (W (ρ i) (Rank.σ q (ρ i)))) ∧
        DoubleModel.{u} q σ δ A m W) : Flags Γ X E H q u₀ := by
  refine D.flagsOfCounts σ A ha hm hu w src flip hf hw hc ?_
  intro x hx
  obtain ⟨r,hr,hweight,δ,m,W,hx',hW,hd⟩ := hdir x hx
  exact ⟨r,hr,hweight,δ,m,fun i => W (ρ i) (Rank.σ q (ρ i)),hx',hW,
    hd.restored_enum R ρ hρ hfix hq (Rank.cast_zero K hq hp) (Rank.sigma_injective K hp)⟩

end Sphere

namespace Flags

variable [Fintype E] (P : Flags Γ X E H q u₀)

/-- The two endpoints can have different determinants and evaluation
spaces. The rational directions are indexed in the same order on both. -/
def GeometricRow (σ : Γ →+ Γ) (ρ : Fin (q+1) → Option K)
    (route : Fin (q+1) → Option E) : Prop :=
  ∃ (δ δ' : Γ) (U V : Option K → Γ → ℕ),
    SingleModel.{u} q σ δ U ∧ SingleModel.{u} q σ δ' V ∧
    ∀ i, (route i).elim 0 P.old =
      phi (q:R) P.data.η σ δ (U (ρ i)) + phi (q:R) P.data.η σ δ' (V (ρ i))

omit [Fintype E] [CharP K 2] [IsAlgClosed K] in
theorem rationalRow_of_maps {σ : Γ →+ Γ} {ρ : Fin (q+1) → Option K}
    {route : Fin (q+1) → Option E} (hρ : Function.Injective ρ)
    (hfix : ∀ x, x ∈ Set.range ρ ↔ Rank.σ q x = x)
    (h : P.GeometricRow σ ρ route) : P.RationalRow σ route := by
  obtain ⟨δ,δ',U,V,hU,hV,he⟩ := h
  exact ⟨δ,δ',U ∘ ρ,V ∘ ρ,hU.exceptional ρ hρ hfix,hV.exceptional ρ hρ hfix,he⟩

/-- The reverse rows kill the old vector as a consequence of geometric
evaluation rank one, including arbitrary finite mixtures of twists. -/
def rowsOfMaps (σ : Γ →+ Γ) (A : Γ) (ha : σ A = -A)
    (hm : P.data.η A = u₀^2 ∨ (P.data.η A)⁻¹ = u₀^2) (hu : IsUnit (u₀.val^2-1))
    (M : I → Matrix E F R) (N : I → Matrix F E R) (b : F → R)
    (hbal : ∀ i e g, P.w e * M i e g = b g * N i g e)
    (hcomm : ∀ i j, N i * M j = N j * M i)
    (ρ : Fin (q+1) → Option K) (hρ : Function.Injective ρ)
    (hfix : ∀ x, x ∈ Set.range ρ ↔ Rank.σ q x = x)
    (hdir : ∀ i g, ∃ (S : Finset Y) (c : Y → R) (r : Y → Fin (q+1) → Option E),
      (∀ v : E → R, (N i *ᵥ v) g = ∑ y ∈ S, c y * ∑ j, (r y j).elim 0 v) ∧
      ∀ y ∈ S, GeometricRow.{u} P σ ρ (r y)) :
    BinaryHermite.OddHecke.Rows P M := by
  refine P.rowsOfCounts (Y:=Y) σ A ha hm hu M N b hbal hcomm ?_
  intro i g
  obtain ⟨s,c,r,he,hr⟩ := hdir i g
  exact ⟨s,c,r,he,fun y hy => P.rationalRow_of_maps hρ hfix (hr y hy)⟩

end Flags
end BinaryHermite.OddHecke
