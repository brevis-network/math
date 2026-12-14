import BinaryHecke.OldPadic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Integral normalization of a characteristic-zero spherical vector

A single p-adic linear functional descends all coordinates at once.
All homogeneous equations with integral coefficients, including an
infinite family of finite rows, are preserved simultaneously.
-/

namespace BinaryHecke.Old

open Parameters

variable {p : ℕ} [Fact p.Prime] {X M : Type*}
  [AddCommGroup M] [Module ℤ_[p] M]

/-- A normalized integral coordinate vector with a common linear
functional witnessing descent from the coefficient space. -/
structure Descent (p : ℕ) [Fact p.Prime] [Module ℤ_[p] M] (F : X → M) where
  f : X → ℤ_[p]
  normalized : ∃ x, f x = 1
  L : M →ₗ[ℤ_[p]] ℚ_[p]
  image : ∀ x, L (F x) = (f x:ℚ_[p])

namespace Descent

section Existence

variable [Module ℚ_[p] M] [IsScalarTower ℤ_[p] ℚ_[p] M]

/-- No assumption on the dimension of the coefficient extension is
needed, and the index set may be infinite. -/
theorem exists_of_finite_support {F : X → M} (hs : (Function.support F).Finite)
    (hn : F ≠ 0) : Nonempty (Descent p F) := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, F x ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] hx
  have hx' : x ∈ hs.toFinset := hs.mem_toFinset.mpr hx
  obtain ⟨y, _, hmax⟩ := hs.toFinset.exists_max_image (fun z => ‖l (F z)‖) ⟨x, hx'⟩
  have hp : 0 < ‖l (F y)‖ := lt_of_lt_of_le (by rw [hl, norm_one]; exact zero_lt_one)
    (hmax x hx')
  let L : M →ₗ[ℤ_[p]] ℚ_[p] := ((l (F y))⁻¹ • l).restrictScalars ℤ_[p]
  have hbound (z : X) : ‖L (F z)‖ ≤ 1 := by
    change ‖(l (F y))⁻¹ * l (F z)‖ ≤ 1
    rw [mul_comm, ← div_eq_mul_inv, norm_div, div_le_one hp]
    by_cases hz : F z = 0
    · rw [hz, map_zero, norm_zero]
      exact hp.le
    exact hmax z (hs.mem_toFinset.mpr hz)
  refine ⟨⟨fun z => ⟨L (F z), hbound z⟩, ⟨y, ?_⟩, L, fun _ => rfl⟩⟩
  exact PadicInt.ext (inv_mul_cancel₀ (norm_pos_iff.mp hp))

theorem exists_of_finite [Finite X] {F : X → M} (hn : F ≠ 0) :
    Nonempty (Descent p F) :=
  exists_of_finite_support (Set.toFinite _) hn

end Existence

variable {F : X → M} (d : Descent p F)

theorem vanishes {x : X} (hx : F x = 0) : d.f x = 0 := by
  apply PadicInt.ext
  rw [← d.image, hx, map_zero, PadicInt.coe_zero]

theorem support : Function.support d.f ⊆ Function.support F :=
  fun _ hx hz => hx (d.vanishes hz)

/-- A finite homogeneous operator equation descends with its prescribed
right-hand eigenvalue. The witness d is independent of the row. -/
theorem equation {I : Type*} (s : Finset I) (b : I → ℤ_[p]) (t : I → X)
    (a : ℤ_[p]) (x : X)
    (h : ∑ i ∈ s, b i • F (t i) = a • F x) :
    ∑ i ∈ s, b i * d.f (t i) = a * d.f x := by
  apply PadicInt.ext
  have hh := congrArg d.L h
  simpa only [map_sum, map_smul, Algebra.smul_def, PadicInt.algebraMap_apply, d.image,
    PadicInt.coe_mul, PadicInt.coe_sum] using hh

/-- Homogeneous linear constraints such as the constant terms. -/
theorem row {I : Type*} (s : Finset I) (b : I → ℤ_[p]) (t : I → X)
    (h : ∑ i ∈ s, b i • F (t i) = 0) :
    ∑ i ∈ s, b i * d.f (t i) = 0 := by
  apply PadicInt.ext
  have hh := congrArg d.L h
  simpa only [map_sum, map_zero, map_smul, Algebra.smul_def, PadicInt.algebraMap_apply,
    d.image, PadicInt.coe_mul, PadicInt.coe_sum, PadicInt.coe_zero] using hh

/-- Descent of the unramified eigen-equation at the marked place gives
the normalized flag data. The same d applies to all other good places
and all constant terms. -/
def flags {q : ℕ} (u : ℤ_[p]ˣ) {E H : Type*} [Fintype E] [DecidableEq E] [Fintype H]
    (w : E → ℤ_[p]) (den : E → ℕ) (hw : ∀ z, ((den z:ℤ_[p])*w z)^2 = 1)
    (b : X → ℤ_[p]) (src dst : E → X) (σ : E → ℤ_[p])
    (hcard : Fintype.card H = q^2 + 1)
    (hfiber : ∀ x, F x ≠ 0 → ∃ m : H → E, (∀ h, src (m h) = x) ∧
      (∀ z, src z = x → w z = ((Finset.univ.filter fun h => m h = z).card:ℤ_[p]) * b x) ∧
      (∑ h, σ (m h) • F (dst (m h))) = eigen (q:ℤ_[p]) u 1 • F x)
    (ht : X → ℤ) (B : ℤ) (hs : ∀ x, B < ht x → F x = 0)
    (hr : ∀ x, ht x ≤ B → ∃ z, src z = x ∧ ht x < ht (dst z)) :
    PadicFlags q u E X H where
  w := w
  den := den
  weight := hw
  b := b
  src := src
  dst := dst
  σ := σ
  F := d.f
  directions := hcard
  fibers x hx := by
    obtain ⟨m, hm, he, h⟩ := hfiber x (fun hz => hx (d.vanishes hz))
    exact ⟨m, hm, he, d.equation Finset.univ (σ ∘ m) (dst ∘ m) _ _ h⟩
  height := ht
  bound := B
  support x hx := d.vanishes (hs x hx)
  rise := hr
  normalized := d.normalized

end Descent
end BinaryHecke.Old
