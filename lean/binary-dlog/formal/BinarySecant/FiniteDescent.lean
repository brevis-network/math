import BinarySecant.DualDescent
import BinaryCircle.RankFields
import BinaryKummer.Realize
import Mathlib.FieldTheory.Perfect

/-!
# Descent of the evaluation matrices to the finite base field

Normalize once for the entire pencil. All four entries then descend
over every point of the conjugate diagonal. Returning to the original
linear map requires a single nonzero scalar, independent of the point.
-/

namespace BinarySecant.Dual.Chart

open BinaryCircle Plane

variable {G k K L : Type*} [AddCommGroup G] [Field k] [Field K] [Field L]
    [Fintype k] [Fintype K] {q : ℕ} {C : Chart G L} {r : G}

/-- A matrix fixed entrywise by the q-power map is defined over k. -/
theorem matrix_fixed (ι : k →+* L) (hk : Fintype.card k = q) (A : M L)
    (ha : ∀ i j, A i j ^ q = A i j) :
    ∃ B : M k, A = ι.mapMatrix B := by
  choose b hb using fun i j => (BinaryKummer.Realize.fixed_iff hk ι _).mp (ha i j)
  exact ⟨Matrix.of b,Matrix.ext fun i j => (hb i j).symm⟩

theorem conjugate_square (ρ : K →+* L) (hK : Fintype.card K = q^2)
    (x : Option K) : frob q (frob q (x.map ρ)) = x.map ρ := by
  cases x with
  | none => rfl
  | some t =>
    simp only [frob,Option.map_some,Option.some.injEq]
    rw [← pow_mul,← sq,← hK,← map_pow,FiniteField.pow_card]

variable [Infinite G] [CharP L 2] [PerfectRing L 2]
    {F : M L ≃ₗ[L] M L}

theorem Presents.descend_finite (h : C.Presents r F.toLinearMap)
    (hc : C.FiniteZeros) (σ : G →+ G) (hr : σ r = r)
    (hu : ∀ t, C.u (σ t) = frob q (C.v t))
    (hv : ∀ t, C.v (σ t) = frob q (C.u t))
    (hh : ∀ t, C.h (σ t) = frob q (C.h t))
    (ρ : K →+* L) (ι : k →+* L)
    (hq : ∃ m : ℕ, q = 2^m) (hk : Fintype.card k = q) (hK : Fintype.card K = q^2) :
    ∃ F' : M L ≃ₗ[L] M L, C.Presents r F'.toLinearMap ∧
      ∃ M₀ : Option K → M k, ∀ x,
        F' (point (x.map ρ) ((frob q x).map ρ)) = ι.mapMatrix (M₀ x) := by
  obtain ⟨m,rfl⟩ := hq
  let φ := iterateFrobeniusEquiv L 2 m
  obtain ⟨F',hF',hf⟩ := h.descend hc σ φ hr hu hv hh
  refine ⟨F',hF',?_⟩
  have hA (x : Option K) : ∃ B : M k,
      F' (point (x.map ρ) ((frob (2^m) x).map ρ)) = ι.mapMatrix B := by
    apply matrix_fixed ι hk
    rw [show (frob (2^m) x).map ρ = (x.map ρ).map φ from (Rank.lift_sigma ρ _ x).symm]
    exact hf _ (conjugate_square ρ hK x)
  choose M₀ hM using hA
  exact ⟨M₀,hM⟩

/-- The original presentation is a single scalar multiple of the full
table of rational matrices. -/
theorem Presents.descend_scaled (h : C.Presents r F.toLinearMap)
    (hc : C.FiniteZeros) (σ : G →+ G) (hr : σ r = r)
    (hu : ∀ t, C.u (σ t) = frob q (C.v t))
    (hv : ∀ t, C.v (σ t) = frob q (C.u t))
    (hh : ∀ t, C.h (σ t) = frob q (C.h t))
    (ρ : K →+* L) (ι : k →+* L)
    (hq : ∃ m : ℕ, q = 2^m) (hk : Fintype.card k = q) (hK : Fintype.card K = q^2) :
    ∃ a : L, a ≠ 0 ∧ ∃ M₀ : Option K → M k, ∀ x,
      F (point (x.map ρ) ((frob q x).map ρ)) = a • ι.mapMatrix (M₀ x) := by
  obtain ⟨F',hF',M₀,hM⟩ := h.descend_finite hc σ hr hu hv hh ρ ι hq hk hK
  obtain ⟨a,ha,he⟩ := hF'.unique h hc
  refine ⟨a,ha,M₀,fun x => ?_⟩
  rw [← hM]
  exact he _

end BinarySecant.Dual.Chart
