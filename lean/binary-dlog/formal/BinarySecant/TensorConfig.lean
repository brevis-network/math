import BinarySecant.TensorBound
import BinarySecant.DualUnique
import BinarySecant.GeoChart
import BinarySecant.Active

/-!
# A uniform tensor change for all shifts

These two properties of the geometric chart are consequences of the
actual horizontal coordinates of the three pencils. Their use in the
descent and comparison arguments only requires the point group.
-/

namespace BinarySecant.Tensor

open BinarySecant.Dual BinaryCircle.Plane BinaryHecke.Model

variable {G L : Type*} [AddCommGroup G] [Field L]

/-- All two-pencil comparisons and the cofinite independence property. -/
structure Config (C : Dual.Chart G L) : Prop where
  finite : C.FiniteZeros
  presents : ∀ r : G, (4:ℕ) • r ≠ 0 → ∃ F : M L ≃ₗ[L] M L, C.Presents r F.toLinearMap

theorem twice_ne {r : G} (hr : (4:ℕ) • r ≠ 0) : (2 • r : G) ≠ -(2 • r) := by
  rw [ne_eq, ← add_eq_zero_iff_eq_neg, ← two_nsmul, ← mul_nsmul]
  exact hr

variable {k : Type*} [Field k] [Algebra k L] [DecidableEq L] [CharP L 2]
    {A C : k}

/-- Verification on arbitrary actual shifted coordinates. -/
theorem config (Γ : Dual.Chart (Point L A C) L) (Z V : Point L A C)
    (N₁ N₂ N : Mobius L)
    (hu : Γ.u = cover N₁ (Z+V)) (hv : Γ.v = cover N₂ (Z-V))
    (hh : Γ.h = cover N Z)
    (hV : (2 • V : Point L A C) ≠ -(2 • V)) (hc : C ≠ 0) :
    Config Γ where
  finite := finite_zeros Γ Z V N₁ N₂ hu hv hV ((map_ne_zero_iff _
    (algebraMap k L).injective).mpr hc)
  presents r hr := exists_equiv Γ Z V r N₁ N₂ N hu hv hh hV (twice_ne hr)

section FiniteInterface

open BinaryCircle

variable {T Γ I R K : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R] [Field K]
    {D : Data T Γ (Option K) I R} {q : ℕ} {U : Dual.Chart G L}
    {ed : Γ →+ G} {σ : G →+ G} {ρ : K →+* L}

omit [DecidableEq L] [CharP L 2] in
theorem Config.active (C : Config U) (arith : U.Arithmetic D q ed σ ρ)
    (W : Window (D.b true)) (r : Active T) :
    ∃ F : M L ≃ₗ[L] M L, U.Presents (ed (D.ι r.val)) F.toLinearMap := by
  apply C.presents
  rw [← map_nsmul,← map_nsmul,map_ne_zero_iff _ arith.inj,map_ne_zero_iff _ D.inj]
  exact W.four_ne r

omit [DecidableEq L] [CharP L 2] in
theorem infinite [Infinite L] (arith : U.Arithmetic D q ed σ ρ) : Infinite G :=
  Infinite.of_surjective _ arith.onto

end FiniteInterface

end BinarySecant.Tensor

