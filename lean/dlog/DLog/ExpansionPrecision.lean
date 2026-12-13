import DLog.BoxPrecision
import DLog.Expansion

/-!
# Precision of the sparse box expansion after lattice transformation

The input identity for each retained Gaussian product connects its original
sum to the transformed lattice sum. The sparse window estimate, the two
counts, truncation, and dyadic accumulation then apply to the same data.
-/

namespace DLog.Precision

open Finset

noncomputable section

variable {b D J : ℕ} {R : ℝ}

/-- The actual collection of products, with one lattice per product. -/
def boxExpansion (b J : ℕ) (L : Fin D → ℕ) (Z : Box.ProductIndex D J → LatticeData D) (R : ℝ) :=
  latticeExpansion (Box.products b J L) (Box.coeff b) Z R

theorem box_window_eq (b J : ℕ) (z : Fin D → ℤ) (L : Fin D → ℕ)
    (hL : ∀ i, 0 < L i) (phase : (Fin D → ℤ) → ℂ) (hp : ∀ x, ‖phase x‖ ≤ 1)
    (Z : Box.ProductIndex D J → LatticeData D) (R : ℝ)
    (hidentity : ∀ p ∈ Box.products b J L, Box.joint z L phase b p = (Z p).value) :
    (boxExpansion b J L Z R).window = ∑' x, phase x * Box.weight b J z L x := by
  rw [boxExpansion, lattice_window, Box.phase_weight_eq b J z L hL phase hp]
  exact sum_congr rfl fun p h => congrArg (_ * ·) (hidentity p h).symm

theorem box_estimates (hb : 4 ≤ b) (hD : 2 ≤ D) (hDb : D ≤ 2 * b)
    (hR : 0 ≤ R) (hr : R ^ 2 = 64 * (bits b D : ℝ))
    (L : Fin D → ℕ) (hmax : ∀ i, L i ≤ 2 ^ b) (Z : Box.ProductIndex D J → LatticeData D)
    (hz : ∀ p ∈ Box.products b J L, (Z p).Accuracy (bits b D) R) :
    (boxExpansion b J L Z R).Estimates D (bits b D) R := by
  have hc := Box.products_card_le hb J L hmax
  have hw := Box.coeff_mass_le hb J L hmax
  refine lattice_estimates hD hDb hR hr _ _ Z (hc.trans (expansion_bound b D)) (hw.trans ?_) hz
  exact_mod_cast expansion_bound b D

/-- Under the per-product transformation identities and local factor bounds,
the two accumulated integers give the desired approximation to the box sum. -/
theorem transformed_box_error_lt (hb : 4 ≤ b) (hD : 2 ≤ D) (hDb : D ≤ 2 * b) (hJ : 0 < J)
    (hcut : 64 * b < 2 ^ J * Box.basePrecision b)
    (z : Fin D → ℤ) (L : Fin D → ℕ) (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ 2 ^ b)
    (hvol : ∏ i, L i ≤ 2 ^ (2 * b)) (phase : (Fin D → ℤ) → ℂ)
    (hp : ∀ x, ‖phase x‖ ≤ 1)
    (hR : 0 ≤ R) (hr : R ^ 2 = 64 * (bits b D : ℝ))
    (Z : Box.ProductIndex D J → LatticeData D)
    (hz : ∀ p ∈ Box.products b J L, (Z p).Accuracy (bits b D) R)
    (hidentity : ∀ p ∈ Box.products b J L, Box.joint z L phase b p = (Z p).value) :
    ‖(boxExpansion b J L Z R).output (bits b D) -
      ∑ x ∈ Fintype.piFinset (fun i => Boundary.interval (z i) (L i)), phase x‖ <
      (1 / 2 : ℝ) ^ (20 * b) :=
  box_output_error_lt hb hDb hJ hcut z L hL hmax hvol phase hp hr
    (box_estimates hb hD hDb hR hr L hmax Z hz) (box_window_eq b J z L hL phase hp Z R hidentity)

end

end DLog.Precision
