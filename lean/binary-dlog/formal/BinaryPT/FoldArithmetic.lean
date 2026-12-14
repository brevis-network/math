import BinaryPT.Fold
import BinaryPT.Integer

/-!
# Sums and products of lists of binary numbers

The width of each partial result is bounded by the width of the input
list plus the width of the identity element. In particular, the numbers
in the list need no bound in value.
-/

namespace BinaryPT.P

variable {I : Type} {X : I → Tree}

theorem nsum {xs : I → List ℕ} (hxs : P X xs) : P X (fun i => (xs i).sum) := by
  refine hxs.foldr_of_width_le (f := fun _ a b => a + b) (P.const X (0 : ℕ)) ?_ ?_
  · intro J Y σ _ a b ha hb
    exact ha.nadd hb
  · intro i a b
    simp only [width_encode_nat]
    have := size_add_le a b
    omega

theorem nprod {xs : I → List ℕ} (hxs : P X xs) : P X (fun i => (xs i).prod) := by
  refine hxs.foldr_of_width_le (f := fun _ a b => a * b) (P.const X (1 : ℕ)) ?_ ?_
  · intro J Y σ _ a b ha hb
    exact ha.nmul hb
  · intro i a b
    simp only [width_encode_nat]
    have := size_mul_le a b
    omega

theorem isum {xs : I → List ℤ} (hxs : P X xs) : P X (fun i => (xs i).sum) := by
  refine hxs.foldr_of_width_le (f := fun _ a b => a + b) (P.const X (0 : ℤ)) ?_ ?_
  · intro J Y σ _ a b ha hb
    exact ha.iadd hb
  · intro i a b
    simp only [width_encode_int]
    have h := (Nat.size_le_size (Int.natAbs_add_le a b)).trans (size_add_le _ _)
    have hs := Bool.toNat_le (decide (a + b < 0))
    omega

theorem iprod {xs : I → List ℤ} (hxs : P X xs) : P X (fun i => (xs i).prod) := by
  refine hxs.foldr_of_width_le (f := fun _ a b => a * b) (P.const X (1 : ℤ)) ?_ ?_
  · intro J Y σ _ a b ha hb
    exact ha.imul hb
  · intro i a b
    simp only [width_encode_int, Int.natAbs_mul]
    have h := size_mul_le a.natAbs b.natAbs
    have hs := Bool.toNat_le (decide (a * b < 0))
    omega

end BinaryPT.P
