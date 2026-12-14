import BinaryKummer.Geometry
import BinaryKummer.Sum
import BinaryKummer.One
import BinaryKummer.Nontrivial
import BinaryKummer.Diagonal
import BinaryKummer.TensorBasic

/-!
# Symmetry of the four-index correlation

The term of ratio one is combined with the projective boundary correction
before summing over ratios. The constant correction then vanishes by the
character sum. Finally the correction from the two permutation matrices
cancels the remaining asymmetric term.
-/

namespace BinaryKummer.Correlation

open Finset

variable {F K U R : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Field K] [CommGroup U] [CommRing R] {q : ℕ}

/-- The count weighted by the ratio of two roots. -/
def mass (χ : F →*₀ R) (x y x' y' : F) : R :=
  ∑ j : Fˣ, χ (j:F) * ((countN j x y x' y' + countB j x y x' y' : ℕ) : R)

/-- The constant endpoint adjustment disappears after summing, whereas
a special adjustment at ratio one contributes its full value. -/
theorem adjusted (χ : F →*₀ R) (hs : (∑ t : Fˣ, χ (t:F)) = 0)
    (x y x' y' : F) (m : ℕ) :
    mass χ x y x' y' + (m:R) =
      ∑ j : Fˣ, χ (j:F) * ((countN j x y x' y' + countB j x y x' y' +
        countE x y x' y' + (if j=1 then m else 0) : ℕ) : R) := by
  have h0 : (∑ j : Fˣ, χ (j:F) * (countE x y x' y' : R)) = 0 :=
    by rw [← sum_mul, hs, zero_mul]
  have h1 : (∑ j : Fˣ, χ (j:F) * ((if j=1 then m else 0 : ℕ) : R)) = m := by
    rw [sum_eq_single_of_mem 1 (mem_univ _)]
    · simp
    · intro j _ hj
      simp [hj]
  unfold mass
  conv_rhs =>
    arg 2
    ext j
    rw [Nat.cast_add, Nat.cast_add, mul_add, mul_add]
  rw [sum_add_distrib, sum_add_distrib, h0, h1, add_zero]

variable [CharP F 2] [CharP K 2]
variable (A : Circle F K U q) {c : Fˣ}

/-- The projective counts, including all degeneracies, yield equal weighted
sums after adjoining the opposite diagonal contribution. -/
theorem swapped_mass (χ : F →*₀ R) (hs : (∑ t : Fˣ, χ (t:F)) = 0)
    (hc : c ≠ 1) (hcard : Fintype.card F = q) (i j a b : U) :
    mass χ (A.X c i a) (A.Y c i a) (A.X c j b) (A.Y c j b) +
      ((q * diag (A.X c i b) (A.Y c i b) (A.X c j a) (A.Y c j a) : ℕ) : R) =
    mass χ (A.X c i b) (A.Y c i b) (A.X c j a) (A.Y c j a) +
      ((q * diag (A.X c i a) (A.Y c i a) (A.X c j b) (A.Y c j b) : ℕ) : R) := by
  rw [adjusted χ hs, adjusted χ hs]
  refine sum_congr rfl fun t _ => ?_
  have hn := Geometry.xy_ne A hc hcard
  have hd := Geometry.delta_swap A hc i a j b
  by_cases ht : t = 1
  · subst t
    have he := One.invariant (hn i a) (hn i b) hd (Geometry.weight_swap A hc i a j b)
    rw [hcard] at he
    rw [if_pos rfl, if_pos rfl, he]
  · have he := Nontrivial.invariant ht (hn i a) (hn j b) (hn i b) (hn j a) hd
      (Geometry.rad_swap A hc i a j b)
    rw [if_neg ht, if_neg ht, he]

variable [Fintype U] [DecidableEq U]

omit [CharP F 2] [CharP K 2] in
private theorem matrix_J (B : Matrix U U R) (i a : U) :
    (B * J U R) i a = B i a⁻¹ := by
  simp [Matrix.mul_apply, J, ← inv_eq_iff_eq_inv, mul_ite]

omit [CharP F 2] [CharP K 2] in
theorem correlation_eq (c : Fˣ) (χ : F →*₀ R) (i j a b : U) :
    correlation (P A c χ) (N A c χ) (T A c χ) q i j a b =
      mass χ (A.X c i a) (A.Y c i a) (A.X c j b) (A.Y c j b) +
        (q:R) * (Diagonal.extra i j a b : R) := by
  rw [correlation, matrix_J, matrix_J, matrix_J, matrix_J, Diagonal.extra_cast, mass,
    ← Sum.expand]
  rfl

omit [Fintype U] [Fintype F] in
private theorem diag_eq (hc : c ≠ 1) (i j a b : U) :
    diag (A.X c i a) (A.Y c i a) (A.X c j b) (A.Y c j b) =
      Diagonal.same i j a b := by
  simp only [diag, Diagonal.same, Geometry.coords_eq A hc i a j b]

/-- Equation (6), in coefficient form over any commutative ring. -/
theorem symmetric (χ : F →*₀ R) (hs : (∑ t : Fˣ, χ (t:F)) = 0)
    (hc : c ≠ 1) (hcard : Fintype.card F = q) (i j a b : U) :
    correlation (P A c χ) (N A c χ) (T A c χ) q i j a b =
      correlation (P A c χ) (N A c χ) (T A c χ) q i j b a := by
  rw [correlation_eq, correlation_eq]
  have h := swapped_mass A χ hs hc hcard i j a b
  rw [diag_eq A hc, diag_eq A hc, Nat.cast_mul, Nat.cast_mul] at h
  have hx := congrArg (fun n : ℕ => (q:R) * (n:R))
    (Diagonal.swap (Diagonal.circle_fixed A) i j a b)
  simp only [Nat.cast_add, mul_add] at hx
  exact add_right_cancel (b := (q : R) * Diagonal.same i j a b) (by
    rw [add_assoc, add_comm ((q:R) * (Diagonal.extra i j a b : R)), hx]
    rw [← add_assoc, h]
    exact add_right_comm _ _ _)

omit [Fintype U] in
/-- The exceptional scalar gives the identity matrix. -/
theorem exceptional (χ : F →*₀ R) (hc : c ≠ 1) (hcard : Fintype.card F = q) :
    T A c χ c = 1 := by
  ext i a
  simp only [T, Matrix.of_apply, H, Geometry.tau_c A hc hcard, Matrix.one_apply]
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · simp
  · intro t _ ht
    simp [ht]

omit [Fintype U] in
/-- Its inverse gives the inversion permutation. -/
theorem exceptional_inv (χ : F →*₀ R) (hc : c ≠ 1) (hcard : Fintype.card F = q) :
    T A c χ c⁻¹ = J U R := by
  ext i a
  simp only [T, Matrix.of_apply, H, Geometry.tau_cinv A hc hcard, J]
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · have he : i = a⁻¹ ↔ a = i⁻¹ := eq_comm.trans inv_eq_iff_eq_inv
    simp [he]
  · intro t _ ht
    simp [ht]

/-- All the identities used by the exterior-square argument. -/
theorem tensor_hyp (χ : F →*₀ R) (hs : (∑ t : Fˣ, χ (t:F)) = 0)
    (hc : c ≠ 1) (hcard : Fintype.card F = q) :
    Tensor.Hyp (P A c χ) (N A c χ) (T A c χ) q c χ := by
  have hne : c ≠ c⁻¹ := by
    intro he
    have h : (c:F) = (c:F)⁻¹ := by simpa only [Units.val_inv_eq_inv_val] using congrArg Units.val he
    exact Geometry.tau_ne hc (CharTwo.add_eq_zero.mpr h)
  exact ⟨hcard, hne, exceptional A χ hc hcard, exceptional_inv A χ hc hcard,
    Sum.first_inv χ A c hs (Geometry.xy_ne A hc hcard),
    Sum.first χ A c hs (Geometry.xy_ne A hc hcard), symmetric A χ hs hc hcard⟩

end BinaryKummer.Correlation
