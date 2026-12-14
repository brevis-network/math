import BinaryCircle.SphericalBasic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card

/-!
# The norm-fiber spherical function and its operator equations

Translation by an anti-rational element gives both character
orthogonality and the two multipliers in the degree-two operator.
The rational operator uses the unique exceptional modification in a
one-dimensional image. The degree-two operator uses the rank sum
with its common kernel restored.
-/

namespace BinaryCircle

open Finset

variable {R Γ P : Type*} [CommRing R] [AddCommGroup Γ]

section Character

variable (χ : Γ → Rˣ) (hadd : ∀ x y, χ (x+y) = χ x * χ y)

include hadd in
theorem chi_zero : χ 0 = 1 := by
  have h := hadd 0 0
  rw [zero_add] at h
  exact mul_left_cancel ((mul_one _).trans h) |>.symm

include hadd in
theorem chi_neg (x : Γ) : χ (-x) = (χ x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hadd, neg_add_cancel, chi_zero χ hadd]

variable [Fintype Γ] [DecidableEq Γ]

omit [Fintype Γ] [DecidableEq Γ] in
/-- An arbitrary translation preserves the sum if it preserves the index
set. This is valid even when the set is empty. -/
theorem sum_translate (S : Finset Γ) (A : Γ)
    (hs : ∀ x, x+A ∈ S ↔ x ∈ S) (v : Γ → R) :
    ∑ x ∈ S, v (x+A) = ∑ x ∈ S, v x := by
  apply Finset.sum_bij (fun x _ => x+A)
  · exact fun x hx => (hs x).mpr hx
  · exact fun _ _ _ _ he => add_right_cancel he
  · intro y hy
    exact ⟨y-A, (hs _).mp (by rw [sub_add_cancel]; exact hy), sub_add_cancel y A⟩
  · exact fun _ _ => rfl

theorem normFiber_shift (σ : Γ →+ Γ) {A : Γ} (ha : σ A = -A) (δ x : Γ) :
    x+A ∈ normFiber σ δ ↔ x ∈ normFiber σ δ := by
  rw [mem_normFiber,mem_normFiber,map_add,ha,add_add_add_comm,add_neg_cancel,add_zero]

omit [Fintype Γ] [DecidableEq Γ] in
/-- Translation orthogonality uses invertibility of a scalar difference,
so it works over a square modulus. -/
theorem vanishing_translate (S : Finset Γ) (A : Γ)
    (hs : ∀ x, x+A ∈ S ↔ x ∈ S) (v : Γ → R)
    (a : R) (hu : IsUnit (a-1)) (hv : ∀ t, v (t+A) = a * v t) :
    ∑ x ∈ S, v x = 0 := by
  have h := sum_translate S A hs v
  simp only [hv, ← Finset.mul_sum] at h
  apply hu.mul_right_eq_zero.mp
  rw [sub_mul,one_mul,h,sub_self]

include hadd in
theorem zero_sum (σ : Γ →+ Γ) {A : Γ} (ha : σ A = -A)
    (hu : IsUnit ((χ A).val - 1)) (δ : Γ) :
    ∑ t ∈ normFiber σ δ, (χ t).val = 0 := by
  refine vanishing_translate _ A (normFiber_shift σ ha δ) _ _ hu ?_
  intro t
  rw [hadd,Units.val_mul,mul_comm]

omit [DecidableEq Γ] in
include hadd in
theorem zero_squares {A : Γ} (hu : IsUnit ((χ A).val^2 - 1)) :
    ∑ t, (χ t).val^2 = 0 := by
  refine vanishing_translate _ A (by simp) _ _ hu ?_
  intro t
  rw [hadd,Units.val_mul,mul_pow,mul_comm]

omit [DecidableEq Γ] in
include hadd in
theorem zero_inverse_squares {A : Γ} (hu : IsUnit ((χ A).val^2 - 1)) :
    ∑ t, ((χ t)⁻¹).val^2 = 0 := by
  simp_rw [← chi_neg χ hadd]
  exact (Fintype.sum_equiv (Equiv.neg Γ) _ _ (fun _ => rfl)).trans (zero_squares χ hadd hu)

include hadd in
/-- Translating only the test function gives the inverse character
multiplier. -/
theorem weighted_shift (σ : Γ →+ Γ) {A : Γ} (ha : σ A = -A) (δ : Γ) (v : Γ → R) :
    (∑ t ∈ normFiber σ δ, (χ t).val * v (t+A)) =
      ((χ A)⁻¹).val * ∑ t ∈ normFiber σ δ, (χ t).val * v t := by
  rw [← sum_translate _ A (normFiber_shift σ ha δ) (fun t => (χ t).val * v t),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [hadd,Units.val_mul,← mul_assoc, mul_left_comm ((χ A)⁻¹).val,
    Units.inv_mul,mul_one]

include hadd in
theorem weighted_unshift (σ : Γ →+ Γ) {A : Γ} (ha : σ A = -A) (δ : Γ) (v : Γ → R) :
    (∑ t ∈ normFiber σ δ, (χ t).val * v (t-A)) =
      (χ A).val * ∑ t ∈ normFiber σ δ, (χ t).val * v t := by
  have h := weighted_shift χ hadd σ (A := -A) (by rw [map_neg,ha]) δ v
  rw [chi_neg χ hadd, inv_inv] at h
  simpa only [sub_eq_add_neg] using h

end Character

section Operators

variable [Fintype Γ] [DecidableEq Γ]

/-- Duality and Frobenius transport on the determinant fiber imply
symmetry of the geometric dimensions, before specializing to a rational flag. -/
theorem sym_dim (σ : Γ →+ Γ) (hinv : Function.Involutive σ) (δ : Γ)
    (m m' : Γ → ℕ) (hdual : ∀ t, m t = m (δ-t))
    (hfrob : ∀ t, m' (σ t) = m t)
    {t : Γ} (ht : t ∈ normFiber σ δ) :
    m' t = m t ∧ m' (σ t) = m t := by
  have hs : δ-t = σ t := by rw [← mem_normFiber.mp ht,add_sub_cancel_left]
  refine ⟨?_,hfrob t⟩
  calc
    _ = m' (σ (σ t)) := by rw [hinv]
    _ = m (σ t) := hfrob _
    _ = m t := by simpa only [hs] using (hdual t).symm

/-- Sums over the directions and over the determinant fiber can be
interchanged without any choice of representatives. -/
theorem sum_phi (q : R) (χ : Γ → Rˣ) (σ : Γ →+ Γ) (δ : Γ)
    (μ : Finset P) (W : P → Γ → ℕ) :
    (∑ x ∈ μ, phi q χ σ δ (W x)) =
      -(∑ t ∈ normFiber σ δ, (χ t).val * ∑ x ∈ μ, f q (W x t)) := by
  simp only [phi, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The distinguished direction contributes one extra dimension, hence
the unweighted sum is exactly one. -/
theorem rational_sum (q : ℕ) (μ : Finset P) (m : P → ℕ) (hc : μ.card = q+1)
    (hd : ∃ r x, x ∈ μ ∧ m x = r+1 ∧ ∀ y ∈ μ, y ≠ x → m y = r) :
    ∑ x ∈ μ, f (q:R) (m x) = 1 := by
  classical
  obtain ⟨r,x,hx,he,ho⟩ := hd
  rw [← Finset.sum_erase_add _ _ hx,he]
  have h : ∑ y ∈ μ.erase x, f (q:R) (m y) =
      ∑ _ ∈ μ.erase x, f (q:R) r := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [ho y (mem_erase.mp hy).2 (mem_erase.mp hy).1]
  rw [h,Finset.sum_const,Finset.card_erase_of_mem hx,hc,Nat.add_sub_cancel,nsmul_eq_mul,
    f_recurrence]

/-- Only odd-degree sources contribute to the rational-place calculation.
Their total is zero by character orthogonality. -/
theorem rational_operator (q : ℕ) (χ : Γ → Rˣ) (σ : Γ →+ Γ) (δ : Γ)
    (μ : Finset P) (W : P → Γ → ℕ)
    (hz : ∑ t ∈ normFiber σ δ, (χ t).val = 0) (hc : μ.card = q+1)
    (hd : ∀ t ∈ normFiber σ δ,
      ∃ r x, x ∈ μ ∧ W x t = r+1 ∧ ∀ y ∈ μ, y ≠ x → W y t = r) :
    ∑ x ∈ μ, phi (q:R) χ σ δ (W x) = 0 := by
  rw [sum_phi, neg_eq_zero]
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro t ht
  rw [rational_sum q μ (fun x => W x t) hc (hd t ht),mul_one]

/-- A unique exceptional geometric direction is fixed by Frobenius
because the geometric dimension is preserved. -/
theorem rational_exception (μ : Finset P) (τ : P → P) (m : P → ℕ)
    (hμ : ∀ x, x ∈ μ ↔ τ x = x) (hs : ∀ x, m (τ x) = m x)
    (h : ∃ r x, m x = r+1 ∧ ∀ y, y ≠ x → m y = r) :
    ∃ r x, x ∈ μ ∧ m x = r+1 ∧ ∀ y ∈ μ, y ≠ x → m y = r := by
  obtain ⟨r,x,hx,ho⟩ := h
  refine ⟨r,x,(hμ x).mpr ?_,hx,fun y _ => ho y⟩
  by_contra hne
  have he := ho _ hne
  rw [hs,hx] at he
  omega

theorem rational_operator_of_symmetry (q : ℕ) (χ : Γ → Rˣ) (σ : Γ →+ Γ) (δ : Γ)
    (μ : Finset P) (τ : P → P) (W : P → Γ → ℕ)
    (hz : ∑ t ∈ normFiber σ δ, (χ t).val = 0) (hc : μ.card = q+1)
    (hμ : ∀ x, x ∈ μ ↔ τ x = x)
    (hs : ∀ t ∈ normFiber σ δ, ∀ x, W (τ x) t = W x t)
    (hd : ∀ t ∈ normFiber σ δ, ∃ r x, W x t = r+1 ∧ ∀ y, y ≠ x → W y t = r) :
    ∑ x ∈ μ, phi (q:R) χ σ δ (W x) = 0 :=
  rational_operator q χ σ δ μ W hz hc
    (fun t ht => rational_exception μ τ _ hμ (hs t ht) (hd t ht))

/-- The coefficient `q+1` in the restored rank sum vanishes after
weighting. The two remaining terms are translated by opposite elements.
The minus sign on the left is the central twist in degree two. -/
theorem double_operator_raw (q : ℕ) (χ : Γ → Rˣ) (σ : Γ →+ Γ) (δ : Γ)
    (μ : Finset P) (W : P → Γ → ℕ) (m : Γ → ℕ) (A : Γ)
    (hadd : ∀ x y, χ (x+y) = χ x * χ y) (ha : σ A = -A)
    (hz : ∑ t ∈ normFiber σ δ, (χ t).val = 0)
    (hd : ∀ t ∈ normFiber σ δ, ∑ x ∈ μ, f (q:R) (W x t) =
      (q:R)+1 - q*(f (q:R) (m (t+A)) + f (q:R) (m (t-A)))) :
    -(∑ x ∈ μ, phi (q:R) χ σ δ (W x)) =
      (q:R)*((χ A).val + ((χ A)⁻¹).val)*phi (q:R) χ σ δ m := by
  let v := fun t => f (q:R) (m t)
  rw [sum_phi,neg_neg]
  calc
    _ = ∑ t ∈ normFiber σ δ, ((χ t).val * ((q:R)+1) -
        q * ((χ t).val * v (t+A) + (χ t).val * v (t-A))) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [hd t ht]
      unfold v
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, ← Finset.mul_sum,
        Finset.sum_add_distrib, weighted_shift χ hadd σ ha δ v, weighted_unshift χ hadd σ ha δ v]
      unfold phi v
      ring

/-- The two choices of orientation give exactly the same eigenvalue. -/
theorem double_operator (q : ℕ) (χ : Γ → Rˣ) (σ : Γ →+ Γ) (δ : Γ)
    (μ : Finset P) (W : P → Γ → ℕ) (m : Γ → ℕ) (A : Γ) (u : Rˣ)
    (hadd : ∀ x y, χ (x+y) = χ x * χ y) (ha : σ A = -A)
    (hmark : χ A = u^2 ∨ (χ A)⁻¹ = u^2)
    (hz : ∑ t ∈ normFiber σ δ, (χ t).val = 0)
    (hd : ∀ t ∈ normFiber σ δ, ∑ x ∈ μ, f (q:R) (W x t) =
      (q:R)+1 - q*(f (q:R) (m (t+A)) + f (q:R) (m (t-A)))) :
    -(∑ x ∈ μ, phi (q:R) χ σ δ (W x)) =
      (q:R)*(u.val^2 + (u⁻¹).val^2)*phi (q:R) χ σ δ m := by
  rw [double_operator_raw q χ σ δ μ W m A hadd ha hz hd]
  have he : (χ A).val + ((χ A)⁻¹).val = u.val^2 + (u⁻¹).val^2 := by
    rcases hmark with h | h
    · rw [h, ← inv_pow, Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
    · have h' := congrArg Inv.inv h
      rw [inv_inv,← inv_pow] at h'
      rw [h,h',Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,add_comm]
  rw [he]

end Operators

section Marked

/-- Passing to the inverse does not change whether the difference
from one is a unit. -/
theorem inverse_difference (z : Rˣ) (h : IsUnit (z.val-1)) :
    IsUnit ((z⁻¹).val-1) := by
  have he : (z⁻¹).val - 1 = -(z⁻¹).val * (z.val-1) := by
    rw [neg_mul,mul_sub,Units.inv_mul,mul_one,neg_sub]
  rw [he]
  exact (z⁻¹).isUnit.neg.mul h

theorem marked_unit {z u : Rˣ} (h : z = u^2 ∨ z⁻¹ = u^2)
    (hu : IsUnit (u.val^2 - 1)) : IsUnit (z.val-1) := by
  rcases h with he | he
  · rwa [he,Units.val_pow_eq_pow_val]
  · have hi : IsUnit ((z⁻¹).val - 1) := by rwa [he,Units.val_pow_eq_pow_val]
    simpa only [inv_inv] using inverse_difference z⁻¹ hi

theorem marked_square_unit {z u : Rˣ} (h : z = u^2 ∨ z⁻¹ = u^2)
    (hu : IsUnit (u.val^4 - 1)) : IsUnit (z.val^2-1) := by
  have he : z^2 = (u^2)^2 ∨ (z^2)⁻¹ = (u^2)^2 := by
    rcases h with h|h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [← inv_pow,h])
  have hm : IsUnit ((u^2).val^2 - 1) := by
    rw [Units.val_pow_eq_pow_val,← pow_mul]
    exact hu
  simpa only [Units.val_pow_eq_pow_val] using marked_unit he hm

variable [Fintype Γ] [DecidableEq Γ]

/-- The three sums used in the operator calculation and the spherical norm. -/
theorem zero_sums (χ : Γ → Rˣ) (σ : Γ →+ Γ) (A : Γ) (u : Rˣ)
    (hadd : ∀ x y, χ (x+y) = χ x * χ y) (ha : σ A = -A)
    (hmark : χ A = u^2 ∨ (χ A)⁻¹ = u^2)
    (hu : IsUnit (u.val^2 - 1)) (hu' : IsUnit (u.val^4 - 1)) :
    (∀ δ, ∑ t ∈ normFiber σ δ, (χ t).val = 0) ∧
    (∑ t, (χ t).val^2 = 0) ∧ (∑ t, ((χ t)⁻¹).val^2 = 0) := by
  have hs := marked_square_unit hmark hu'
  exact ⟨zero_sum χ hadd σ ha (marked_unit hmark hu),zero_squares χ hadd hs,
    zero_inverse_squares χ hadd hs⟩

end Marked

section Values

variable [Fintype Γ] [DecidableEq Γ] (q : R) (χ : Γ → Rˣ) (σ : Γ →+ Γ)

/-- Twisting by a rational degree-zero line translates the determinant
by twice its class and preserves the value of the function. -/
theorem phi_twist (δ y : Γ) (m m' : Γ → ℕ)
    (hadd : ∀ x y, χ (x+y) = χ x * χ y)
    (hy : σ y = y) (ht : χ y = 1) (hm : ∀ t, m' (t+y) = m t) :
    phi q χ σ (δ+(y+y)) m' = phi q χ σ δ m := by
  unfold phi
  apply congrArg Neg.neg
  symm
  apply Finset.sum_bij (fun t _ => t+y)
  · intro t h
    rw [mem_normFiber,map_add,hy,add_add_add_comm,mem_normFiber.mp h]
  · exact fun _ _ _ _ h => add_right_cancel h
  · intro t h
    refine ⟨t-y,mem_normFiber.mpr ?_,sub_add_cancel _ _⟩
    rw [map_sub,hy,sub_add_sub_comm,mem_normFiber.mp h,add_sub_cancel_right]
  · intro t _
    rw [hadd,ht,mul_one,hm]

/-- The higher line of an unstable bundle gives the same dimension
for every summand, so the value is zero. -/
theorem phi_unstable (δ : Γ) (m : Γ → ℕ)
    (hz : ∑ t ∈ normFiber σ δ, (χ t).val = 0) {r : ℕ}
    (hm : ∀ t ∈ normFiber σ δ, m t = r) : phi q χ σ δ m = 0 := by
  rw [phi,neg_eq_zero]
  have he : (∑ t ∈ normFiber σ δ, (χ t).val * f q (m t)) =
      ∑ t ∈ normFiber σ δ, (χ t).val * f q r :=
    Finset.sum_congr rfl (fun t ht => by rw [hm t ht])
  rw [he,← Finset.sum_mul,hz,zero_mul]

theorem phi_single (x : Γ) (m : Γ → ℕ) (hx : σ x = x) (ht : χ x = 1)
    (hm : ∀ t, t ≠ x → m t = 0) :
    phi q χ σ (x+x) m = -f q (m x) := by
  rw [phi,Finset.sum_eq_single_of_mem x (by rw [mem_normFiber,hx])]
  · rw [ht,Units.val_one,one_mul]
  · intro t _ h
    rw [hm t h,f_zero,mul_zero]

theorem phi_split (x : Γ) (m : Γ → ℕ) (hx : σ x = x) (ht : χ x = 1)
    (he : m x = 2) (hm : ∀ t, t ≠ x → m t = 0) :
    phi q χ σ (x+x) m = q-1 := by
  rw [phi_single q χ σ x m hx ht hm,he,f_two,neg_sub]

theorem phi_jordan (x : Γ) (m : Γ → ℕ) (hx : σ x = x) (ht : χ x = 1)
    (he : m x = 1) (hm : ∀ t, t ≠ x → m t = 0) :
    phi q χ σ (x+x) m = -1 := by
  rw [phi_single q χ σ x m hx ht hm,he,f_one]

/-- Two distinct rational classes are both outside the determinant
fiber on which the sum is taken. -/
theorem phi_distinct (x y : Γ) (m : Γ → ℕ) (hx : σ x = x) (hy : σ y = y)
    (hne : x ≠ y) (hm : ∀ t, t ≠ x → t ≠ y → m t = 0) :
    phi q χ σ (x+y) m = 0 := by
  rw [phi,neg_eq_zero]
  apply Finset.sum_eq_zero
  intro t ht
  have hx' : t ≠ x := by
    rintro rfl
    rw [mem_normFiber,hx] at ht
    exact hne (add_left_cancel ht)
  have hy' : t ≠ y := by
    rintro rfl
    rw [mem_normFiber,hy] at ht
    exact hne (add_right_cancel ht.symm)
  rw [hm t hx' hy',f_zero,mul_zero]

/-- A pair of nonrational conjugates contributes its two traces. -/
theorem phi_pair (x : Γ) (m : Γ → ℕ)
    (hinv : Function.Involutive σ) (hne : σ x ≠ x)
    (ht : χ (σ x) = (χ x)⁻¹)
    (hx : m x = 1) (hy : m (σ x) = 1)
    (hm : ∀ t, t ≠ x → t ≠ σ x → m t = 0) :
    phi q χ σ (x+σ x) m = -((χ x).val + ((χ x)⁻¹).val) := by
  have h₁ : x ∈ normFiber σ (x+σ x) := mem_normFiber.mpr rfl
  have h₂ : σ x ∈ (normFiber σ (x+σ x)).erase x :=
    mem_erase.mpr ⟨hne,mem_normFiber.mpr (by rw [hinv,add_comm])⟩
  rw [phi, ← Finset.add_sum_erase _ _ h₁, Finset.sum_eq_single_of_mem (σ x) h₂]
  · rw [hx,hy,f_one,mul_one,mul_one,ht]
  · intro t h h'
    rw [hm t (mem_erase.mp h).1 h',f_zero,mul_zero]

end Values

end BinaryCircle
