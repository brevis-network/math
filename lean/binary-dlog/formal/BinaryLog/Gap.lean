import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A forbidden coefficient gap over a perfect field of characteristic two

The main theorem `BinaryLog.Gap.no_gap` is the part of the augmented-span
argument after the Hasse derivative has removed the matrix coefficients.
For each binary digit, a Wronskian preserves a separation between the two
ends of a polynomial.  This makes each end separately divisible by the
squarefree digit factor, with a square quotient.  Iterating forces the
nonzero low-degree end to contain a factor of larger degree.
-/

noncomputable section

open Polynomial
open scoped Polynomial

namespace BinaryLog.Gap

variable {K : Type*} [Field K]

section Binary
variable [CharP K 2] [PerfectRing K 2]

/-- Substituting a power of two for the variable gives a power of a polynomial.
The inverse Frobenius is only used on the coefficients. -/
theorem expand_is_power (P : K[X]) (b : ℕ) :
    ∃ Q : K[X], expand K (2 ^ b) P = Q ^ 2 ^ b := by
  obtain ⟨Q, hQ⟩ := Polynomial.map_surjective (iterateFrobenius K 2 b)
    (iterateFrobeniusEquiv K 2 b).surjective P
  exact ⟨Q, by rw [← hQ, ← Polynomial.map_expand, Polynomial.map_iterateFrobenius_expand]⟩

/-- The kernel of the Wronskian with a separable polynomial consists of
multiples of that polynomial by squares. -/
theorem wronskian_kernel {F G : K[X]} (hF : F.Separable) :
    wronskian F G = 0 ↔ ∃ V : K[X], G = F * V ^ 2 := by
  constructor
  · intro hw
    have hc : IsCoprime F (derivative F) := hF
    have hd : F ∣ G := hc.dvd_of_dvd_mul_left (by
      rw [← sub_eq_zero.mp hw]
      exact dvd_mul_right F _)
    obtain ⟨V, rfl⟩ := hd
    have hw' : F * (F * derivative V) = 0 := by
      rw [← hw, wronskian, derivative_mul]
      ring
    have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hw').resolve_left hF.ne_zero)).resolve_left
      hF.ne_zero
    obtain ⟨Q, hQ⟩ := expand_is_power (contract 2 V) 1
    rw [pow_one, expand_contract' 2 hz] at hQ
    exact ⟨Q, congrArg (F * ·) hQ⟩
  · rintro ⟨V, rfl⟩
    rw [wronskian, derivative_mul, derivative_sq, CharTwo.two_eq_zero (R := K)]
    simp only [map_zero, zero_mul, mul_zero, add_zero]
    ring

omit [CharP K 2] [PerfectRing K 2] in
/-- The Wronskian lowers the order of vanishing at zero by at most one. -/
theorem wronskian_dvd {F G : K[X]} {n : ℕ} (h : X ^ n ∣ G) :
    X ^ (n - 1) ∣ wronskian F G := by
  apply dvd_sub
  · exact dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd h) _
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow X (Nat.sub_le n 1)).trans h) _

/-- Separation of the two Wronskian images forces them to vanish separately. -/
theorem separate {F L J : K[X]} {n : ℕ} (hF : F.Separable)
    (hJ : X ^ n ∣ J) (hsep : F.natDegree + L.natDegree < n)
    (hsq : ∃ V : K[X], L + J = F * V ^ 2) :
    (∃ U : K[X], L = F * U ^ 2) ∧ (∃ V : K[X], J = F * V ^ 2) := by
  have h := (wronskian_kernel hF).mpr hsq
  rw [wronskian_add_right] at h
  have hL : wronskian F L = 0 := by
    by_contra hn
    have hd : X ^ (n - 1) ∣ wronskian F L := by
      rw [eq_neg_of_add_eq_zero_left h]
      exact dvd_neg.mpr (wronskian_dvd hJ)
    have ht := natDegree_le_of_dvd hd hn
    rw [natDegree_X_pow] at ht
    have := natDegree_wronskian_lt_add hn
    omega
  rw [hL, zero_add] at h
  exact ⟨(wronskian_kernel hF).mp hL, (wronskian_kernel hF).mp h⟩


end Binary

section Digits

variable {ι : Type*} [Fintype ι]

/-- Product of unit-constant linear factors with prescribed multiplicities. -/
def factors (β : ι → K) (a : ι → ℕ) : K[X] :=
  ∏ i, (1 + C (β i) * X) ^ a i

theorem factors_at_zero (β : ι → K) (a : ι → ℕ) : (factors β a).eval 0 = 1 := by
  simp [factors, eval_prod]

theorem factors_ne_zero (β : ι → K) (a : ι → ℕ) : factors β a ≠ 0 := by
  intro h
  have hv := factors_at_zero β a
  rw [h, eval_zero] at hv
  exact zero_ne_one hv

theorem factors_degree {β : ι → K} (hβ : ∀ i, β i ≠ 0) (a : ι → ℕ) :
    (factors β a).natDegree = ∑ i, a i := by
  unfold factors
  rw [Polynomial.natDegree_prod _ _ (Finset.prod_ne_zero_iff.mp (factors_ne_zero β a))]
  apply Finset.sum_congr rfl
  intro i _
  have h : (C (β i) * X).natDegree = 1 := natDegree_C_mul_X _ (hβ i)
  rw [natDegree_pow, natDegree_add_eq_right_of_natDegree_lt (by simp [h]), h, mul_one]

theorem linear_coprime {x y : K} (h : x ≠ y) :
    IsCoprime (1 + C x * X) (1 + C y * X) := by
  refine ⟨C (y - x)⁻¹ * C y, -(C (y - x)⁻¹ * C x), ?_⟩
  calc
    _ = C (y - x)⁻¹ * C (y - x) := by rw [map_sub]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr h.symm), map_one]

theorem linear_separable {x : K} (h : x ≠ 0) : (1 + C x * X).Separable := by
  unfold Polynomial.Separable
  refine ⟨0, C x⁻¹, ?_⟩
  simp only [map_add, derivative_one, derivative_C_mul, derivative_X, zero_mul, zero_add, mul_one]
  rw [← map_mul, inv_mul_cancel₀ h, map_one]

/-- Distinct nonzero parameters give a separable binary digit factor. -/
theorem factors_separable {β : ι → K} (hinj : Function.Injective β) (hβ : ∀ i, β i ≠ 0)
    (v : ι → ℕ) : (factors β (fun i => v i % 2)).Separable := by
  unfold factors
  apply Polynomial.separable_prod
  · intro i j h
    exact (linear_coprime (hinj.ne h)).pow
  · intro i
    change ((1 + C (β i) * X) ^ (v i % 2)).Separable
    rcases Nat.mod_two_eq_zero_or_one (v i) with h | h
    · rw [h, pow_zero]
      exact separable_one
    · rw [h, pow_one]
      exact linear_separable (hβ i)

theorem factors_split (β : ι → K) (u v : ι → ℕ) (n : ℕ) :
    factors β (fun i => u i + n * v i) = factors β u * (factors β v) ^ n := by
  unfold factors
  simp_rw [pow_add, pow_mul', Finset.prod_mul_distrib, Finset.prod_pow]

theorem factors_digit (β : ι → K) (a : ι → ℕ) (b : ℕ) :
    factors β (fun i => a i % 2 ^ (b + 1)) =
      factors β (fun i => a i % 2 ^ b) *
        (factors β (fun i => a i / 2 ^ b % 2)) ^ 2 ^ b := by
  rw [← factors_split, pow_succ]
  simp_rw [Nat.mod_mul]

theorem factors_div (β : ι → K) (a : ι → ℕ) (B : ℕ) :
    factors β a = factors β (fun i => a i % B) * (factors β (fun i => a i / B)) ^ B := by
  rw [← factors_split]
  simp_rw [Nat.mod_add_div]

end Digits


/-- The order at zero is additive on powers of nonzero polynomials. -/
theorem root_pow {P : K[X]} (hp : P ≠ 0) (n : ℕ) :
    (P ^ n).rootMultiplicity 0 = n * P.rootMultiplicity 0 := by
  induction n with
  | zero =>
    rw [pow_zero, rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot]), zero_mul]
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih, Nat.succ_mul]

/-- A power whose coefficients vanish below a cutoff gives a bound on the
order at zero of the original polynomial when the other factor is a unit at zero. -/
theorem high_bound {T J : K[X]} (hT : T.eval 0 = 1) (hJ : J ≠ 0) {B δ M : ℕ}
    (hh : ∀ n, n + δ < M → (T * J ^ B).coeff n = 0) :
    M ≤ B * J.rootMultiplicity 0 + δ := by
  have ht : T ≠ 0 := by
    intro h
    rw [h, eval_zero] at hT
    exact zero_ne_one hT
  have dvd : ((X : K[X]) - C 0) ^ (M - δ) ∣ T * J ^ B := by
    rw [map_zero, sub_zero]
    exact X_pow_dvd_iff.mpr fun i hi => hh i (by omega)
  have hne := mul_ne_zero ht (pow_ne_zero B hJ)
  have h := (le_rootMultiplicity_iff hne).mpr dvd
  rw [rootMultiplicity_mul hne, rootMultiplicity_eq_zero (by simp [IsRoot, hT]),
    root_pow hJ] at h
  omega

section Layers

variable {ι : Type*} [Fintype ι] [CharP K 2] [PerfectRing K 2]

omit [PerfectRing K 2] in
/-- Remove the common low digits and one iterated Frobenius.
The remaining polynomial is the digit factor times a square. -/
theorem layer_shape (β : ι → K) (a : ι → ℕ) (V l j : K[X]) {k b : ℕ}
    (hb : b < k)
    (heq : factors β a * V ^ 2 ^ k =
      factors β (fun i => a i % 2 ^ b) * (l ^ 2 ^ b + j ^ 2 ^ b)) :
    ∃ Z : K[X], l + j = factors β (fun i => a i / 2 ^ b % 2) * Z ^ 2 := by
  let B := 2 ^ b
  let R := 2 ^ (k - b - 1)
  have hpow : 2 ^ k = (R * 2) * B := by
    unfold R B
    rw [← pow_succ, ← pow_add, show k - b - 1 + 1 + b = k by omega]
  refine ⟨factors β (fun i => a i / B / 2) * V ^ R, ?_⟩
  apply iterateFrobenius_inj K[X] 2 b
  rw [iterateFrobenius_def, iterateFrobenius_def, add_pow_expChar_pow]
  apply mul_left_cancel₀ (factors_ne_zero β (fun i => a i % 2 ^ b))
  rw [← heq, factors_div β a B, factors_div β (fun i => a i / B) 2, hpow,
    pow_mul, pow_mul, mul_pow, mul_pow, mul_pow]
  unfold B
  ring


/-- Given the initial endpoint bounds, separating the two endpoints and
dividing by the next squarefree factor peels one bit from both polynomials. -/
theorem lift_layer (β : ι → K) (a : ι → ℕ) (V L J l j : K[X]) (k b m δ : ℕ)
    (hb : b < k) (hm : 0 < m)
    (hinj : Function.Injective β) (hβ : ∀ i, β i ≠ 0)
    (hgap : 2 * δ + 2 ^ b * (∑ i, a i / 2 ^ b % 2) < 2 ^ k + ∑ i, a i % (2 ^ b))
    (hL : L ≠ 0) (hdeg : L.natDegree ≤ (m - 1) * 2 ^ k + δ)
    (hJ : ∀ n, n + δ < m * 2 ^ k → J.coeff n = 0)
    (heq : factors β a * V ^ 2 ^ k = L + J)
    (hl : L = factors β (fun i => a i % 2 ^ b) * l ^ 2 ^ b)
    (hj : J = factors β (fun i => a i % 2 ^ b) * j ^ 2 ^ b) :
    ∃ l' j' : K[X],
      L = factors β (fun i => a i % 2 ^ (b + 1)) * l' ^ 2 ^ (b + 1) ∧
      J = factors β (fun i => a i % 2 ^ (b + 1)) * j' ^ 2 ^ (b + 1) := by
  let F := factors β (fun i => a i / 2 ^ b % 2)
  let T := factors β (fun i => a i % 2 ^ b)
  have hs : F.Separable := factors_separable hinj hβ (fun i => a i / 2 ^ b)
  have hz : ∃ Z : K[X], l + j = F * Z ^ 2 :=
    layer_shape β a V l j hb (by rw [heq, hl, hj, mul_add])
  have hdvd : X ^ (F.natDegree + l.natDegree + 1) ∣ j := by
    by_cases hjz : j = 0
    · rw [hjz]
      exact dvd_zero _
    have hh : m * 2 ^ k ≤ 2 ^ b * j.rootMultiplicity 0 + δ :=
      high_bound (T := T) (factors_at_zero _ _) hjz (by rw [← hj]; exact hJ)
    have lp : l ^ 2 ^ b ≠ 0 := by
      intro hz'
      exact hL (by rw [hl, hz', mul_zero])
    rw [hl, natDegree_mul (factors_ne_zero _ _) lp, factors_degree hβ, natDegree_pow] at hdeg
    have hm' : m * 2 ^ k = (m - 1) * 2 ^ k + 2 ^ k := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    have hmul : 2 ^ b * (F.natDegree + l.natDegree) < 2 ^ b * j.rootMultiplicity 0 := by
      unfold F
      rw [factors_degree hβ, Nat.mul_add]
      omega
    have hc : F.natDegree + l.natDegree < j.rootMultiplicity 0 :=
      Nat.lt_of_mul_lt_mul_left hmul
    simpa only [map_zero, sub_zero] using (le_rootMultiplicity_iff hjz).mp hc
  obtain ⟨⟨l', hl'⟩, ⟨j', hj'⟩⟩ :=
    separate hs hdvd (Nat.lt_succ_self _) hz
  refine ⟨l', j', ?_, ?_⟩
  · rw [hl, hl', factors_digit, mul_pow, ← mul_assoc, pow_succ' (2 : ℕ) b, pow_mul]
  · rw [hj, hj', factors_digit, mul_pow, ← mul_assoc, pow_succ' (2 : ℕ) b, pow_mul]


/-- The two endpoints cannot be separated by the prescribed zero coefficient band.
The strict digit inequality is the denominator-free form of
`q / B + s_b / B - w_b > 2 * δ / B`, where `B = 2 ^ b`.
There is no condition on the degree of `U` or on the highest coefficient of `J`. -/
theorem no_gap (β : ι → K) (a : ι → ℕ) (U L J : K[X]) (k q m δ : ℕ)
    (hq : q = 2 ^ k) (hm : 0 < m)
    (hinj : Function.Injective β) (hβ : ∀ i, β i ≠ 0)
    (ha : ∀ i, a i < q)
    (htot : (m - 1) * q + δ < ∑ i, a i)
    (hgap : ∀ b : ℕ, b < k →
      2 * δ + 2 ^ b * (∑ i, a i / 2 ^ b % 2) < q + ∑ i, a i % (2 ^ b))
    (hL : L ≠ 0) (hdeg : L.natDegree ≤ (m - 1) * q + δ)
    (hJ : ∀ n, n + δ < m * q → J.coeff n = 0)
    (heq : (∏ i, (1 + C (β i) * X) ^ (a i)) * U.comp (X ^ q) = L + J) :
    False := by
  subst q
  obtain ⟨V, hV⟩ := expand_is_power U k
  change factors β a * expand K (2 ^ k) U = L + J at heq
  rw [hV] at heq
  have aux (b : ℕ) (hb : b ≤ k) : ∃ l j : K[X],
      L = factors β (fun i => a i % 2 ^ b) * l ^ 2 ^ b ∧
      J = factors β (fun i => a i % 2 ^ b) * j ^ 2 ^ b := by
    induction b with
    | zero =>
      exact ⟨L, J, by simp [factors, Nat.mod_one], by simp [factors, Nat.mod_one]⟩
    | succ b ih =>
      obtain ⟨l, j, hl, hj⟩ := ih (by omega)
      exact lift_layer β a V L J l j k b m δ hb hm hinj hβ
        (hgap b hb) hL hdeg hJ heq hl hj
  obtain ⟨l, _, hl, _⟩ := aux k le_rfl
  have hea : (fun i => a i % 2 ^ k) = a := funext fun i => Nat.mod_eq_of_lt (ha i)
  rw [hea] at hl
  have hd := natDegree_le_of_dvd (show factors β a ∣ L from ⟨_, hl⟩) hL
  rw [factors_degree hβ] at hd
  exact (not_lt_of_ge (hd.trans hdeg)) htot

end Layers

end BinaryLog.Gap

