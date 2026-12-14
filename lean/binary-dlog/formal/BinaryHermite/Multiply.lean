import BinaryHermite.Bit

/-!
# Polynomial clearing of the two Hermite components

Multiplying by a Q-th power preserves the sparse residue condition.
After multiplying the unknown H by J, their product contributes only
such a factor. The two Hasse combinations recover the A and B terms
separately. Multiplication by Δ^(Q-1) completes the remaining factor
to a Q-th power. No inversion of polynomials is needed.
-/

namespace BinaryHermite

open Polynomial Finset

variable {K : Type*} [Field K] {d r Q h : ℕ} {P : K[X]}

namespace W

theorem mul_expand (hp : W Q h P) (hQ : 0<Q) (R : K[X]) :
    W Q h (P * expand K Q R) := by
  intro n hn
  rw [coeff_mul] at hn
  obtain ⟨⟨i,j⟩,hij,hc⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hi := hp i (left_ne_zero_of_mul hc)
  have hj : Q ∣ j := by
    by_contra hne
    apply right_ne_zero_of_mul hc
    rw [coeff_expand hQ,if_neg hne]
  rw [← show i+j=n from mem_antidiagonal.mp hij,Nat.add_mod,
    Nat.mod_eq_zero_of_dvd hj,add_zero,Nat.mod_mod]
  exact hi

/-- Closure under multiplication by a Q-th power in characteristic two. -/
theorem mul_pow [CharP K 2] (hp : W Q h P) (hQ : ∃ k : ℕ, Q=2^k) (R : K[X]) :
    W Q h (P * R^Q) := by
  obtain ⟨k,rfl⟩ := hQ
  rw [← map_iterateFrobenius_expand 2,Polynomial.map_expand]
  exact hp.mul_expand (by positivity) _

theorem pow_mul [CharP K 2] (hp : W Q h P) (hQ : ∃ k : ℕ, Q=2^k) (R : K[X]) :
    W Q h (R^Q * P) := by
  rw [mul_comm]
  exact hp.mul_pow hQ R

end W

namespace Multiply

variable [CharP K 2] {H J F' A B G : K[X]}

/-- Evaluate both unscaled combinations on the folded expression. -/
theorem components (p : Size d r Q h) (η c : K) (hH : H*J=F'^Q)
    (hA : W Q h A) (hB : W Q h B)
    (hG : G=H*(U Q η c*A+X^Q*B)) :
    M₁ Q h η c J G = Δ h c * X^(2*Q) * F'^Q * B ∧
    M₂ h J G = Δ h c * X^Q * F'^Q * A := by
  have hJG : J*G = U Q η c*(F'^Q*A) + X^Q*(F'^Q*B) := by
    rw [hG,← mul_assoc,mul_comm J H,hH]
    ring
  have he : M₂ h J G = Δ h c * X^Q * F'^Q * A := by
    rw [M₂,hJG,E_add,E_U p η c (hA.pow_mul p.Qpow F'),
      E_zero p ((hB.pow_mul p.Qpow F').pow_mul p.Qpow X)]
    ring
  refine ⟨?_,he⟩
  rw [M₁,hJG,he,pow_mul']
  ring

/-- A common final factor restores sparse support in both components. -/
theorem sparse (p : Size d r Q h) (η c : K) (hH : H*J=F'^Q)
    (hA : W Q h A) (hB : W Q h B)
    (hG : G=H*(U Q η c*A+X^Q*B)) :
    W Q h (M₁ Q h η c J G * Δ h c ^ (Q-1)) ∧ W Q h (M₂ h J G * Δ h c ^ (Q-1)) := by
  obtain ⟨h₁,h₂⟩ := components p η c hH hA hB hG
  have hQ : 1≤Q := by have := p.hd; have := p.hQ; omega
  have he : Δ h c * Δ h c ^ (Q-1) = Δ h c ^ Q := by
    rw [← pow_succ',Nat.sub_add_cancel hQ]
  rw [h₁,h₂]
  constructor
  · have hm : Δ h c * X^(2*Q) * F'^Q * B * Δ h c ^ (Q-1) =
        (Δ h c * X^2 * F')^Q * B := by
      rw [mul_pow,mul_pow,← pow_mul,← he]
      ring
    rw [hm]
    exact hB.pow_mul p.Qpow _
  · have hm : Δ h c * X^Q * F'^Q * A * Δ h c ^ (Q-1) =
        (Δ h c * X * F')^Q * A := by
      rw [mul_pow,mul_pow,← he]
      ring
    rw [hm]
    exact hA.pow_mul p.Qpow _

end Multiply

end BinaryHermite
