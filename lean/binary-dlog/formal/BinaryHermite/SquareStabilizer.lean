import BinaryHecke.Stabilizer
import BinaryHermite.Square
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Automorphism weights with the 2q stripping threshold

Bounding the total order of GL₂(k) by q⁴ would discard too many
primes for this choice of threshold. Its actual order has only the
factors q, q−1 and q+1. The kernel of reduction on a finite group of
bundle automorphisms has order a power of two.
-/

namespace BinaryHermite.Square

open BinaryHecke.Stabilizer

variable {n a q d : ℕ} {k B G R : Type*} [Field k] [Fintype k]
  [CommRing B] [IsLocalRing B] [Group G] [Finite G] [CommRing R]

/-- The order of the invertible two-by-two matrices in the coefficient
ring, with each factor displayed separately. -/
theorem card_gl_two (R : Type*) [CommRing R] (hk : Fintype.card k = q) :
    (Nat.card (Matrix (Fin 2) (Fin 2) k)ˣ:R) =
      (q:R) * ((q:R)-1) * ((q:R)^2-1) := by
  have hq : 0 < q := hk ▸ Fintype.card_pos
  rw [Matrix.card_GL_field (𝔽:=k) 2,Fin.prod_univ_two,hk]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one]
  rw [Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow _ _ hq),
    Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) q),Nat.cast_pow,Nat.cast_one]
  ring

/-- The split double line has unit automorphism order. -/
theorem gl_two_unit (s : Square n a q d) (hk : Fintype.card k = q) :
    IsUnit (Nat.card (Matrix (Fin 2) (Fin 2) k)ˣ : ZMod ((remaining n q)^2)) := by
  rw [card_gl_two _ hk]
  have h : (q:ZMod ((remaining n q)^2))^2 - 1 =
      ((q:ZMod ((remaining n q)^2))-1) * (q+1) := by ring
  rw [h]
  exact (s.unit_q.mul s.unit_q_sub).mul (s.unit_q_sub.mul s.unit_q_add)

variable [CharP k 2]

/-- This covers both ordinary and flag-preserving automorphism groups. -/
theorem stabilizer_unit (s : Square n a q d) (hk : Fintype.card k = q)
    (φ : B →+* k) (hφ : Function.Surjective φ)
    (ι : G →* Matrix (Fin 2) (Fin 2) B) (hi : Function.Injective ι) :
    IsUnit (Nat.card G : ZMod ((remaining n q)^2)) := by
  obtain ⟨j,r,he,_,hr⟩ := order_decomposition φ hφ ι hi
  rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_two]
  exact (s.unit_two.pow j).mul (isUnit_of_dvd_unit (Nat.cast_dvd_cast hr) (s.gl_two_unit hk))

/-- Each signed weight is uniquely defined already over the square
modulus. -/
theorem signed_stabilizer (s : Square n a q d) (hk : Fintype.card k = q)
    (φ : B →+* k) (hφ : Function.Surjective φ)
    (ι : G →* Matrix (Fin 2) (Fin 2) B) (hi : Function.Injective ι) (j : ℕ) :
    ∃! w : ZMod ((remaining n q)^2), IsUnit w ∧ (Nat.card G:ZMod ((remaining n q)^2))*w =
      (-1)^j :=
  signed_weight (s.stabilizer_unit hk φ hφ ι hi) (isUnit_one.neg.pow j)

end BinaryHermite.Square
