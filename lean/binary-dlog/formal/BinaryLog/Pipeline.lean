import BinaryLog.Decode
import BinaryLog.Hasse
import BinaryLog.Multiplicity
import BinaryLog.RadixBasic
import BinaryLog.MaskBasic
import BinaryLog.Parameters
import BinaryLog.Orbit

/-!
# From second moments to an exponent

The data needed by the decoder are a table of second moments, the two
known Frobenius orbits and the mask. Here we link the forbidden-gap
argument to the linear decoder and to recovery by root multiplicities.
-/

noncomputable section

namespace BinaryLog.Pipeline

open Polynomial Reconstruct

variable {K I F : Type*} [Field K] [Field I] [Field F]
variable {k q d : ℕ}

/-- Parameters used in one degree. None depend on the unknown exponent. -/
structure Data (k d : ℕ) (F I K : Type*) [Field F] [Field I] [Field K] where
  e : I →+* K
  α : K
  u : I
  enc : F ≃ Fin (2 ^ k)
  ξ : Fin d ↪ F
  p : Fin d

/-- Algebraic conditions for using the decoder at radix `q`. -/
structure Sound [Fintype I] (q : ℕ) (A : Data k d F I K) : Prop where
  hd : 3 ≤ d
  hq : q = 2 ^ k
  size : 256 * d ^ 2 ≤ q
  card : Fintype.card I = q ^ 2
  fixed : A.u ^ q = A.u
  u_ne : A.u ≠ 0
  period : A.α ^ (q ^ d) = A.α
  large : A.α ^ (q ^ 2) ≠ A.α
  distinct : Function.Injective (orbit q d A.e A.α A.u)
  nonzero : ∀ i, orbit q d A.e A.α A.u i ≠ 0

section Size

theorem size_bounds (hd : 3 ≤ d) (hsize : 256 * d ^ 2 ≤ q) :
    3 ≤ q ∧ d + 1 < q ∧ d ≤ q / 8 ∧ 2 ≤ q / 8 := by
  have h : d ≤ d ^ 2 := by nlinarith
  omega

theorem support_bound {S : ℕ} (htot : S + q / 2 = d * (q - 1)) :
    S + q / 8 ≤ d * q := by
  have h := Nat.mul_le_mul_left d (Nat.sub_le q 1)
  omega

variable [Fintype I] {A : Data k d F I K}

theorem Sound.radix (h : Sound q A) : 3 ≤ q := (size_bounds h.hd h.size).1

theorem Sound.k_pos (h : Sound q A) : 0 < k := by
  have h' := h.radix
  by_contra! hk
  rw [h.hq, Nat.eq_zero_of_le_zero hk, pow_zero] at h'
  omega

theorem Sound.even (h : Sound q A) : Even q := by
  have hk := h.k_pos
  rw [h.hq, ← Nat.sub_add_cancel hk, pow_succ, Nat.mul_two]
  exact ⟨_, rfl⟩

theorem Sound.groupOdd (h : Sound q A) : Odd (q ^ d - 1) := by
  have hd : 0 < d := by have := h.hd; omega
  have he : Even (q ^ d) := by
    rw [← Nat.sub_add_cancel hd, pow_succ]
    exact h.even.mul_left _
  have hp : 0 < q ^ d := Nat.pow_pos (by have := h.radix; omega)
  obtain ⟨r, hr⟩ := he
  exact ⟨r - 1, by omega⟩

theorem Sound.group_pos (h : Sound q A) : 0 < q ^ d - 1 := by
  obtain ⟨r, hr⟩ := h.groupOdd
  omega

end Size

/-- Read the first of the two digit lists from the recovered polynomial. -/
def readPack (β : Fin d × Bool → K) (q : ℕ) (G : Samples q → Samples q → K) : ℕ :=
  let P := decode q d G
  Radix.pack q (fun i => P.rootMultiplicity (-(β (i,false))⁻¹))

/-- The Hasse and binary-digit bounds imply that reading the reconstructed
polynomial returns exactly the packed first component. -/
theorem readPack_correct [CharP K 2] [PerfectRing K 2]
    (β : Fin d × Bool → K) (a : Fin d × Bool → ℕ)
    (hd : 3 ≤ d) (hq : q = 2 ^ k) (hsize : 256 * d ^ 2 ≤ q)
    (hinj : Function.Injective β) (hβ : ∀ i, β i ≠ 0)
    (htotal : (∑ i, a i) + q/2 = d*(q-1))
    (ha : ∀ i, a i + (d+1) < q)
    (htot : (d-1)*q + (2*d*(d+2)+3) < ∑ i, a i)
    (hgap : ∀ l : ℕ, 1 ≤ l → l ≤ d+1 → ∀ b : ℕ, b < k →
      2 * (2*d*(d+2)+3) + 2^b * (∑ i, (a i + l) / 2^b % 2) <
        q + ∑ i, (a i + l) % (2^b)) :
    readPack β q (gram (sample (Gap.factors β a).coeff q d)) =
      Radix.pack q (fun i => a (i,false)) := by
  obtain ⟨hl,hu,_,hh⟩ := size_bounds hd hsize
  have hsp : Spans (Gap.factors β a).coeff q d := by
    refine Hasse.augmented_span β a k q d (2*d*(d+2)+3) hq (by omega) hu
      hinj hβ ?_ ?_ ha htot hgap
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      nlinarith
    · nlinarith
  have hp : (Gap.factors β a).natDegree + 1 < q * d := by
    rw [Gap.factors_degree hβ, Nat.mul_comm q d]
    have := support_bound htotal
    omega
  simp only [readPack, decode_correct _ hd hl hp hsp, Gap.factors_multiplicity β hinj hβ a]

/-- Undo an integer offset and the additive mask in the exponent group. -/
theorem undo_offsets {N x c r a : ℕ} [NeZero N] (ha : a + r ≡ x + c [MOD N]) :
    ((a + r : ℕ) : ZMod N) - (c : ZMod N) = x := by
  rw [(ZMod.natCast_eq_natCast_iff _ _ N).mpr ha, Nat.cast_add, add_sub_cancel_right]

end BinaryLog.Pipeline
