import BinaryCM.PolyComp
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Uniqueness of normalized pairs from their projective values on any infinite set. -/

noncomputable section
namespace BinaryCM.Pair

open Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K] {F G : Pair K} {n : ℕ} {h k : K}

theorem Good.isCoprime (hF : F.Good n h) (fF : F.Free n) : IsCoprime F.p F.d := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
  intro x
  have hv := fF (x, 1) (by simp)
  rw [hF.ev_one, Ne, Prod.mk_eq_zero] at hv
  exact not_and_or.mp hv

/-- No denominators need be inverted at the comparison points. -/
theorem Good.eq_of_infinite (hF : F.Good n h) (hG : G.Good n k)
    (fF : F.Free n) (fG : G.Free n)
    (heq : Set.Infinite {x : K | (F.ev n (x, 1)).1 * (G.ev n (x, 1)).2 =
      (G.ev n (x, 1)).1 * (F.ev n (x, 1)).2}) : F = G := by
  have he : F.p * G.d = G.p * F.d := by
    apply Polynomial.eq_of_infinite_eval_eq
    simpa only [hF.ev_one, hG.ev_one, eval_mul] using heq
  have hp : F.p = G.p := by
    apply eq_of_monic_of_associated hF.1 hG.1
    apply associated_of_dvd_dvd
    · apply (hF.isCoprime fF).dvd_of_dvd_mul_right
      rw [← he]
      exact dvd_mul_right _ _
    · apply (hG.isCoprime fG).dvd_of_dvd_mul_right
      rw [he]
      exact dvd_mul_right _ _
  rw [hp] at he
  have hd : G.d = F.d := mul_left_cancel₀ hG.1.ne_zero he
  exact congrArg₂ Pair.mk hp hd.symm

end BinaryCM.Pair
