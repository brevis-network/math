import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.RingTheory.Localization.Cardinality

/-!
# Algebraic embedding of the coefficient ring into the complex numbers

Only algebraic identities are transported through this embedding.
There is no continuity assertion. The purpose is to test the absence
of nilpotents using a definite Hermitian pairing in characteristic zero.
-/

namespace BinaryHecke.TraceLift

open Cardinal

/-- An algebraic embedding exists for any characteristic-zero domain
of cardinality at most that of the continuum. -/
theorem complex_embedding (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    (hR : #R ≤ 𝔠) : ∃ f : R →+* ℂ, Function.Injective f := by
  let F := FractionRing (MvPolynomial ℂ R)
  let K := AlgebraicClosure F
  have hF : #F = 𝔠 := by
    rw [show F = FractionRing (MvPolynomial ℂ R) from rfl,FractionRing.cardinalMk,
      MvPolynomial.cardinalMk_eq_max,mk_complex,max_eq_right hR,max_eq_left aleph0_le_continuum]
  have hK : #K = 𝔠 := by
    apply le_antisymm
    · exact (Algebra.IsAlgebraic.cardinalMk_le_max F K).trans
        (max_le hF.le aleph0_le_continuum)
    · exact hF.ge.trans (mk_le_of_injective (algebraMap F K).injective)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (show ℵ₀ < #K by rw [hK]; exact aleph0_lt_continuum)
    (Cardinal.eq.mp (hK.trans mk_complex.symm))
  let ι : R →+* F := (algebraMap (MvPolynomial ℂ R) F).comp MvPolynomial.C
  have hi : Function.Injective ι := (IsFractionRing.injective (MvPolynomial ℂ R) F).comp (MvPolynomial.C_injective ℂ R)
  exact ⟨e.toRingHom.comp ((algebraMap F K).comp ι),
    e.injective.comp ((algebraMap F K).injective.comp hi)⟩

theorem padic_cardinal (p : ℕ) [Fact p.Prime] : #(ℤ_[p]) ≤ 𝔠 := by
  let f : ℤ_[p] → ℕ → ℕ := fun x n => (PadicInt.toZModPow n x).val
  have hf : Function.Injective f := by
    intro x y h
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    exact ZMod.val_injective _ (congrFun h n)
  have h := mk_le_of_injective hf
  rwa [← power_def,mk_nat,aleph0_power_aleph0] at h

theorem padic_embedding (p : ℕ) [Fact p.Prime] :
    ∃ f : ℤ_[p] →+* ℂ, Function.Injective f :=
  complex_embedding _ (padic_cardinal p)

end BinaryHecke.TraceLift
