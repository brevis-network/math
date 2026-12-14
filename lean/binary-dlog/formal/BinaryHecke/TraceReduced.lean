import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Localization.Integral

/-!
# Separation by characteristic-zero characters

A finite, torsion-free, reduced algebra over a domain embeds in the
product of its characters with values in an algebraically closed
extension. Each minimal prime avoids all nonzero base scalars, so its
fraction field embeds in the given coefficient field. This provides the
separation hypothesis in the generic product construction.
-/

namespace BinaryHecke.TraceLift

variable {R T S : Type*} [CommRing R] [IsDomain R] [CommRing T] [Algebra R T]
  [Module.IsTorsionFree R T] [Field S] [Algebra R S] [Module.IsTorsionFree R S]
  [IsAlgClosed S]

theorem minimalPrime_injective (R : Type*) [CommRing R] [IsDomain R] [Algebra R T]
    [Module.IsTorsionFree R T] {P : Ideal T} (hP : P ∈ minimalPrimes T) :
    Function.Injective (algebraMap R (T ⧸ P)) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  have hmem : algebraMap R T r ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp
    (((Ideal.Quotient.mkₐ R P).commutes r).trans hr)
  by_contra hn
  apply notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hmem hP
  rw [mem_nonZeroDivisors_iff]
  have h (x : T) (hx : algebraMap R T r * x = 0) : x = 0 :=
    (smul_eq_zero.mp (by rw [Algebra.smul_def]; exact hx : r • x = 0)).resolve_left hn
  exact ⟨h,fun x hx => h x ((mul_comm _ _).trans hx)⟩

theorem exists_injective_character (R T S : Type*) [CommRing R] [IsDomain R] [CommRing T]
    [IsDomain T] [Algebra R T] [Module.IsTorsionFree R T] [Module.Finite R T]
    [Field S] [IsAlgClosed S] [Algebra R S] [Module.IsTorsionFree R S] :
    ∃ χ : T →ₐ[R] S, Function.Injective χ := by
  have hinj := IsFractionRing.injective T (FractionRing T)
  have : Module.IsTorsionFree R (FractionRing T) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective,IsScalarTower.algebraMap_eq R T]
    exact hinj.comp (FaithfulSMul.algebraMap_injective R T)
  have : Algebra.IsAlgebraic R (FractionRing T) :=
    (IsFractionRing.isAlgebraic_iff' R T _).mp (Algebra.IsAlgebraic.of_finite R T)
  let φ : FractionRing T →ₐ[R] S := IsAlgClosed.lift
  exact ⟨φ.comp ((Algebra.ofId T (FractionRing T)).restrictScalars R),φ.injective.comp hinj⟩

/-- Joint injectivity of all scalar characters into the chosen
algebraically closed field. No choice of common eigenbasis is required. -/
theorem separate_of_reduced (R T S : Type*) [CommRing R] [IsDomain R] [CommRing T]
    [Algebra R T] [Module.IsTorsionFree R T] [Module.Finite R T] [IsReduced T]
    [Field S] [IsAlgClosed S] [Algebra R S] [Module.IsTorsionFree R S] :
    ∀ a b : T, (∀ χ : T →ₐ[R] S, χ a = χ b) → a = b := by
  intro a b h
  have hi : a-b ∈ sInf (⊥ : Ideal T).minimalPrimes := by
    rw [Ideal.mem_sInf]
    intro P hP
    have : P.IsPrime := hP.isPrime
    have : Module.IsTorsionFree R (T ⧸ P) :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr (minimalPrime_injective R hP)
    obtain ⟨φ,hφ⟩ := exists_injective_character R (T ⧸ P) S
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (hφ (h (φ.comp (Ideal.Quotient.mkₐ R P))))
  rw [Ideal.sInf_minimalPrimes] at hi
  obtain ⟨n,hn⟩ := hi
  exact sub_eq_zero.mp (IsReduced.eq_zero _ ⟨n,Ideal.mem_bot.mp hn⟩)

end BinaryHecke.TraceLift
