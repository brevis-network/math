import BinaryKummer.MatrixBasic
import Mathlib.Algebra.CharP.Two

/-! # Polar coordinates of the quadratic field and multiplicative log data -/

namespace BinaryKummer

variable {F K U L R : Type*} [Field F] [Field K] [CommGroup U] [Field L] [CommRing R] {q : ℕ}

/-- The three sizes needed to identify every nonzero element with its
unique radial and norm-one parts. -/
structure Polar [Fintype F] [Fintype K] [Fintype U] (_A : Circle F K U q) : Prop where
  f_card : Fintype.card F = q
  k_card : Fintype.card K = q ^ 2
  u_card : Fintype.card U = q + 1

/-- Logarithms on the large field, restricted to a cofactor on which the
constants vanish. No value of the log at zero is used. -/
structure LogData (A : Circle F K U q) (c : Fˣ) (χ : F →*₀ R) (ε : R)
    (f : K →+* L) (θ : L) (log : L → R) : Prop where
  θq : θ ^ q = (f (A.e c.val))^2 * θ
  out : ∀ x : K, θ + f x ≠ 0
  add : ∀ x y : L, x ≠ 0 → y ≠ 0 → log (x*y) = log x + log y
  trivial : ∀ x : K, x ≠ 0 → log (f x) = 0
  scale : ∀ (t : Fˣ) (v : U), log (θ + f (A.e t.val * A.u v)) =
    χ t.val * log (θ + f (A.u v))
  inv : ∀ v : U, log (θ + f (A.u v⁻¹)) = ε * log (θ + f (A.u v))


namespace Polar

variable [Fintype F] [Fintype K] [Fintype U] {A : Circle F K U q}

omit [Fintype F] [Fintype K] [Fintype U] in
theorem unz (A : Circle F K U q) (v : U) : A.u v ≠ 0 := by
  have h := congrArg A.u (mul_inv_cancel v)
  rw [map_mul, map_one] at h
  exact left_ne_zero_of_mul_eq_one h

omit [Fintype F] [Fintype K] [Fintype U] in
theorem unit_nz (A : Circle F K U q) (b : Fˣ) : A.e b.val ≠ 0 :=
  (map_ne_zero A.e).mpr b.ne_zero

theorem unit_conj (H : Polar A) (b : F) : (A.e b)^q = A.e b := by
  rw [← map_pow, show b ^ q = b by rw [← H.f_card, FiniteField.pow_card]]

omit [Fintype F] [Fintype K] [Fintype U] in
theorem unorm (A : Circle F K U q) (v : U) : A.u v ^ (q+1) = 1 := by
  rw [pow_succ, A.conj, ← map_mul, inv_mul_cancel, map_one]

theorem radial_norm (H : Polar A) (b : F) (v : U) :
    (A.e b * A.u v) ^ (q+1) = (A.e b)^2 := by
  rw [mul_pow, unorm, mul_one, pow_succ, H.unit_conj, sq]

variable [CharP K 2]

theorem radial_injective (H : Polar A) :
    Function.Injective (fun w : Fˣ × U => A.e w.1.val * A.u w.2) := by
  rintro ⟨b,v⟩ ⟨t,i⟩ h
  change A.e b.val * A.u v = A.e t.val * A.u i at h
  have hn := congrArg (· ^ (q+1)) h
  rw [H.radial_norm, H.radial_norm] at hn
  have he : A.e b.val = A.e t.val := frobenius_inj K 2 hn
  have hb : b = t := Units.ext (A.e.injective he)
  subst t
  have hv := A.inj (mul_left_cancel₀ (unit_nz A b) h)
  rw [hv]

variable [DecidableEq F] [DecidableEq K]

/-- Polar coordinates biject the product with the group of units in the
quadratic field. The norm recovers the square of the radial factor. -/
noncomputable def param (H : Polar A) : (Fˣ × U) ≃ Kˣ :=
  Equiv.ofBijective (fun w => Units.mk0 (A.e w.1.val * A.u w.2)
    (mul_ne_zero (unit_nz A w.1) (unz A w.2))) (by
      rw [Fintype.bijective_iff_injective_and_card]
      constructor
      · intro w z he
        exact H.radial_injective (congrArg Units.val he)
      · rw [Fintype.card_prod, Fintype.card_units, Fintype.card_units, H.f_card, H.k_card,
          H.u_card, Nat.sub_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, sq]
        omega)

@[simp] theorem param_val (H : Polar A) (x : Fˣ × U) :
    (H.param x : K) = A.e x.1.val * A.u x.2 := rfl

end Polar

end BinaryKummer

namespace BinaryKummer.LogData

variable {F K U L R I : Type*} [Field F] [Field K] [CommGroup U] [Field L] [CommRing R]
  {q : ℕ} {A : Circle F K U q} {c : Fˣ} {χ : F →*₀ R} {ε : R}
  {f : K →+* L} {θ : L} {log : L → R}

theorem log_prod (D : LogData A c χ ε f θ log) (s : Finset I) (g : I → L)
    (h : ∀ i ∈ s, g i ≠ 0) :
    log (∏ i ∈ s, g i) = ∑ i ∈ s, log (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    simpa only [map_one] using D.trivial 1 one_ne_zero
  | @insert i s hn ih =>
    have hs : ∀ j ∈ s, g j ≠ 0 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hn, Finset.sum_insert hn,
      D.add _ _ (h i (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr hs), ih hs]

end BinaryKummer.LogData
