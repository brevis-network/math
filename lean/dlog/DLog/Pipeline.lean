import DLog.RecoverFourier
import DLog.PrimeTable

/-!
# Discrete logarithms from approximate rational-phase box sums

The auxiliary primes, the generators, the nonempty boxes and all integer
precision parameters are specified by the input. The two analytic estimates
below are the remaining hypotheses. This is a mathematical specification of
the computation with complex approximations, without a machine cost model.
-/

namespace DLog.Pipeline

open Finset DLog.Auxiliary DLog.DigitBoxes DLog.FiniteField DLog.Fourier
  DLog.PrimeTable DLog.Recover

variable {p d : ℕ}

/-- Select the auxiliary primes and use one rounded average per nonempty box. -/
noncomputable def solve (g h : (ZMod p)ˣ) (d : ℕ) (F : ℕ → ℕ → ℂ)
    (T : ℕ → ℕ → Fin d × Fin d → ℕ → ℂ) : Option ℕ :=
  Recover.solve p (table g h d) (boxResidue p F T)

variable (g h : (ZMod p)ˣ) {F : ℕ → ℕ → ℂ} {T : ℕ → ℕ → Fin d × Fin d → ℕ → ℂ}

/-- Accuracy of the two factors suffices for the complete discrete logarithm
search, including the case of a target outside the generated subgroup. -/
theorem solve_correct [Fact p.Prime] (hd : 0 < d)
    (hF : ∀ r ∈ table g h d, ∀ t ∈ range (r - 1),
      ‖F r t - factorF (generator r) t‖ ≤ tolerance p r)
    (hT : ∀ U < p, ∀ r ∈ table g h d, ∀ k ∈ indices p d U, ∀ t ∈ range (r - 1),
      ‖T U r k t - boxFactor g h U r k t‖ ≤ tolerance p r) :
    match solve g h d F T with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  obtain ⟨hord, hsize, hgood⟩ := table_spec g h d
  exact solve_from_boxes g h hd hord.nodup (fun r hr => (hgood r hr).1) hsize.ge
    (fun r hr => (hgood r hr).2.2.2.1) hF hT

/-- Form the negative transform from approximations to the unit roots. -/
noncomputable def transform (E : ℕ → ℕ → ℕ → ℂ) (r t : ℕ) : ℂ :=
  ∑ s ∈ range (r - 1), (weight (generator r) s : ℂ) * E r t s

/-- Exact comparison sum using the reduced rational matrix and linear term. -/
noncomputable def rationalBox (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t : ℕ) : ℂ :=
  ∑ z ∈ pairBox (radix p d) U (p - 1) k, Complex.exp (2 * Real.pi * Complex.I *
    (rationalPhase g h d (radix p d) (generator r) t (extend z.1) (extend z.2) : ℂ))

/-- It suffices to approximate the individual negative unit roots to
`2^(-24b)` and the positive rational-phase sums to `2^(-20b)`. -/
theorem solve_rational_correct [Fact p.Prime] (hd : 0 < d) {E : ℕ → ℕ → ℕ → ℂ}
    (hE : ∀ r ∈ table g h d, ∀ t ∈ range (r - 1), ∀ s ∈ range (r - 1),
      ‖E r t s - term (r - 1) 0 s t‖ ≤ ((2 : ℝ) ^ (24 * bits p r))⁻¹)
    (hT : ∀ U < p, ∀ r ∈ table g h d, ∀ k ∈ indices p d U, ∀ t ∈ range (r - 1),
      ‖T U r k t - rationalBox g h U r k t‖ ≤ tolerance p r) :
    match solve g h d (transform E) T with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  have hprime : ∀ r ∈ table g h d, Nat.Prime r :=
    fun r hr => ((table_spec g h d).2.2 r hr).1
  apply solve_correct g h hd
  · intro r hr t ht
    let : Fact r.Prime := ⟨hprime r hr⟩
    exact factorF_error (generator r) (bits_bounds p r).2.2 t (hE r hr t ht)
  · intro U hU r hr k hk t ht
    let : Fact r.Prime := ⟨hprime r hr⟩
    rw [boxFactor, factorS_rationalPhase]
    exact hT U hU r hr k hk t ht

end DLog.Pipeline
