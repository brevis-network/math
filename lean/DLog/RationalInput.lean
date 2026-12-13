import DLog.Pipeline

/-!
# Exact arithmetic on supplied rational approximations

Frequency estimates are rational pairs, including the case of dyadic data.
All arithmetic from these inputs to the discrete logarithm is executable.
Complex numbers occur only in the interpretation of the accuracy hypotheses.
-/

namespace DLog.RationalInput

open Finset DLog.Auxiliary DLog.Fourier DLog.PrimeTable DLog.Recover

variable {p d : ℕ}

/-- The mathematical value of a rational pair. -/
noncomputable def value (z : ℚ × ℚ) : ℂ := ⟨z.1, z.2⟩

/-- Real part of the product, formed entirely in the rationals. -/
def realProduct (x y : ℚ × ℚ) : ℚ := x.1 * y.1 - x.2 * y.2

/-- Exact multiply-add, rational division and nearest-integer rounding. -/
def rounded (q : ℕ) (F T : ℕ → ℚ × ℚ) : ℤ :=
  round ((∑ t ∈ range q, realProduct (F t) (T t)) / (q : ℚ))

theorem rounded_eq (q : ℕ) (F T : ℕ → ℚ × ℚ) :
    rounded q F T = round (average q (fun t => value (F t) * value (T t))).re := by
  unfold rounded
  rw [← Rat.round_cast (α := ℝ)]
  congr 1
  simp [average, Complex.re_sum, Complex.mul_re, value, realProduct]

/-- Local residue with independent rounding in each box. -/
def residues (p : ℕ) (F : ℕ → ℕ → ℚ × ℚ)
    (T : ℕ → ℕ → Fin d × Fin d → ℕ → ℚ × ℚ) (U r : ℕ) : ℕ :=
  (∑ k ∈ indices p d U, (rounded (r - 1) (F r) (T U r k) : ZMod r)).val

def solve (g h : (ZMod p)ˣ) (d : ℕ) (F : ℕ → ℕ → ℚ × ℚ)
    (T : ℕ → ℕ → Fin d × Fin d → ℕ → ℚ × ℚ) : Option ℕ :=
  Recover.solve p (table g h d) (residues p F T)

variable (g h : (ZMod p)ˣ) {F : ℕ → ℕ → ℚ × ℚ}
  {T : ℕ → ℕ → Fin d × Fin d → ℕ → ℚ × ℚ}

/-- Exact agreement with the complex specification, for any input estimates. -/
theorem solve_eq :
    solve g h d F T = Pipeline.solve g h d (fun r t => value (F r t))
      (fun U r k t => value (T U r k t)) := by
  unfold solve Pipeline.solve
  congr 1
  funext U r
  simp only [residues, boxResidue, rounded_eq]

theorem solve_correct [Fact p.Prime] (hd : 0 < d)
    (hF : ∀ r ∈ table g h d, ∀ t ∈ range (r - 1),
      ‖value (F r t) - factorF (generator r) t‖ ≤ tolerance p r)
    (hT : ∀ U < p, ∀ r ∈ table g h d, ∀ k ∈ indices p d U, ∀ t ∈ range (r - 1),
      ‖value (T U r k t) - boxFactor g h U r k t‖ ≤ tolerance p r) :
    match solve g h d F T with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  rw [solve_eq]
  exact Pipeline.solve_correct g h hd hF hT

/-- The two coordinates of the weighted sum have integer weights. -/
def transform (E : ℕ → ℕ → ℕ → ℚ × ℚ) (r : ℕ) : ℕ → ℚ × ℚ :=
  let w := generator r
  fun t =>
    (∑ s ∈ range (r - 1), (weight w s : ℚ) * (E r t s).1,
     ∑ s ∈ range (r - 1), (weight w s : ℚ) * (E r t s).2)

theorem value_transform (E : ℕ → ℕ → ℕ → ℚ × ℚ) (r t : ℕ) :
    value (transform E r t) = Pipeline.transform (fun r t s => value (E r t s)) r t := by
  apply Complex.ext <;> simp [value, transform, Pipeline.transform, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im]

theorem solve_rational_correct [Fact p.Prime] (hd : 0 < d) {E : ℕ → ℕ → ℕ → ℚ × ℚ}
    (hE : ∀ r ∈ table g h d, ∀ t ∈ range (r - 1), ∀ s ∈ range (r - 1),
      ‖value (E r t s) - term (r - 1) 0 s t‖ ≤ ((2 : ℝ) ^ (24 * bits p r))⁻¹)
    (hT : ∀ U < p, ∀ r ∈ table g h d, ∀ k ∈ indices p d U, ∀ t ∈ range (r - 1),
      ‖value (T U r k t) - Pipeline.rationalBox g h U r k t‖ ≤ tolerance p r) :
    match solve g h d (transform E) T with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  rw [solve_eq]
  simp_rw [value_transform]
  exact Pipeline.solve_rational_correct g h hd hE hT

end DLog.RationalInput
