import DLog.Solver

/-!
# Independence of the discrete logarithm from lattice reduction choices

Each `Canonical.Selector` supplies size-reduced projected-shortest bases
for nonsingular matrices. We run the rational box calculation and the
prefix search with an arbitrary such selector. The default choice agrees
definitionally with `Solver.solve`, and all selectors return the same answer.

The assertion concerns the output. The intermediate bases, approximations
and numbers of visited nodes may differ. The selector is a mathematical
function and no running-time hypothesis is imposed on it here.
-/

namespace DLog.SelectorAudit

open Finset DLog.DigitBoxes DLog.FiniteField DLog.Auxiliary DLog.DigitPhase
open DLog.PrimeTable DLog.LatticeRecovery

noncomputable section

variable {p d r U : ℕ}

/-- Realize the lattice split using the supplied local reduction procedure. -/
def frames (S : Canonical.Selector) (b J : ℕ)
    (L : Fin (d+d) → ℕ) (hL : ∀ i, 0 < L i) (A : Matrix (Fin d) (Fin d) ℝ)
    (p : Precision.Active b J L) : Precision.Frame.{0} A (Box.width L p.val) :=
  Precision.frameOfTrace finSumFinEquiv.symm (Canonical.realizeWith S _ (by
    rw [Matrix.det_submatrix_equiv_self]
    exact (WindowTheta.basis_det_pos A (Box.width_pos L hL p.val)).ne'))

/-- Evaluate one frequency using the exact rational input of each scalar. -/
def frequency (S : Canonical.Selector) (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t : ℕ) : ℂ :=
  let B := radix p d
  let b := bits p r
  let L := lengths B U (p - 1) k
  let z := corner B U (p - 1) k
  if hL : ∀ i, 0 < L i then
    RationalFrame.output b (stop b) z L
      (reducedA g d B (generator r) t) (reducedC h d B (generator r) t)
      (frames S b (stop b) L hL (realA g d r t))
  else 0

theorem frequency_correct (S : Canonical.Selector) [Fact r.Prime] (g h : (ZMod p)ˣ)
    (hp : 3 ≤ p) (hd : 0 < d) (hd' : d ≤ Nat.clog 2 p) (hr : 3 ≤ r) (hU : U < p)
    {k : Fin d × Fin d} (hk : k ∈ Recover.indices p d U) (t : ℕ) :
    ‖frequency S g h U r k t - Pipeline.rationalBox g h U r k t‖ ≤ Recover.tolerance p r := by
  rw [Recover.indices_eq] at hk
  have hb : 4 ≤ bits p r := Nat.add_le_add (big_enough hp) (big_enough hr)
  have hD : d+d ≤ 2 * bits p r := by unfold bits; omega
  have hB : 0 < radix p d := by unfold radix; positivity
  obtain ⟨hJ, hcut⟩ := stop_spec hb
  have hs := length_bounds hB hk
  have hL : ∀ i, 0 < lengths (radix p d) U (p - 1) k i := fun i => (hs i).1
  simp only [frequency, dif_pos hL]
  rw [rationalBox_eq, Recover.tolerance, ← one_div, ← one_div_pow]
  exact (RationalFrame.error_lt (A := reducedA g d (radix p d) (generator r) t)
    hb (by omega : 2 ≤ d+d)
    hD hJ hcut hB (radix_le p r hd) (radix_budget r hd hd') hL (fun i => (hs i).2)
    (volume_bound hd hU r k hk) (realA_bound g h d t)
    (corner (radix p d) U (p-1) k) (reducedC h d (radix p d) (generator r) t)
    (frames S _ _ _ hL (realA g d r t))).le

/-- Use the same negative transform, auxiliary primes and search as the solver. -/
def search (S : Canonical.Selector) (g h : (ZMod p)ˣ) (d : ℕ) :=
  Pipeline.solve g h d (Pipeline.transform (Solver.root p)) (frequency S g h)

theorem search_correct (S : Canonical.Selector) [Fact p.Prime] (g h : (ZMod p)ˣ)
    (hp : 3 ≤ p) (hd : 0 < d) (hd' : d ≤ Nat.clog 2 p) :
    match search S g h d with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  apply Pipeline.solve_rational_correct g h hd
  · exact fun r _ t _ s _ => Exponentials.negativeRoot_error p r t s
  · intro U hU r hr k hk t _
    obtain ⟨hprime, hodd, _⟩ := (table_spec g h d).2.2 r hr
    have : Fact r.Prime := ⟨hprime⟩
    have h₁ := hprime.two_le
    obtain ⟨a, ha⟩ := hodd
    exact frequency_correct S g h hp hd hd' (by omega) hU hk t

/-- Specialize to the balanced digit count, with a direct answer at two. -/
def solve (S : Canonical.Selector) (g h : (ZMod p)ˣ) : Option ℕ :=
  if p = 2 then some 0 else search S g h (Cost.dimension (Nat.clog 2 p) 5)

/-- Correctness and uniqueness identify the output for every admissible selector. -/
theorem independent (S : Canonical.Selector) [Fact p.Prime] (g h : (ZMod p)ˣ) :
    solve S g h = Solver.solve g h := by
  by_cases he : p = 2
  · simp [solve, Solver.solve, he]
  have hp : 3 ≤ p := by have := (Fact.out (p := p.Prime)).two_le; omega
  obtain ⟨hd, hd'⟩ := Cost.dimension_bounds (big_enough hp) 5
  have ha := search_correct S g h hp hd hd'
  have hb := Solver.solve_correct g h
  rw [solve, if_neg he]
  cases ea : search S g h (Cost.dimension (Nat.clog 2 p) 5) <;>
    cases eb : Solver.solve g h <;> rw [ea] at ha <;> rw [eb] at hb
  · exact (ha (hb.1 ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _)).elim
  · exact (hb (ha.1 ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _)).elim
  · exact congrArg some (ha.unique hb)

/-- With the default selector the two definitions agree by reduction. -/
theorem standard_def (g h : (ZMod p)ˣ) :
    solve (Canonical.select HKZ.exists_reduction) g h = Solver.solve g h := rfl

/-- Two admissible selectors give identical membership and least-exponent answers. -/
theorem across_selectors (S T : Canonical.Selector) [Fact p.Prime] (g h : (ZMod p)ˣ) :
    solve S g h = solve T g h := (independent S g h).trans (independent T g h).symm

end
end DLog.SelectorAudit
