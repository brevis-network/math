import DLog.Polyspace.ContinuousSolver
import DLog.Polyspace.ContinuousCost

/-!
# The continuous prefix algorithm and its weighted work

The positive transform in the mathematical solver is a dyadic rounding of
an integral over the retained cells. Theorems here connect the actual
prefix search, prime lists and rational phase data to a weighted charge
for the evaluation schedule. The charge counts the intended algorithm.
It is independent of how an integral value might be supplied in Lean.
The paper justifies the cost per step and the working-space bound.
-/

namespace DLog.PolynomialSpace

open Filter Finset ContinuousCost
open PrefixBlocks (Input Plan Task)
open DLog.Cost (naturalScale)
open DLog.ContinuousSolver (estimate Refines prime)
open DLog.PrimeTable (table table_spec searchLimit budget)
open DLog.FiniteField (radix)

noncomputable section

variable {p m : ℕ} {I : Input p m}

abbrev nbits (p : ℕ) := Nat.clog 2 p
abbrev dim (p : ℕ) := digits (nbits p)

/-- The prime list in the prime-field solver fits inside the same cap
as the one used in the all-field work analysis. -/
theorem table_limit (p : ℕ) (h : 2 ≤ nbits p) :
    searchLimit (budget p (dim p)) ≤ limit (nbits p) := by
  obtain ⟨hd,hu⟩ := Cost.dimension_bounds h 3
  have hh := PrimeTable.searchLimit_le p (dim p) hd hu
  have he : FiniteField.height (nbits p) (dim p) (FiniteField.radix p (dim p)) =
      1 + 2 * nbits p + nbits p * exponent (nbits p) := rfl
  refine hh.trans ?_
  change 140 * (nbits p + 1) *
    FiniteField.height (nbits p) (dim p) (FiniteField.radix p (dim p)) ≤ _
  rw [he, limit]
  let n := nbits p
  let E := exponent n
  have hpow : 280 ≤ (n+1)^8 := (show 280 ≤ (3:ℕ)^8 by decide).trans
    (Nat.pow_le_pow_left (show 3 ≤ n + 1 by omega) 8)
  calc
    _ ≤ 280 * (E + 1) * (n+1)^2 := by
      change 140 * (n+1) * (1+2*n+n*E) ≤ _
      nlinarith [Nat.zero_le (140*n^2*E), Nat.zero_le (n*E)]
    _ ≤ (n+1)^8 * (E+1) * (n+1)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
    _ = _ := by change _ = (E+1)*(n+1)^10; ring

/-- For prime fields the schedule requires no input certificates. -/
def primeSchedule (g h : (ZMod p)ˣ) : Schedule (nbits p) where
  selected _ := (table g h (dim p)).toFinset
  phase _ r t :=
    let w := Auxiliary.generator r
    let B := FiniteField.radix p (dim p)
    ⟨Auxiliary.reducedA g (dim p) B w t, Auxiliary.reducedC h (dim p) B w t⟩

theorem prime_list [Fact p.Prime] (g h : (ZMod p)ˣ) (hn : 2 ≤ nbits p) (U : ℕ) :
    primes (primeSchedule g h) U = (table g h (dim p)).toFinset := by
  apply primes_eq
  intro r hr
  have hmem : r ∈ table g h (dim p) := List.mem_toFinset.mp hr
  obtain ⟨hprime,_,_,_,hbound⟩ := (table_spec g h (dim p)).2.2 r hmem
  exact ⟨hprime.pos, hbound.trans (table_limit p hn)⟩

theorem prime_request (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin (dim p) × Fin (dim p)) (t : ℕ) :
    let T := ContinuousSolver.request g h U r k t
    let y := (primeSchedule g h).phase U r t
    T.b = bits (nbits p) r ∧ T.A = y.matrix ∧ T.c = y.linear ∧ T.B = ContinuousCost.radix (nbits p) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Count used by the prime-field bisection for a positive-transform routine. -/
def prefixCount (g h : (ZMod p)ˣ) (f : Task (dim p) → ℚ × ℚ) : ℕ → ℕ :=
  let T := fun U r k t => f (ContinuousSolver.request g h U r k t)
  let F := RationalInput.transform (Exponentials.negativeRoot p)
  PrimeStream.count g h (dim p) (RationalInput.residues p F T)

theorem search_prefix (g h : (ZMod p)ˣ) (f : Task (dim p) → ℚ × ℚ) :
    ContinuousSolver.search g h (dim p) f = FiniteField.solve p (prefixCount g h f) := rfl

/-- The charge uses the bisection log of this solver. -/
def primeWork (g h : (ZMod p)ˣ) (A a : ℕ) (f : Task (dim p) → ℚ × ℚ) :=
  work p A a (prefixCount g h f) (primeSchedule g h)

/-- Uniform correctness and the weighted upper bound for every prime
field estimator meeting the specified continuous integral error. -/
theorem prime_refinement (A a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (f : Task (dim p) → ℚ × ℚ),
      Refines f →
      (match ContinuousSolver.search g h (dim p) f with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
      (∀ U, primes (primeSchedule g h) U = (table g h (dim p)).toFinset) ∧
      (primeWork g h A a f : ℝ) ≤
        Real.exp ((2 * Real.sqrt 6 + ε) * naturalScale p) := by
  filter_upwards [Cost.bit_length_tendsto.eventually_ge_atTop 2,
    ContinuousCost.main A a hε] with p hn hQ
  intro hp g h f hf
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hl,hu⟩ := Cost.dimension_bounds hn 3
  exact ⟨ContinuousSolver.search_correct g h hl hu hf, prime_list g h hn, hQ _ _⟩

/-- The prime-field specification and its charge need no external
certificates and no hypothesis on a supplied estimator. -/
theorem prime_main (A a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g h : (ZMod p)ˣ,
      (match prime g h with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
      (∀ U, primes (primeSchedule g h) U = (table g h (dim p)).toFinset) ∧
      (primeWork g h A a estimate : ℝ) ≤
        Real.exp ((2 * Real.sqrt 6 + ε) * naturalScale p) := by
  filter_upwards [prime_refinement A a hε] with p hQ
  intro hp g h
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨ContinuousSolver.prime_correct g h,
    (hQ hp g h estimate ContinuousSolver.estimate_refines).2⟩

/-- The schedule assigns the full proven budget to every local task.
No free scalar cost function remains in this statement. -/
def units (A : ℕ) (hd : I.d = digits (lengthBits p m)) :
    ℕ → Task I.d → ℕ :=
  fun r T => taskBudget A hd r T

/-- The extension theorem. The block plan packages local data including
the shifted polynomial, roots and reduced-basis certificates. Its
construction and the cost of bit operations are mathematical proofs
in the paper. This theorem discharges the estimate for the dyadically
rounded retained integral, and uses the same plan for the charge. -/
theorem main (A a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ (p m : ℕ) [Fact p.Prime], p ^ m = Q →
      ∀ (I : Input p m) (P : Plan I) (hd : I.d = digits (lengthBits p m)),
      I.Fits → P.Usable → (∀ r ∈ P.primes, r ≤ limit (lengthBits p m)) →
        I.Correct (PrefixBlocks.solve P estimate) ∧
        (∀ U, primes (ofPlan P hd) U = P.primes.toFinset) ∧
        (planWork P a (units (I := I) A hd) estimate : ℝ) ≤
            Real.exp ((2 * Real.sqrt 6 + ε) * naturalScale Q) := by
  filter_upwards [plan_main A a hε] with Q hQ
  intro p m hp he I P hd fit hu hc
  obtain ⟨h₁,h₂,h₃⟩ := hQ p m he I P hd fit hu hc estimate
    (ContinuousSolver.refines_close ContinuousSolver.estimate_refines)
  exact ⟨h₁,h₂,h₃ (units (I := I) A hd) (fun _ _ _ _ => le_rfl)⟩

end
end DLog.PolynomialSpace
