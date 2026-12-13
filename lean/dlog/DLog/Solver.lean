import DLog.LatticeRecovery
import DLog.RealizedPrecision
import DLog.RationalFrame
import DLog.HKZ
import DLog.Cost

/-!
# Correctness of the mathematical discrete-logarithm construction

The answer uses the actual digits, prime table, windows, lattice frames
and rational approximations. The local size-reduced HKZ result is selected
by classical choice. This specification has no extracted machine code.
The deterministic implementation and its bit costs are argued in the paper.
-/

namespace DLog.Solver

open Finset DLog.DigitBoxes DLog.FiniteField DLog.Auxiliary DLog.DigitPhase
open DLog.PrimeTable DLog.LatticeRecovery

noncomputable section

variable {p d r U : ℕ}

/-- Only nonempty boxes are queried during the search. -/
def frequency (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t : ℕ) : ℂ :=
  let B := radix p d
  let b := bits p r
  let L := lengths B U (p - 1) k
  let z := corner B U (p - 1) k
  if hL : ∀ i, 0 < L i then
    RationalFrame.output b (stop b) z L
      (reducedA g d B (generator r) t) (reducedC h d B (generator r) t)
      (Precision.oracleFrames HKZ.exists_reduction b (stop b) L hL (realA g d r t))
  else 0

theorem frequency_correct [Fact r.Prime] (g h : (ZMod p)ˣ) (hp : 3 ≤ p)
    (hd : 0 < d) (hd' : d ≤ Nat.clog 2 p) (hr : 3 ≤ r) (hU : U < p)
    {k : Fin d × Fin d} (hk : k ∈ Recover.indices p d U) (t : ℕ) :
    ‖frequency g h U r k t - Pipeline.rationalBox g h U r k t‖ ≤ Recover.tolerance p r := by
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
    (Precision.oracleFrames HKZ.exists_reduction _ _ _ hL (realA g d r t))).le

def root (p r t s : ℕ) : ℂ := RationalInput.value (Exponentials.negativeRoot p r t s)

def search (g h : (ZMod p)ˣ) (d : ℕ) : Option ℕ :=
  Pipeline.solve g h d (Pipeline.transform (root p)) (frequency g h)

theorem search_correct [Fact p.Prime] (g h : (ZMod p)ˣ) (hp : 3 ≤ p)
    (hd : 0 < d) (hd' : d ≤ Nat.clog 2 p) :
    match search g h d with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  apply Pipeline.solve_rational_correct g h hd
  · exact fun r _ t _ s _ => Exponentials.negativeRoot_error p r t s
  · intro U hU r hr k hk t _
    obtain ⟨hprime, hodd, _⟩ := (table_spec g h d).2.2 r hr
    have : Fact r.Prime := ⟨hprime⟩
    have h₁ := hprime.two_le
    obtain ⟨a, ha⟩ := hodd
    exact frequency_correct g h hp hd hd' (by omega) hU hk t

/-- The digit count for the discrete Gaussian version of the theorem. -/
def solve (g h : (ZMod p)ˣ) : Option ℕ :=
  if p = 2 then some 0 else search g h (Cost.dimension (Nat.clog 2 p) 5)

/-- The inputs are just a prime and two units. The successful branch is
the least exponent even when the base does not generate the whole group. -/
theorem solve_correct [Fact p.Prime] (g h : (ZMod p)ˣ) :
    match solve g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  by_cases hp : p = 2
  · subst p
    rw [solve, if_pos rfl]
    refine ⟨?_, fun _ _ => Nat.zero_le _⟩
    change g ^ 0 = h
    rw [pow_zero]
    apply Units.ext
    apply ZMod.val_injective 2
    have h₀ := (h : ZMod 2).val_lt
    have hn : (h : ZMod 2).val ≠ 0 := (ZMod.val_eq_zero _).not.mpr h.ne_zero
    rw [Units.val_one, ZMod.val_one]
    omega
  · have hp' : 3 ≤ p := by
      have := (Fact.out (p := p.Prime)).two_le
      omega
    rw [solve, if_neg hp]
    obtain ⟨hd, hd'⟩ := Cost.dimension_bounds (big_enough hp') 5
    exact search_correct g h hp' hd hd'

end
end DLog.Solver
