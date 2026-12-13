import DLog.Budget
import DLog.Solver
import DLog.ExactBall

/-!
# Weighted operation count of the mathematical solver

The count follows the selected prime table, the actual prefix queries,
the nonempty digit boxes, the frequencies, the sparse expansion and
each selected frame. It charges every node of the full sphere search.
It uses a polynomial allowance per ordinary operation and the stated
dimension-dependent allowance for each HKZ call. These allowances, not
a Turing-machine implementation, are what is counted by this module.
-/

namespace DLog.Work

open Finset DLog.FiniteField DLog.PrimeTable DLog.DigitBoxes DLog.DigitPhase
open DLog.LatticeRecovery DLog.Budget

noncomputable section

variable {p n d r U : ℕ}

theorem radius_eq (n d r : ℕ) :
    Budget.radius n d r = Precision.radius (bitSize n r) (d+d) := by
  rw [Budget.radius, precision, two_mul]
  rfl

/-- Charge a setup, the actual reduction calls, and the sphere tree.
In dimension D = 2d the allowance for reduction is C^D D^(D/2),
sharper than the coarse D^D used in Budget.productUnits. -/
def productCharge {A : Matrix (Fin d) (Fin d) ℝ} {W : Fin (d+d) → ℝ}
    (n r C : ℕ) (H : Precision.Frame A W) (c : Fin d → ℝ) (a : Fin (d+d) → ℝ) :=
  let s := (H.right ++ Enumeration.dual H.left).reverse
  let choices := ExactBall.choices (H.center c a) s (Budget.radius n d r)
  1 + H.steps * (C^(2*d) * (2*d)^d) + Enumeration.visits choices s []

theorem productCharge_le {A : Matrix (Fin d) (Fin d) ℝ} {W : Fin (d+d) → ℝ}
    (n r C : ℕ) (H : Precision.Frame A W) (c : Fin d → ℝ) (a : Fin (d+d) → ℝ)
    (hd : 0 < d) :
    productCharge n r C H c a ≤ productUnits n d r C := by
  have hdim : (H.reduction.input H.input).length = 2*d := by rw [H.dim, two_mul]
  have hball := ExactBall.inBall (H.center c a) H.run.order.2 (Budget.radius n d r)
  obtain ⟨h₁, h₂⟩ := run_bounds H.run hd hdim hball
  have hm : (2*d)^d ≤ (2*d)^(2*d) := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul h₁
    (Nat.mul_le_mul_left _ hm)) _) h₂

/-- Use exactly the components selected by the dyadic box evaluator. -/
def frequencyCharge (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t C : ℕ) :=
  let L := lengths (radix p d) U (p-1) k
  let z := corner (radix p d) U (p-1) k
  let b := Auxiliary.bits p r
  if hL : ∀ i, 0 < L i then
    let frames := Precision.oracleFrames HKZ.exists_reduction b (stop b) L hL (realA g d r t)
    1 + ∑ i ∈ (Box.products b (stop b) L).attach,
      productCharge (Nat.clog 2 p) r C (frames i) (realC h d r t) (Box.center b z L i.val)
  else 0

theorem frequencyCharge_le (g h : (ZMod p)ˣ) (hn : 2 ≤ Nat.clog 2 p)
    (hd : 0 < d) (hr : 3 ≤ r) {k : Fin d × Fin d} (hk : k ∈ Recover.indices p d U)
    (t C : ℕ) :
    frequencyCharge g h U r k t C ≤ frequencyUnits (Nat.clog 2 p) d r C := by
  let L := lengths (radix p d) U (p-1) k
  let b := Auxiliary.bits p r
  have hb : 4 ≤ b := Nat.add_le_add hn (big_enough hr)
  rw [Recover.indices_eq] at hk
  have hs := length_bounds (by unfold radix; positivity : 0 < radix p d) hk
  have hL : ∀ i, 0 < lengths (radix p d) U (p-1) k i := fun i => (hs i).1
  have hmax : ∀ i, L i ≤ 2^b := fun i => (hs i).2.trans (radix_le p r hd)
  have hcard := Box.products_card_le hb (stop b) L hmax
  simp only [frequencyCharge, dif_pos hL, frequencyUnits]
  apply Nat.add_le_add_left
  refine (sum_le_sum fun i _ => productCharge_le _ _ _ _ _ _ hd).trans ?_
  rw [sum_const, smul_eq_mul, card_attach]
  apply Nat.mul_le_mul_right
  rw [two_mul]
  exact hcard

def boxCharge (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (C : ℕ) :=
  (r-1)^2 + ∑ t ∈ range (r-1), frequencyCharge g h U r k t C

theorem boxCharge_le (g h : (ZMod p)ˣ) (hn : 2 ≤ Nat.clog 2 p)
    (hd : 0 < d) (hr : 3 ≤ r) {k : Fin d × Fin d} (hk : k ∈ Recover.indices p d U)
    (C : ℕ) :
    boxCharge g h U r k C ≤ boxUnits (Nat.clog 2 p) d r C := by
  apply Nat.add_le_add (Nat.pow_le_pow_left (Nat.sub_le r 1) _)
  refine (sum_le_sum fun t _ => frequencyCharge_le g h hn hd hr hk t C).trans ?_
  rw [sum_const, smul_eq_mul, card_range]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

def primeCharge (g h : (ZMod p)ˣ) (d U r C : ℕ) :=
  scanLimit (Nat.clog 2 p) d ^ 2 + r^2 +
    ∑ k ∈ Recover.indices p d U, boxCharge g h U r k C

theorem primeCharge_le (g h : (ZMod p)ˣ) (hn : 2 ≤ Nat.clog 2 p)
    (hd : 0 < d) (hr : 3 ≤ r) (U C : ℕ) :
    primeCharge g h d U r C ≤ primeUnits (Nat.clog 2 p) d r C := by
  apply Nat.add_le_add_left
  refine (sum_le_sum fun k hk => boxCharge_le g h hn hd hr hk C).trans ?_
  rw [sum_const, smul_eq_mul, Recover.indices_eq]
  exact Nat.mul_le_mul_right _ (card_activePairs_le _ _ _ _)

def prefixCharge (g h : (ZMod p)ˣ) (d C U : ℕ) :=
  1 + scanLimit (Nat.clog 2 p) d ^ 2 +
    ((table g h d).map fun r => primeCharge g h d U r C).sum

theorem prefixCharge_le [Fact p.Prime] (g h : (ZMod p)ˣ)
    (hn : 2 ≤ Nat.clog 2 p) (hd : 0 < d) (C U : ℕ) :
    prefixCharge g h d C U ≤ prefixUnits (Nat.clog 2 p) d C (table g h d) := by
  apply Nat.add_le_add_left
  apply List.sum_le_sum
  intro r hr
  obtain ⟨hprime, hodd, _⟩ := (table_spec g h d).2.2 r hr
  have h₁ := hprime.two_le
  obtain ⟨a, ha⟩ := hodd
  exact primeCharge_le g h hn hd (by omega) U C

def logSearch (g h : (ZMod p)ˣ) (d : ℕ) :=
  solveLog p (Recover.count p (table g h d) (Recover.boxResidue p
    (Pipeline.transform (Solver.root p)) (Solver.frequency g h (d := d))))

theorem logSearch_spec (g h : (ZMod p)ˣ) (d : ℕ) :
    (logSearch g h d).1.length ≤ Nat.clog 2 p + 1 ∧
      (logSearch g h d).2 = Solver.search g h d := solveLog_spec _ _

def charge (g h : (ZMod p)ˣ) (d a C : ℕ) :=
  ((logSearch g h d).1.map (prefixCharge g h d C)).sum * (Nat.clog 2 p)^a

theorem charge_le [Fact p.Prime] (g h : (ZMod p)ˣ)
    (hn : 2 ≤ Nat.clog 2 p) (hd : 0 < d) (a C : ℕ) :
    charge g h d a C ≤ tableTotal g h d a C := by
  let u := prefixUnits (Nat.clog 2 p) d C (table g h d)
  have hsum := List.sum_le_card_nsmul ((logSearch g h d).1.map (prefixCharge g h d C)) u
    (by
      intro x hx
      obtain ⟨U, _, rfl⟩ := List.mem_map.mp hx
      exact prefixCharge_le g h hn hd C U)
  rw [List.length_map, smul_eq_mul] at hsum
  exact Nat.mul_le_mul_right _ (hsum.trans
    (Nat.mul_le_mul_right u (logSearch_spec g h d).1))

/-- For the same search, correctness and an unconditional bound on its
weighted operation count. The interpretation of the weights as upper
bounds on machine costs is external to this formal statement. -/
theorem correct_and_bounded [Fact p.Prime] (g h : (ZMod p)ˣ) (hp : 3 ≤ p) (a C : ℕ) :
    let n := Nat.clog 2 p
    let d := Cost.dimension n 5
    ((match Solver.solve g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
      charge g h d a C ≤ 2 ^ ((9 * 3 + 3 * K a C) * Cost.scale n)) := by
  have hn := big_enough hp
  refine ⟨Solver.solve_correct g h, ?_⟩
  exact (charge_le g h hn (Cost.dimension_bounds hn 5).1 a C).trans
    (balanced_tableTotal_le g h hn (by decide) (by decide) a C)

open Filter

/-- Conversion of the same weighted count to the natural logarithm scale.
The constant here is intentionally coarse. The sharper coefficients
in the paper require further bounds on the sparse count and HKZ costs. -/
theorem correct_and_rate (a C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g h : (ZMod p)ˣ,
      let d := Cost.dimension (Nat.clog 2 p) 5
      ((match Solver.solve g h with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
       (charge g h d a C : ℝ) ≤
         Real.exp ((exponentFactor a C + ε) * Cost.naturalScale p)) := by
  filter_upwards [eventually_ge_atTop 3,
    tableTotal_eventually (c := 5) (by decide) (by decide) a C hε] with p h₁ h₂
  intro hp g h
  have : Fact p.Prime := ⟨hp⟩
  have hn := big_enough h₁
  exact ⟨Solver.solve_correct g h,
    (Nat.cast_le.mpr (charge_le g h hn (Cost.dimension_bounds hn 5).1 a C)).trans (h₂ hp g h)⟩

end
end DLog.Work
