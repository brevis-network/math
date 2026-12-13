import DLog.Result
import DLog.Independence

/-!
# Uniform weighted bound over all admissible lattice choices

Use the local selector in both the solver and its count. A different selector
can change how many tree nodes are visited. The sharp uniform proof applies
without assuming that all choices visit the same number of nodes.
-/

namespace DLog.SelectorAudit

open Finset DLog.DigitBoxes DLog.FiniteField DLog.Auxiliary DLog.DigitPhase
open DLog.PrimeTable DLog.LatticeRecovery
open DLog.Budget DLog.Cost DLog.SharpWork Filter
open DLog.Work (productCharge)
noncomputable section

variable {p d r U n : ℕ}

def frequencyCharge (S : Canonical.Selector) (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t C : ℕ) :=
  let L := lengths (radix p d) U (p-1) k
  let z := corner (radix p d) U (p-1) k
  let b := Auxiliary.bits p r
  if hL : ∀ i, 0 < L i then
    let frames := frames S b (stop b) L hL (realA g d r t)
    1 + ∑ i ∈ (Box.products b (stop b) L).attach,
      productCharge (Nat.clog 2 p) r C (frames i) (realC h d r t) (Box.center b z L i.val)
  else 0

def boxCharge (S : Canonical.Selector) (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (C : ℕ) :=
  (r-1)^2 + ∑ t ∈ range (r-1), frequencyCharge S g h U r k t C

def primeCharge (S : Canonical.Selector) (g h : (ZMod p)ˣ) (d U r C : ℕ) :=
  scanLimit (Nat.clog 2 p) d ^ 2 + r^2 +
    ∑ k ∈ Recover.indices p d U, boxCharge S g h U r k C

def prefixCharge (S : Canonical.Selector) (g h : (ZMod p)ˣ) (d C U : ℕ) :=
  1 + scanLimit (Nat.clog 2 p) d ^ 2 +
    ((table g h d).map fun r => primeCharge S g h d U r C).sum

def logSearch (S : Canonical.Selector) (g h : (ZMod p)ˣ) (d : ℕ) :=
  solveLog p (Recover.count p (table g h d) (Recover.boxResidue p
    (Pipeline.transform (Solver.root p)) (frequency S g h (d := d))))

theorem logSearch_spec (S : Canonical.Selector) (g h : (ZMod p)ˣ) (d : ℕ) :
    (logSearch S g h d).1.length ≤ Nat.clog 2 p + 1 ∧
      (logSearch S g h d).2 = search S g h d := solveLog_spec _ _

def charge (S : Canonical.Selector) (g h : (ZMod p)ˣ) (d a C : ℕ) :=
  ((logSearch S g h d).1.map (prefixCharge S g h d C)).sum * (Nat.clog 2 p)^a

theorem frequency_le (S : Canonical.Selector) (g h : (ZMod p)ˣ) (bal : Balanced (Nat.clog 2 p) d)
    (e : Envelope (Nat.clog 2 p) d r) {k : Fin d × Fin d}
    (hk : k ∈ Recover.indices p d U) (t C : ℕ) :
    frequencyCharge S g h U r k t C ≤ (Nat.clog 2 p)^4 * core (Nat.clog 2 p) d C := by
  let n := Nat.clog 2 p
  have hn : 2 ≤ n := bal.hn
  rw [Recover.indices_eq] at hk
  have hs := length_bounds (by unfold radix; positivity : 0 < radix p d) hk
  have hL : ∀ i, 0 < lengths (radix p d) U (p-1) k i := fun i => (hs i).1
  have hp := e.products_le (lengths (radix p d) U (p-1) k) (fun i => (hs i).2)
  simp only [frequencyCharge, dif_pos hL]
  refine (Nat.add_le_add_left (sum_le_sum fun i _ => product_le bal e C _ _ _) 1).trans ?_
  rw [sum_const, smul_eq_mul, card_attach]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) 1).trans ?_
  have hpow : (2^80 * scale n^2 * Nat.clog 2 n)^(d+d) *
      (n^3 * (factor C * scale n)^d) = n^3 * core n d C := by
    rw [← two_mul, pow_mul, mul_left_comm, ← mul_pow]
    unfold core constant
    ring
  change 1 + (2^80 * scale n^2 * Nat.clog 2 n)^(d+d) *
      (n^3 * (factor C * scale n)^d) ≤ n^4 * core n d C
  rw [hpow]
  have hpos : 1 ≤ n^3 * core n d C := Nat.mul_pos (by positivity) (core_pos bal C)
  calc
    _ ≤ 2 * (n^3 * core n d C) := by omega
    _ ≤ n * (n^3 * core n d C) := Nat.mul_le_mul_right _ hn
    _ = _ := by ring

theorem box_le (S : Canonical.Selector) (g h : (ZMod p)ˣ) (bal : Balanced (Nat.clog 2 p) d)
    (e : Envelope (Nat.clog 2 p) d r) (hr : r ≤ scanLimit (Nat.clog 2 p) d)
    {k : Fin d × Fin d} (hk : k ∈ Recover.indices p d U) (C : ℕ) :
    boxCharge S g h U r k C ≤ (Nat.clog 2 p)^20 * perPrime (Nat.clog 2 p) d C := by
  let n := Nat.clog 2 p
  have hs : r-1 ≤ H n d * n^10 := (Nat.sub_le r 1).trans (hr.trans (scan_le bal.hn d))
  unfold boxCharge
  refine (Nat.add_le_add (Nat.pow_le_pow_left hs 2)
    (sum_le_sum fun t _ => frequency_le S g h bal e hk t C)).trans ?_
  rw [sum_const, smul_eq_mul, card_range]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _).trans ?_
  calc
    _ = n^20 * (H n d)^2 + n^14 * (H n d * core n d C) := by unfold n; ring
    _ ≤ n^20 * (H n d)^2 + n^20 * (H n d * core n d C) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (le_trans (by decide : 1 ≤ 2) bal.hn) (by decide))) _
    _ = _ := by unfold perPrime n; ring

theorem prime_le (S : Canonical.Selector) (g h : (ZMod p)ˣ) (bal : Balanced (Nat.clog 2 p) d)
    (e : Envelope (Nat.clog 2 p) d r) (hr : r ≤ scanLimit (Nat.clog 2 p) d)
    (U C : ℕ) :
    primeCharge S g h d U r C ≤ (Nat.clog 2 p)^23 * perPrime (Nat.clog 2 p) d C := by
  let n := Nat.clog 2 p
  let u := n^20 * perPrime n d C
  have hA : scanLimit n d ^ 2 ≤ u := square_le bal C
  have hB := (Nat.pow_le_pow_left hr 2).trans hA
  have hbox : (Recover.indices p d U).card ≤ n^2 := by
    rw [Recover.indices_eq]
    exact (card_activePairs_le ..).trans (Nat.pow_le_pow_left bal.hdn 2)
  unfold primeCharge
  refine (Nat.add_le_add (Nat.add_le_add hA hB)
    (sum_le_sum fun _ hk => box_le S g h bal e hr hk C)).trans ?_
  rw [sum_const, smul_eq_mul]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ hbox) _).trans ?_
  have hsmall : 2+n^2 ≤ n^3 := by
    have hn : 2 ≤ n := bal.hn
    have hsq := Nat.pow_le_pow_left hn 2
    have hm := Nat.mul_le_mul_right (n^2) hn
    rw [show n^3 = n*n^2 by ring]
    omega
  calc
    _ = (2+n^2) * u := by change u + u + n^2 * u = _; ring
    _ ≤ n^3 * u := Nat.mul_le_mul_right _ hsmall
    _ = _ := by unfold u n; ring

theorem prefix_le (S : Canonical.Selector) [Fact p.Prime] (g h : (ZMod p)ˣ) (bal : Balanced (Nat.clog 2 p) d)
    (env : ∀ r ∈ PrimeTable.table g h d, Envelope (Nat.clog 2 p) d r) (U C : ℕ) :
    prefixCharge S g h d C U ≤ (Nat.clog 2 p)^25 *
      (H (Nat.clog 2 p) d ^ 3 + H (Nat.clog 2 p) d ^ 2 * core (Nat.clog 2 p) d C) := by
  let n := Nat.clog 2 p
  let P := PrimeTable.table g h d
  let w := n^23 * perPrime n d C
  have hP : TableBound n d P := table_bound g h bal.hd bal.hdn
  have hn : 2 ≤ n := bal.hn
  have hh : 2 ≤ H n d := by unfold H height; omega
  have hsum : (P.map (fun r => primeCharge S g h d U r C)).sum ≤ P.length * w := by
    have he := List.sum_le_card_nsmul (P.map (fun r => primeCharge S g h d U r C)) w (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact prime_le S g h bal (env r hr) (hP.2 r hr) U C)
    simpa only [List.length_map, smul_eq_mul] using he
  have hscan : scanLimit n d ^ 2 ≤ w := (square_le bal C).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide)))
  have hone : 1 ≤ w := le_trans (by unfold scanLimit; exact Nat.one_le_pow _ _ (by positivity)) hscan
  have hlen : 2 + P.length ≤ n^2 * H n d := by
    have hle : P.length ≤ H n d + 2 := hP.1
    exact (show 2 + P.length ≤ 4 * H n d by omega).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2))
  calc
    _ ≤ w + w + P.length * w := Nat.add_le_add (Nat.add_le_add hone hscan) hsum
    _ = (2 + P.length) * w := by ring
    _ ≤ n^2 * H n d * w := Nat.mul_le_mul_right _ hlen
    _ = _ := by unfold w perPrime n; ring

/-- Here the leading work is collated from the same solver queries.
The O(n^27) slack covers all polynomial factors from the outer lists. -/
theorem charge_le_sharp (S : Canonical.Selector) [Fact p.Prime] (g h : (ZMod p)ˣ) (bal : Balanced (Nat.clog 2 p) d)
    (env : ∀ r ∈ PrimeTable.table g h d, Envelope (Nat.clog 2 p) d r) (a C : ℕ) :
    let n := Nat.clog 2 p
    charge S g h d a C ≤ n^(a+27) * (H n d ^ 3 + H n d ^ 2 * core n d C) := by
  intro n
  let w := n^25 * (H n d ^ 3 + H n d ^ 2 * core n d C)
  have hsum := List.sum_le_card_nsmul ((logSearch S g h d).1.map (prefixCharge S g h d C)) w (by
    intro x hx
    obtain ⟨U, _, rfl⟩ := List.mem_map.mp hx
    exact prefix_le S g h bal env U C)
  rw [List.length_map, smul_eq_mul] at hsum
  have hn : 2 ≤ n := bal.hn
  have hcount : (logSearch S g h d).1.length ≤ n^2 :=
    (logSearch_spec S g h d).1.trans (show n+1 ≤ n^2 by nlinarith)
  refine (Nat.mul_le_mul_right (n^a) (hsum.trans (Nat.mul_le_mul_right w hcount))).trans ?_
  exact le_of_eq (by unfold w; ring)


def operations (S : Canonical.Selector) (g h : (ZMod p)ˣ) (a C : ℕ) :=
  if p = 2 then 1 else charge S g h (dimension (Nat.clog 2 p) 5) a C

/-- At the standard selector this is definitionally the count in `Result.main`. -/
theorem standard_operations (g h : (ZMod p)ˣ) (a C : ℕ) :
    operations (Canonical.select HKZ.exists_reduction) g h a C = Result.operations g h a C := rfl

/-- The same asymptotic weighted upper bound is valid uniformly over every
selector. Each selector is charged for its own actual query path and nodes. -/
theorem all_selectors (a C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g h : (ZMod p)ˣ, ∀ S : Canonical.Selector,
      ((match solve S g h with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
       (operations S g h a C : ℝ) ≤ Real.exp ((2 * Real.sqrt 10 + ε) * naturalScale p)) := by
  have hk : 1 ≤ constant C := by
    unfold constant factor
    exact Nat.mul_pos (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop 3, SharpLimits.of_le_five (a+27) hk hε] with p h₁ h₂
  intro hp g h S
  have : Fact p.Prime := ⟨hp⟩
  rw [independent S g h, operations, if_neg (by omega : p ≠ 2)]
  have hb := Result.balanced (LatticeRecovery.big_enough h₁)
  exact ⟨Solver.solve_correct g h, h₂ _ (charge_le_sharp S g h hb
    (fun _ hr => Result.envelope g h hb hr) a C)⟩

end
end DLog.SelectorAudit
