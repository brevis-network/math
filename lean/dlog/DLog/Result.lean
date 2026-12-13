import DLog.SharpLimits
import DLog.SharpNodes
import DLog.SharpProducts
import DLog.SharpWork

/-!
# The discrete Gaussian construction and its sharp weighted count

`main` combines a mathematical output specification and the weighted count
of that construction. `a` and `C` are arbitrary fixed cost parameters.
One ordinary unit costs n^a, and one HKZ call costs n^a C^D D^(D/2).
These are weights, not measured steps of a formal Turing machine.
-/

namespace DLog.Result

open Filter DLog.Cost DLog.Budget DLog.SharpWork

noncomputable section

theorem balanced {n : ℕ} (hn : 2 ≤ n) : Balanced n (dimension n 5) := by
  obtain ⟨hd, hdn⟩ := dimension_bounds hn 5
  obtain ⟨lo, hi⟩ := dimension_square_bounds (c := 5) hn (by decide) (by decide)
  exact ⟨hn, hd, hdn, lo, hi⟩

theorem envelope {p d r : ℕ} [Fact p.Prime] (g h : (ZMod p)ˣ)
    (bal : Balanced (Nat.clog 2 p) d) (hr : r ∈ PrimeTable.table g h d) :
    Envelope (Nat.clog 2 p) d r := by
  have hscan := (table_bound g h bal.hd bal.hdn).2 r hr
  obtain ⟨hprime, hodd, _⟩ := (PrimeTable.table_spec g h d).2.2 r hr
  have hp := hprime.two_le
  obtain ⟨k, hk⟩ := hodd
  have hb : 4 ≤ bitSize (Nat.clog 2 p) r :=
    Nat.add_le_add bal.hn (LatticeRecovery.big_enough (by omega))
  have hbn := SharpNodes.bitSize_le bal.hn bal.hd bal.hdn hscan
  exact ⟨SharpNodes.nodes_le bal.hn bal.hd bal.hdn bal.lower bal.upper hscan,
    SharpProducts.bound bal.hn bal.hd bal.hdn bal.lower bal.upper hb hbn⟩

/-- Number of weighted operations at the digit count used by Solver.solve. -/
def operations {p : ℕ} (g h : (ZMod p)ˣ) (a C : ℕ) :=
  if p = 2 then 1 else Work.charge g h (dimension (Nat.clog 2 p) 5) a C

theorem operations_le {p : ℕ} [Fact p.Prime] (g h : (ZMod p)ˣ) (hp : 3 ≤ p) (a C : ℕ) :
    operations g h a C ≤ SharpLimits.weighted (Nat.clog 2 p) 5 (a+27) (constant C) 2 := by
  have hb := balanced (LatticeRecovery.big_enough hp)
  rw [operations, if_neg (by omega : p ≠ 2)]
  exact charge_le_sharp g h hb (fun _ hr => envelope g h hb hr) a C

/-- For all sufficiently large primes the bound is uniform in the two
group elements. Solver.solve_correct also covers the small primes. -/
theorem main (a C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g h : (ZMod p)ˣ,
      ((match Solver.solve g h with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
       (operations g h a C : ℝ) ≤ Real.exp ((2 * Real.sqrt 10 + ε) * naturalScale p)) := by
  have hk : 1 ≤ constant C := by
    unfold constant factor
    exact Nat.mul_pos (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop 3, SharpLimits.of_le_five (a+27) hk hε] with p h₁ h₂
  intro hp g h
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨Solver.solve_correct g h, h₂ _ (operations_le g h h₁ a C)⟩

end
end DLog.Result
