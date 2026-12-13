import DLog.Work

/-!
# Preserving the leading constant through the operation count

Separate the quadratic scans from positive-frequency evaluation. Counting
everything at the cost of a lattice reduction on every rescan would give
a valid but significantly weaker estimate.
-/

namespace DLog.SharpWork

open Finset DLog.Cost DLog.Budget DLog.Work
open DLog.FiniteField DLog.DigitBoxes DLog.DigitPhase

noncomputable section

variable {n p d r U : ℕ}

def factor (C : ℕ) := 2^80 + 6*C^2
def constant (C : ℕ) := 2^160 * factor C
def core (n d C : ℕ) := (constant C * scale n ^ 5 * Nat.clog 2 n ^ 2) ^ d
def perPrime (n d C : ℕ) := H n d ^ 2 + H n d * core n d C

structure Balanced (n d : ℕ) : Prop where
  hn : 2 ≤ n
  hd : 0 < d
  hdn : d ≤ n
  lower : n ≤ d^2 * Nat.clog 2 n
  upper : d^2 * Nat.clog 2 n ≤ 8*n

/-- The two counts for one particular auxiliary modulus. -/
structure Envelope (n d r : ℕ) : Prop where
  nodes_le : nodes n d r ≤ (2^80 * scale n)^d
  products_le : ∀ L : Fin (d+d) → ℕ, (∀ i, L i ≤ 2^(n ⌈/⌉ d)) →
    (Box.products (bitSize n r) (LatticeRecovery.stop (bitSize n r)) L).card ≤
    (2^80 * scale n ^ 2 * Nat.clog 2 n)^(d+d)

theorem core_pos (h : Balanced n d) (C : ℕ) : 0 < core n d C := by
  have := (clog_bounds h.hn).1
  unfold core constant factor scale
  positivity

theorem product_le {A : Matrix (Fin d) (Fin d) ℝ} {W : Fin (d+d) → ℝ}
    (h : Balanced n d) (e : Envelope n d r) (C : ℕ)
    (F : Precision.Frame A W) (c : Fin d → ℝ) (a : Fin (d+d) → ℝ) :
    productCharge n r C F c a ≤ n^3 * (factor C * scale n)^d := by
  have hdim : (F.reduction.input F.input).length = 2*d := by rw [F.dim, two_mul]
  have hball := ExactBall.inBall (F.center c a) F.run.order.2 (Budget.radius n d r)
  obtain ⟨hsteps, hnodes⟩ := run_bounds F.run h.hd hdim hball
  let u := (factor C * scale n)^d
  have hs : 2*d ≤ 6 * scale n := by
    have h₀ := Nat.le_mul_of_pos_right d (clog_bounds h.hn).1
    have h₁ := (balance h.hd h.lower h.upper).2
    omega
  have h₀ : 1 ≤ u := by unfold u factor scale; exact Nat.one_le_pow _ _ (by positivity)
  have h₁ : C^(2*d) * (2*d)^d ≤ u := by
    rw [pow_mul, ← mul_pow]
    apply Nat.pow_le_pow_left
    calc
      _ ≤ C^2 * (6 * scale n) := Nat.mul_le_mul_left _ hs
      _ = 6*C^2 * scale n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  have h₂ : nodes n d r ≤ u := e.nodes_le.trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _)
  have h₃ : 2*d+3 ≤ n^3 := by
    have hn := h.hn
    have ht : 2^2 * n ≤ n^2 * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_left hn 2)
    have hd := h.hdn
    rw [show n^3 = n^2 * n by ring]
    omega
  calc
    _ ≤ u + (2*d + 1) * u + u :=
      Nat.add_le_add (Nat.add_le_add h₀ (Nat.mul_le_mul hsteps h₁)) (hnodes.trans h₂)
    _ = (2*d+3) * u := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h₃

theorem frequency_le (g h : (ZMod p)ˣ) (bal : Balanced (Nat.clog 2 p) d)
    (e : Envelope (Nat.clog 2 p) d r) {k : Fin d × Fin d}
    (hk : k ∈ Recover.indices p d U) (t C : ℕ) :
    frequencyCharge g h U r k t C ≤ (Nat.clog 2 p)^4 * core (Nat.clog 2 p) d C := by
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

theorem box_le (g h : (ZMod p)ˣ) (bal : Balanced (Nat.clog 2 p) d)
    (e : Envelope (Nat.clog 2 p) d r) (hr : r ≤ scanLimit (Nat.clog 2 p) d)
    {k : Fin d × Fin d} (hk : k ∈ Recover.indices p d U) (C : ℕ) :
    boxCharge g h U r k C ≤ (Nat.clog 2 p)^20 * perPrime (Nat.clog 2 p) d C := by
  let n := Nat.clog 2 p
  have hs : r-1 ≤ H n d * n^10 := (Nat.sub_le r 1).trans (hr.trans (scan_le bal.hn d))
  unfold boxCharge
  refine (Nat.add_le_add (Nat.pow_le_pow_left hs 2)
    (sum_le_sum fun t _ => frequency_le g h bal e hk t C)).trans ?_
  rw [sum_const, smul_eq_mul, card_range]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _).trans ?_
  calc
    _ = n^20 * (H n d)^2 + n^14 * (H n d * core n d C) := by unfold n; ring
    _ ≤ n^20 * (H n d)^2 + n^20 * (H n d * core n d C) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (le_trans (by decide : 1 ≤ 2) bal.hn) (by decide))) _
    _ = _ := by unfold perPrime n; ring

theorem square_le (h : Balanced n d) (C : ℕ) :
    scanLimit n d ^ 2 ≤ n^20 * perPrime n d C := by
  refine (Nat.pow_le_pow_left (scan_le h.hn d) 2).trans ?_
  rw [mul_pow, ← pow_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)

theorem prime_le (g h : (ZMod p)ˣ) (bal : Balanced (Nat.clog 2 p) d)
    (e : Envelope (Nat.clog 2 p) d r) (hr : r ≤ scanLimit (Nat.clog 2 p) d)
    (U C : ℕ) :
    primeCharge g h d U r C ≤ (Nat.clog 2 p)^23 * perPrime (Nat.clog 2 p) d C := by
  let n := Nat.clog 2 p
  let u := n^20 * perPrime n d C
  have hA : scanLimit n d ^ 2 ≤ u := square_le bal C
  have hB := (Nat.pow_le_pow_left hr 2).trans hA
  have hbox : (Recover.indices p d U).card ≤ n^2 := by
    rw [Recover.indices_eq]
    exact (card_activePairs_le ..).trans (Nat.pow_le_pow_left bal.hdn 2)
  unfold primeCharge
  refine (Nat.add_le_add (Nat.add_le_add hA hB)
    (sum_le_sum fun _ hk => box_le g h bal e hr hk C)).trans ?_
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

theorem prefix_le [Fact p.Prime] (g h : (ZMod p)ˣ) (bal : Balanced (Nat.clog 2 p) d)
    (env : ∀ r ∈ PrimeTable.table g h d, Envelope (Nat.clog 2 p) d r) (U C : ℕ) :
    prefixCharge g h d C U ≤ (Nat.clog 2 p)^25 *
      (H (Nat.clog 2 p) d ^ 3 + H (Nat.clog 2 p) d ^ 2 * core (Nat.clog 2 p) d C) := by
  let n := Nat.clog 2 p
  let P := PrimeTable.table g h d
  let w := n^23 * perPrime n d C
  have hP : TableBound n d P := table_bound g h bal.hd bal.hdn
  have hn : 2 ≤ n := bal.hn
  have hh : 2 ≤ H n d := by unfold H height; omega
  have hsum : (P.map (fun r => primeCharge g h d U r C)).sum ≤ P.length * w := by
    have he := List.sum_le_card_nsmul (P.map (fun r => primeCharge g h d U r C)) w (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact prime_le g h bal (env r hr) (hP.2 r hr) U C)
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
theorem charge_le_sharp [Fact p.Prime] (g h : (ZMod p)ˣ) (bal : Balanced (Nat.clog 2 p) d)
    (env : ∀ r ∈ PrimeTable.table g h d, Envelope (Nat.clog 2 p) d r) (a C : ℕ) :
    let n := Nat.clog 2 p
    charge g h d a C ≤ n^(a+27) * (H n d ^ 3 + H n d ^ 2 * core n d C) := by
  intro n
  let w := n^25 * (H n d ^ 3 + H n d ^ 2 * core n d C)
  have hsum := List.sum_le_card_nsmul ((logSearch g h d).1.map (prefixCharge g h d C)) w (by
    intro x hx
    obtain ⟨U, _, rfl⟩ := List.mem_map.mp hx
    exact prefix_le g h bal env U C)
  rw [List.length_map, smul_eq_mul] at hsum
  have hn : 2 ≤ n := bal.hn
  have hcount : (logSearch g h d).1.length ≤ n^2 :=
    (logSearch_spec g h d).1.trans (show n+1 ≤ n^2 by nlinarith)
  refine (Nat.mul_le_mul_right (n^a) (hsum.trans (Nat.mul_le_mul_right w hcount))).trans ?_
  exact le_of_eq (by unfold w; ring)

end
end DLog.SharpWork
