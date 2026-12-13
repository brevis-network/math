import DLog.PairShellNode

/-!
# The precision budget of a paired lattice request

The requested theta accuracy includes the two normalization margins. A
second bound covers the extra precision in the determinant square root
and in the exponential of the signed offset. For actual tasks all these
precisions fit a polynomial in the squared radius and original bit length.
-/

namespace DLog.PairShellBudget

open Matrix
open DLog.BallPhase (Task)
open DLog.BallWindow (Requested)
open DLog.PairProducts (cutoff lam)
open DLog.PairPrimes (axes dim)
open DLog.PairSparse (Pairing)
open DLog.PairRational (Group Outer Item Inner)
open DLog.PairGram (Output)
open DLog.PairGramInput (output)
open DLog.PairBox (windows)
open DLog.PairFactor (detBits growth)
open DLog.PairShellNode (bits)
open DLog.PairWork (maxRadius unitCost)

variable {p : ℕ} {g h : (ZMod p)ˣ} {T : Task}

def precision (T : Task) (D : Output T.d) :=
  bits T + detBits (FastMatrix.det D.G) + 3 * growth D.δ + 5

/-- The signed exponential takes its negative-input branch at most once. -/
theorem precision_eq (T : Task) (D : Output T.d) :
    precision T D =
      (bits T + detBits (FastMatrix.det D.G) + growth D.δ + 4) + 2 * growth D.δ + 1 := by
  unfold precision
  omega

theorem bits_le (T : Task) (D : Output T.d) : bits T ≤ precision T D := by
  unfold precision
  omega

private theorem detBits_of_inverse {b : ℕ} {q : ℚ}
    (hq : (q : ℝ)⁻¹ ≤ 2 ^ (4 * b)) : detBits q ≤ 4 * b + 1 := by
  have hc : ⌈q⁻¹⌉₊ ≤ (2 : ℕ) ^ (4 * b) := by
    apply Nat.ceil_le.mpr
    push_cast
    exact_mod_cast hq
  have hp : 0 < 2 ^ (4 * b) := by positivity
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  omega

theorem detBits_le (hv : T.Valid) (hd : T.d ≤ T.b)
    (hl : ∀ i, T.L i ≤ 2 ^ (T.b ⌈/⌉ T.d)) (P : Pairing T.d)
    (a : Group T) (j : Outer T) (q : Item T) (k : Inner T) :
    detBits (FastMatrix.det (output T P a j q k).G) ≤ 4 * T.b + 1 := by
  have hw := PairBox.widths_of_bound hv hl a
  have he := AnalyticSums.damping_node_ge _ j
  have ht := PairShell.phasePoint_bound k
  have hB := zero_lt_one.trans_le (AnalyticSums.side_ge_one T.b T.d)
  have hh := PairGramInput.represents T P a j q k
  rw [FastMatrix.det_eq, ← hh.det_eq]
  apply detBits_of_inverse
  rw [hh.determinant]
  let D := PairShellResult.pairs T P a q
  have hG := PairGram.posDef D (fun i => (hw i).1) he ht
  have h := (PairGram.inv_sqrt_det_le D (fun i => (hw i).1)
    (fun i => (hw i).2) hB he ht).trans (AnalyticSums.side_pow_le hd)
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [inv_pow, Real.sq_sqrt hG.det_pos.le, ← pow_mul, show 2 * T.b * 2 = 4 * T.b by omega] at hs
  exact hs

theorem growth_le (hv : T.Valid) (P : Pairing T.d)
    (a : Group T) (j : Outer T) (q : Item T) (k : Inner T) :
    growth (output T P a j q k).δ ≤ 21 * T.d := by
  have hh := PairGramInput.represents T P a j q k
  apply PairFactor.growth_le
  rw [hh.offset, ← neg_mul]
  exact PairGram.offset_lower _ _ (fun i => PairInterval.width_pos (hv.lengths i) (a i))
    (AnalyticSums.damping_node_ge _ j) (PairShell.phasePoint_bound k)

theorem precision_poly (hv : T.Valid) (hd : T.d ≤ T.b)
    (hl : ∀ i, T.L i ≤ 2 ^ (T.b ⌈/⌉ T.d)) (P : Pairing T.d)
    (a : Group T) (j : Outer T) (q : Item T) (k : Inner T) :
    precision T (output T P a j q k) ≤ 2 ^ 11 * (T.N + 512 * cutoff T.b T.d + 1) ^ 3 := by
  let u := T.N + 512 * cutoff T.b T.d + 1
  have hw : PairShellResult.work T ≤ 1024 * u ^ 3 := PairShell.work_poly _ _
  have hd' := detBits_le hv hd hl P a j q k
  have hg := growth_le hv P a j q k
  have hu : u ≤ u ^ 3 := Nat.le_self_pow (by decide) _
  have h₁ : 1 ≤ u := Nat.succ_pos _
  have h₂ : T.b ≤ lam T.b T.d := Nat.le_add_right _ _
  have h₃ : lam T.b T.d ≤ u := by unfold u cutoff; omega
  unfold precision bits PairNode.guardBits
  change _ ≤ 2 ^ 11 * u ^ 3
  omega

theorem radius_le (r : Requested g h (dim p) T) : T.N ≤ maxRadius p := by
  obtain ⟨Q, hQ, r, _, j, _, t, _, rfl⟩ := r
  have hN := hQ.radius_le
  rw [hQ.axes_eq, hQ.radix_eq] at hN
  exact hN

theorem dimension_le (r : Requested g h (dim p) T) :
    T.k + T.d ≤ axes p + dim p := r.dimension_le.le

theorem cutoff_le [Fact p.Prime] (r : Requested g h (dim p) T) :
    cutoff T.b T.d ≤ 2 ^ 26 * Nat.clog 2 p := by
  have hb := r.bits_le (BallFourier.pair_digits_pos p) (BallWindow.pair_digits_le p)
  rw [r.digits]
  exact PairProducts.cutoff_le r.bits_lower (by omega)

theorem precision_le [Fact p.Prime] (r : Requested g h (dim p) T)
    (P : Pairing T.d) (a : Group T) (j : Outer T) (q : Item T) (k : Inner T) :
    precision T (output T P a j q k) ≤ Nat.clog 2 p ^ 43 * (maxRadius p + 1) ^ 3 := by
  let n := Nat.clog 2 p
  let R := maxRadius p + 1
  have hn : 9 ≤ n := r.bits_lower
  have ht := r.good (BallFourier.pair_digits_pos p) (BallWindow.pair_digits_le p)
  have hc : cutoff T.b T.d ≤ 2 ^ 26 * n := cutoff_le r
  have hu : T.N + 512 * cutoff T.b T.d + 1 ≤ 2 ^ 36 * n * R := by
    have h₁ : T.N + 1 ≤ R := Nat.add_le_add_right (radius_le r) 1
    have h₂ : n ≤ n * R := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h₃ : R ≤ n * R := Nat.le_mul_of_pos_left _ (by omega)
    rw [mul_assoc]
    omega
  refine (precision_poly ht.toValid ht.digits_le (PairResult.side_le r) P a j q k).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 3)).trans ?_)
  calc
    _ = 2 ^ 119 * n ^ 3 * R ^ 3 := by ring
    _ ≤ n ^ 40 * n ^ 3 * R ^ 3 := by
      have hpow := Nat.pow_le_pow_left hn 40
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_trans (by decide) hpow))
    _ = _ := by rw [← pow_add]

/-- Local cost allowance depending on the actual column rank and the
precision of the evaluated product. The ambient matrix size and exact
arithmetic are paid for within the per-index bound. -/
def price (p A c v : ℕ) (T : Task) (D : Output T.d) : ℕ :=
  2 ^ (A * (T.k + T.d)) * Nat.clog 2 p ^ c * precision T D ^ v

theorem price_le [Fact p.Prime] (r : Requested g h (dim p) T)
    (P : Pairing T.d) (a : Group T) (j : Outer T) (q : Item T) (k : Inner T) (A c v : ℕ) :
    price p A c v T (output T P a j q k) ≤ unitCost p A (c + 43 * v) (3 * v) := by
  have he := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left A (dimension_le r))
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right (Nat.clog 2 p ^ c) he)
    (Nat.pow_le_pow_left (precision_le r P a j q k) v)).trans_eq ?_
  rw [unitCost, mul_pow, ← pow_mul, ← pow_mul, pow_add (Nat.clog 2 p) c]
  simp only [mul_assoc]

end DLog.PairShellBudget
