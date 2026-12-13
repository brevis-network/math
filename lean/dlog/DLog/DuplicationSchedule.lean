import DLog.DuplicationTable
import DLog.DuplicationTail

/-!
# Selecting the initial scale and working precision

The depth search is bounded by twice a binary logarithm. The first
admissible level has small enough tail mass for the nearest-point
initialization of every row, simultaneously for any frequency.
-/

namespace DLog.DuplicationTable

open DLog.DuplicationTail (Cleared bound)
open DLog.Precision (eps)
open DLog.RationalInput (value)

variable {d Q p u J t : ℕ}

/-- Natural number form of the uniform mass bound. -/
def magnitude (d Q : ℕ) : ℕ := 10 ^ d * d.factorial * (1 + Q ^ 2) ^ (d + 1)

def massBits (d Q : ℕ) : ℕ := (magnitude d Q).log2 + 1

theorem massBits_bound (d Q : ℕ) : bound d Q < (2 : ℝ) ^ massBits d Q := by
  have h : magnitude d Q < 2 ^ massBits d Q := Nat.lt_log2_self
  unfold magnitude at h
  unfold bound
  exact_mod_cast h

def startSize (d Q u t : ℕ) : ℕ := 1 + Q ^ 2 * (bits d u 0 t + u)

/-- A guaranteed stopping index for the depth search. -/
def limit (d Q u t : ℕ) : ℕ := 2 * max 3 (Nat.clog 2 (startSize d Q u t))

private theorem linear_le_pow {m : ℕ} (h : 3 ≤ m) : 1 + 2 * m ≤ 2 ^ m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m _ ih => rw [pow_succ]; omega

private theorem size_le (d Q u t J : ℕ) :
    1 + Q ^ 2 * (bits d u J t + u) ≤ startSize d Q u t * (1 + J) := by
  let v := d + 3 * u + 12
  have he : bits d u J t = bits d u 0 t + J * v := by unfold bits v; ring
  have hv : v ≤ bits d u 0 t + u := by unfold v bits; omega
  have h : Q ^ 2 * v ≤ startSize d Q u t :=
    (Nat.mul_le_mul_left _ hv).trans (Nat.le_add_left _ _)
  rw [he]
  calc
    _ = startSize d Q u t + J * (Q ^ 2 * v) := by unfold startSize; ring
    _ ≤ startSize d Q u t + J * startSize d Q u t := by gcongr
    _ = _ := by ring

theorem limit_spec (d Q u t : ℕ) :
    let j := limit d Q u t
    1 + Q ^ 2 * (bits d u j t + u) ≤ 2 ^ j := by
  let m := max 3 (Nat.clog 2 (startSize d Q u t))
  have hm : startSize d Q u t ≤ 2 ^ m :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right _ _))
  apply (size_le d Q u t (2 * m)).trans
  exact (Nat.mul_le_mul hm (linear_le_pow (le_max_left _ _))).trans_eq
    (by rw [← pow_add, limit, two_mul])

/-- Scale `2^j` separates all nonminimal squared lengths enough for the
number of working bits required by this same depth. -/
def ready (d Q u t j : ℕ) : Bool :=
  decide (1 + Q ^ 2 * (bits d u j t + u) ≤ 2 ^ j)

def depth (d Q u t : ℕ) : ℕ :=
  let m := limit d Q u t
  ((List.range (m+1)).find? (ready d Q u t)).getD m

theorem depth_spec (d Q u t : ℕ) :
    let j := depth d Q u t
    1 + Q ^ 2 * (bits d u j t + u) ≤ 2 ^ j ∧ j ≤ limit d Q u t ∧
      ∀ k < j, 2 ^ k < 1 + Q ^ 2 * (bits d u k t + u) := by
  let m := limit d Q u t
  have hlast : ready d Q u t m = true := decide_eq_true (limit_spec d Q u t)
  unfold depth
  dsimp only
  cases h : (List.range (limit d Q u t + 1)).find? (ready d Q u t) with
  | none =>
    exact (List.find?_eq_none.mp h m (List.mem_range.mpr (Nat.lt_succ_self _)) hlast).elim
  | some j =>
    obtain ⟨hj, i, hi, hval, hprev⟩ := List.find?_eq_some_iff_getElem.mp h
    simp only [List.length_range, List.getElem_range] at hi hval hprev
    subst i
    refine ⟨of_decide_eq_true hj, Nat.le_of_lt_succ hi, ?_⟩
    intro k hk
    simpa only [ready, Bool.not_eq_true', decide_eq_false_iff_not, not_le] using hprev k hk

/-- The extra four bits of the initial tail are absorbed by the factor
π in the Gaussian. The inequality also covers a zero target precision. -/
theorem tail_budget (hq : 0 < Q) (hu : bound d Q ≤ 2 ^ u) (hp : 2 ≤ p + u)
    (hJ : 1 + Q ^ 2 * (p + u) ≤ 2 ^ J) :
    bound d Q * Real.exp (-Real.pi * ((2 : ℝ) ^ J - 1) / (Q : ℝ) ^ 2) ≤ eps (p + 4) := by
  have hq' : (0 : ℝ) < Q := by exact_mod_cast hq
  have hsize : 1 + (Q : ℝ) ^ 2 * ((p : ℝ) + u) ≤ 2 ^ J := by exact_mod_cast hJ
  have hx : (p : ℝ) + u ≤ ((2 : ℝ) ^ J - 1) / (Q : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hy : (2 : ℝ) ≤ (p : ℝ) + u := by exact_mod_cast hp
  have hz : ((u + (p + 4) : ℕ) : ℝ) ≤ Real.pi * ((2 : ℝ) ^ J - 1) / (Q : ℝ) ^ 2 := by
    push_cast
    rw [mul_div_assoc]
    calc
      _ ≤ 3 * ((p : ℝ) + u) := by linarith
      _ ≤ _ := mul_le_mul Real.pi_gt_three.le hx (by positivity) Real.pi_pos.le
  have he : Real.exp (-Real.pi * ((2 : ℝ) ^ J - 1) / (Q : ℝ) ^ 2) ≤ eps (u + (p + 4)) := by
    rw [neg_mul, neg_div, eps, one_div, inv_pow]
    exact Gaussian.exp_neg_le_two_pow_inv hz
  exact (mul_le_mul hu he (Real.exp_pos _).le (by positivity)).trans_eq (Precision.scale_eps rfl)

variable {I : Data d} {E : Exact d}

/-- The starting set contains exactly all tied closest coefficients. -/
def Complete (I : Data d) (E : Exact d) : Prop :=
  ∀ x z, z ∈ I.ties x ↔
    Duplication.distSq E.F (E.shift x.1) x.2 z = E.δ (E.shift x.1) x.2

theorem bounds_of_complete (h : Matches I E) (hn : Complete I E)
    (hc : Cleared E.F E.c Q) (hu : bound d Q ≤ 2 ^ u)
    (hJ : 1 + Q ^ 2 * (bits d u J t + u) ≤ 2 ^ J) :
    Bounds I E (bits d u J t) u J := by
  have hc' (s : Fin 2) : Cleared E.F (E.shift s) Q := by
    fin_cases s
    · exact hc.zero
    · exact hc
  have he (x : Site d) : I.ties x = DuplicationTail.nearest h.nonsingular E.δ
      (E.shift x.1) x.2 := by
    ext z
    exact (hn x z).trans DuplicationTail.mem_nearest.symm
  have hp : 2 ≤ bits d u J t + u := by unfold bits; nlinarith
  have htail := tail_budget hc.pos hu hp hJ
  have ht (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j x
    exact (DuplicationTail.M_le h.nonsingular (hc' x.1) (h.minimum x) (ht j)).trans hu
  · intro x
    rw [he x]
    exact DuplicationTail.nearest_card_le h.nonsingular (h.minimum x)
  · intro x
    rw [he x]
    exact (DuplicationTail.M_tail h.nonsingular (hc' x.1) (h.minimum x) (ht J)).trans htail
  · intro x
    rw [he x]
    exact (DuplicationTail.Z_tail h.nonsingular (hc' x.1) (h.minimum x) (ht J) E.ξ).trans htail

def solve (I : Data d) (Q t : ℕ) : Pair :=
  let u := massBits d Q
  evaluate I u (depth d Q u t) t

/-- All numerical obligations are discharged by the choice of depth and
precision. The hypotheses only describe the lattice and the initial data. -/
theorem solve_error (h : Matches I E) (hn : Complete I E) (hc : Cleared E.F E.c Q) (t : ℕ) :
    ‖Poisson.theta E.F E.c E.ξ - value (solve I Q t)‖ < eps t :=
  evaluate_error h (bounds_of_complete h hn hc (massBits_bound d Q).le
    (depth_spec d Q (massBits d Q) t).1)

end DLog.DuplicationTable
