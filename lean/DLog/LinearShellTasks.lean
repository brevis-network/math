import DLog.LinearShellInputs
import DLog.BallFourier

/-!
# A linear-shell evaluator for positive Fourier tasks

The supplied sampler returns a pair of signed integers for each rational
rate. Its specification concerns Gaussian sums, so it need not supply a
finite box sum or an interpolated target. The latter are recovered below.
-/

namespace DLog.LinearShell

open Finset IntegerBall BallInterpolation
open BallPhase (Task)

variable {k N b : ℕ}

theorem normSq_single (i : Fin k) (a : ℤ) :
    normSq (Pi.single i a) = a.natAbs ^ 2 := by
  rw [normSq, sum_eq_single_of_mem i (mem_univ i), Pi.single_eq_same]
  intro j _ hj
  simp only [Pi.single_eq_of_ne hj, Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]

/-- One nonnegative coordinate already gives `⌊√N⌋ + 1` different vectors. -/
theorem sqrt_count_le (hk : 0 < k) (N : ℕ) : N.sqrt + 1 ≤ (ball k N).card := by
  let i : Fin k := ⟨0, hk⟩
  rw [← card_range (N.sqrt + 1)]
  refine card_le_card_of_injOn (fun n : ℕ => Pi.single i (n : ℤ)) ?_ ?_
  · intro n hn
    have h : n ≤ N.sqrt := Nat.le_of_lt_succ (mem_range.mp hn)
    rw [mem_coe, mem_ball, normSq_single, Int.natAbs_natCast]
    exact (Nat.pow_le_pow_left h 2).trans (Nat.sqrt_le' N)
  · intro a _ c _ h
    simpa only [Pi.single_eq_same, Int.natCast_inj] using congrFun h i

/-- In positive radius the origin and the positive unit vectors are present. -/
theorem dimension_count_le (k : ℕ) (hN : 0 < N) : k + 1 ≤ (ball k N).card := by
  let f : Option (Fin k) → Fin k → ℤ
    | none => 0
    | some i => Pi.single i 1
  have hc : (univ : Finset (Option (Fin k))).card = k + 1 := by simp
  rw [← hc]
  refine card_le_card_of_injOn f ?_ ?_
  · intro a _
    rw [mem_coe, mem_ball]
    cases a with
    | none => simp [f, normSq]
    | some i => simpa [f, normSq_single] using (show 1 ≤ N by omega)
  · intro a _ c _ hac
    cases a with
    | none =>
      cases c with
      | none => rfl
      | some j =>
        have h := congrFun hac j
        simp [f] at h
    | some i =>
      cases c with
      | none => simp [f] at hac
      | some j =>
        by_contra hne
        have hi : i ≠ j := fun h => hne (congrArg some h)
        have h := congrFun hac i
        simp [f, Pi.single_eq_of_ne hi] at h

/-- The integer input conditions of the linear plan at parameter `b`. -/
structure Plan (T : Task) (b : ℕ) : Prop where
  target : T.b ≤ b
  bits : 4 ≤ b
  count : T.N + 1 ≤ 2 ^ (2 * b)
  axes : 2 * T.k + 1 ≤ 2 ^ b
  digits : T.d ≤ b
  lengths : ∀ i, 0 < T.L i
  length_bound : ∀ i, T.L i ≤ 2 ^ b
  volume : 2 * (∏ i, T.L i) * (ball T.k T.N).card ≤ 2 ^ (2 * b)

/-- The abstract task interface supplies separate volume bounds. One extra
bit covers their product, and the maximum also accounts for the dimension. -/
def planBits (T : Task) : ℕ := max 4 (max T.d (T.b + 1))

theorem plan_of_valid {T : Task} (h : T.Valid) : Plan T (planBits T) := by
  have hb : T.b + 1 ≤ planBits T := by unfold planBits; omega
  have ht : T.b ≤ planBits T := by omega
  refine ⟨ht, le_max_left _ _, ?_, ?_, by unfold planBits; omega, h.lengths, ?_, ?_⟩
  · have hc := (sqrt_count_le h.dim T.N).trans h.lattice
    have hs := Nat.pow_le_pow_left (hc.trans (Nat.pow_le_pow_right (by decide) ht)) 2
    rw [← pow_mul, mul_comm (planBits T) 2] at hs
    exact Nat.succ_le_of_lt ((Nat.lt_succ_sqrt' T.N).trans_le hs)
  · have hk := (dimension_count_le T.k h.radius).trans h.lattice
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) hb)
    rw [pow_succ]
    omega
  · intro i
    have hprod : ∏ j, T.L j ≤ 2 ^ T.b := T.volume ▸ h.box
    exact (single_le_prod' (fun j _ => show 1 ≤ T.L j from h.lengths j) (mem_univ i)).trans
      (hprod.trans (Nat.pow_le_pow_right (by decide) ht))
  · have hsize := h.size
    rw [Task.domain, card_product, T.volume] at hsize
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2 * T.b + 1 ≤ 2 * planBits T by omega))
    rw [pow_succ, mul_assoc, mul_comm (∏ j, T.L j), mul_comm 2]
    exact Nat.mul_le_mul_right _ hsize

/-- The phase data are shared by all the Gaussian samples of one task. -/
noncomputable def taskPhase (T : Task) (x : Fin T.k → ℤ) (y : Fin T.d → ℤ) : ℂ :=
  WindowTheta.phase (T.A.map (Rat.cast : ℚ → ℝ)) (fun j => (T.c j : ℝ)) (Fin.append x y)

/-- Error requirement for the actual lattice-valued sample at each rate. -/
def SampleSpec (T : Task) (b : ℕ) (v : Index T.N → ℤ × ℤ) : Prop :=
  ∀ i, ‖sampleValues b v i -
    ∑' x, windowValue b T.z T.L (taskPhase T) x * (gaussianAt T.N b i x : ℂ)‖ ≤
      eps (precision T.N b)

/-- Pair of rationals on the final output grid. -/
def outputPair (b : ℕ) (p : ℤ × ℤ) : ℚ × ℚ :=
  ((p.1 : ℚ) / 2 ^ outputBits b, (p.2 : ℚ) / 2 ^ outputBits b)

theorem outputPair_value (b : ℕ) (p : ℤ × ℤ) :
    RationalInput.value (outputPair b p) = decodePair (outputBits b) p := by
  simp only [RationalInput.value, outputPair, decodePair, decode, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_pow, Rat.cast_ofNat]

/-- Any plan satisfying the required bounds may be used, in particular the
original bit count whenever the numerical guards already hold. -/
theorem Plan.error {T : Task} {v : Index T.N → ℤ × ℤ} (h : Plan T b)
    (hv : SampleSpec T b v) :
    ‖RationalInput.value (outputPair b (extract b v)) - T.target‖ < eps (20 * T.b) := by
  rw [outputPair_value, T.target_eq_phase]
  have hp : ∀ x y, ‖taskPhase T x y‖ ≤ 1 := fun _ _ => (WindowTheta.phase_norm _ _ _).le
  exact (extract_error_lt h.bits h.count h.axes h.digits h.lengths h.length_bound h.volume
    hp hv).trans_le (eps_mono (Nat.mul_le_mul_left _ h.target))

/-- The sampler sees the exact rational rate and the requested number of bits.
It returns two integer numerators on the grid with four guard bits. -/
abbrev Sampler := Task → ℚ → ℕ → ℤ × ℤ

def readings (S : Sampler) (T : Task) : Index T.N → ℤ × ℤ :=
  fun i => S T (rate T.N (planBits T) i) (precision T.N (planBits T))

def evaluator (S : Sampler) : BallFourier.Evaluator :=
  fun T => outputPair (planBits T) (extract (planBits T) (readings S T))

def Certified (S : Sampler) : Prop :=
  ∀ T : Task, T.Valid → SampleSpec T (planBits T) (readings S T)

theorem close {S : Sampler} (hs : Certified S) (T : Task) (ht : T.Valid) :
    BallFourier.Close (BallFourier.interpret (evaluator S)) T :=
  ((plan_of_valid ht).error (hs T ht)).le

/-- The only numerical hypothesis is now a guarantee on Gaussian samples
at the explicit rational rates. -/
theorem solve_correct {p d : ℕ} [Fact p.Prime] {g h : (ZMod p)ˣ}
    {S : Sampler} (hd : 0 < d) (hs : Certified S) :
    match BallFourier.solve g h d (evaluator S) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallFourier.solve_correct hd (BallFourier.accurate_of_valid hd (close hs))

end DLog.LinearShell
