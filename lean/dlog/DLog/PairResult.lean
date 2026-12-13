import DLog.PairStream
import DLog.PairBox
import DLog.BallWindowProducts

/-!
# The paired logarithm reduction from real-node samples

Every request selects the integer ball, filter box and reduced rational
bilinear phase. A single accuracy hypothesis on the resulting real-node
sums suffices. In particular there are no assumptions about the accuracy
of the oscillatory integral rule, either extrapolation, the digit-box
replacement, the negative-frequency approximation or the CRT correction.
-/

namespace DLog.PairResult

open Finset
open DLog.BallPhase (Task)
open DLog.BallWindow (Requested)
open DLog.PairSparse (Pairing)
open DLog.PairStream (Samples Source sign axisSign estimate positive solve)
open DLog.PairBox (windows)
open DLog.PairPrimes (dim)
open DLog.RationalInput (value)
open DLog.PairProducts (Axis cutoff)

variable {p b L d : ℕ} {T : Task} {g h : (ZMod p)ˣ} {Y : Source}

theorem cast_sign (z : Axis b L) : (axisSign z : ℂ) = PairInterval.sign z := by
  rcases z with _ | ⟨r, j⟩
  · simp [axisSign, PairInterval.sign]
  · cases r <;> simp [axisSign, PairInterval.sign]

theorem sign_eq (g : PairRational.Group T) :
    value (sign (T := T) g) = (windows T g).sign := by
  simp only [sign, PairRational.value_embed, Rat.cast_prod, windows, cast_sign]

/-- One fixed pairing, using the lower and upper halves of the digit vector. -/
def pairing (he : Even d) : Pairing d :=
  finSumFinEquiv.trans (finCongr (by obtain ⟨k,hk⟩ := he; omega))

/-- The data are rational pairs; the targets have real quadratic energies.
The bilinear character in the original task can still be complex. -/
def NodeAccurate (P : Pairing T.d) (y : Samples T) : Prop :=
  ∀ g j q k, ‖PairRules.realValues T P (windows T) g j q k - value (y g j q k)‖ ≤
    Precision.eps (384 * cutoff T.b T.d)

theorem frequency_bound (ht : T.Valid) (hd : T.d ≤ T.b)
    (hl : ∀ i, T.L i ≤ 2 ^ (T.b ⌈/⌉ T.d)) {P : Pairing T.d} {y : Samples T}
    (hy : NodeAccurate P y) :
    ‖value (estimate y) - T.target‖ ≤ (1/2 : ℝ) ^ (20*T.b) :=
  PairStream.bound y P (windows T) ht hd (PairBox.widths_of_bound ht hl) sign_eq
    (PairBox.signs _) (PairBox.windows_error ht hd) hy

theorem digit_eq (r : Requested g h (dim p) T) : T.d = dim p := by
  obtain ⟨Q,hQ,_,_,_,_,_,_,rfl⟩ := r
  exact hQ.digits_eq

theorem even (r : Requested g h (dim p) T) : Even T.d :=
  (digit_eq r).symm ▸ PairLimit.digits_even _

theorem side_le [Fact p.Prime] (r : Requested g h (dim p) T) (i : Fin T.d) :
    T.L i ≤ 2 ^ (T.b ⌈/⌉ T.d) := by
  have hd : 0 < dim p := BallFourier.pair_digits_pos p
  have hd' : 0 < T.d := (digit_eq r).symm ▸ hd
  refine (r.length_le i).trans (Nat.pow_le_pow_right (by decide) ?_)
  exact (ceilDiv_le_iff_le_mul hd').mpr
    ((r.sizes hd).2.2.trans ((ceilDiv_le_iff_le_mul hd').mp le_rfl))

/-- The only samples required are those for valid requests. -/
def Accurate (g h : (ZMod p)ˣ) (Y : Source) : Prop :=
  ∀ T : Task, ∀ r : Requested g h (dim p) T, NodeAccurate (pairing (even r)) (Y T)

theorem fourier_accurate [Fact p.Prime] (hy : Accurate g h Y) :
    BallFourier.Accurate g h (dim p) (BallFourier.interpret (positive Y)) := by
  intro Q hQ r hr j hj t ht
  have req : Requested g h (dim p) (BallFourier.input Q r j t) :=
    ⟨Q,hQ,r,hr,j,hj,t,ht,rfl⟩
  have hgood := req.good (BallFourier.pair_digits_pos p) (BallWindow.pair_digits_le p)
  exact frequency_bound hgood.toValid hgood.digits_le (side_le req) (hy _ req)

theorem solve_correct [Fact p.Prime] (hy : Accurate g h Y) :
    match solve g h Y with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  BallFourier.solvePair_correct (fourier_accurate hy)

open Filter in
theorem correct_and_cost (a c v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (g h : (ZMod p)ˣ) (Y : Source)
      (cost : PairBridge.Event g h (positive Y) → ℕ),
      Accurate g h Y → (∀ i, cost i ≤ PairWork.unitCost p a c v) →
      ((match solve g h Y with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
        ((∑ i, cost i : ℕ) : ℝ) ≤ Real.exp ((Real.sqrt 6 + ε) * Cost.naturalScale p)) := by
  filter_upwards [PairBridge.correct_and_cost a c v hε] with p hp
  intro prime g h Y cost hy hc
  let _ : Fact p.Prime := ⟨prime⟩
  exact hp prime g h (positive Y) cost (fourier_accurate hy) hc

end DLog.PairResult
