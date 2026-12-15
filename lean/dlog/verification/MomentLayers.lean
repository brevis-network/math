import DLog.Polyspace.MomentTable

/-!
# Two successive layers for the bounded-dimensional face recurrence

At time k a face of dimension d computes order k-d. Child dimensions
are d-1. A regular transfer uses the previous layer of each child. A
singular transfer needs the next order and uses the current layer.
The local step below can use both. This proves the scheduling identity
independently of the arithmetic used inside the step.
-/

namespace MomentLayers

variable {F X : Type*} [Zero X]

abbrev Child (dim : F → ℕ) (f : F) := {g : F // dim g + 1 = dim f}

abbrev Step (dim : F → ℕ) (X : Type*) :=
  (f : F) → ℕ → X → (Child dim f → X × X) → X

variable {dim : F → ℕ} (step : Step dim X)

/-- The finite recurrence, including the extra orders at lower dimensions. -/
def Spec (M : ℕ) (v : F → ℕ → X) : Prop :=
  ∀ f j, j + dim f ≤ M → v f j =
    step f j (if j = 0 then 0 else v f (j-1)) (fun g => (v g.val j, v g.val (j+1)))

/-- Value at a face just before the update for time k. -/
def prior (dim : F → ℕ) (v : F → ℕ → X) (k : ℕ) (f : F) : X :=
  if dim f < k then v f (k - dim f - 1) else 0

/-- Fill the current layer in increasing dimension order. The only reads
from the current layer are at strictly smaller dimensions. -/
def sweep (k : ℕ) (prev : F → X) : ℕ → F → X
  | 0 => fun _ => 0
  | d+1 =>
    let cur := sweep k prev d
    fun f => if dim f = d then
      if d ≤ k then
        step f (k-d) (prev f) (fun g => (prev g.val, cur g.val))
      else 0
    else cur f

/-- The state after k updates, for a maximum dimension s. -/
def state (s : ℕ) : ℕ → F → X
  | 0 => fun _ => 0
  | k+1 => sweep step k (state s k) (s+1)

variable {step} {s k M : ℕ} {v : F → ℕ → X}

theorem sweep_eq (h : Spec step M v) (hk : k ≤ M) (d : ℕ) (f : F) (hf : dim f < d) :
    sweep step k (prior dim v k) d f = prior dim v (k+1) f := by
  induction d generalizing f with
  | zero => omega
  | succ d ih =>
    rw [sweep]
    dsimp only
    by_cases he : dim f = d
    · rw [if_pos he]
      by_cases hd : d ≤ k
      · rw [if_pos hd]
        have hp : prior dim v (k+1) f = v f (k-d) := by
          rw [prior, if_pos (by omega), show k+1-dim f-1 = k-d by omega]
        have ha : prior dim v k f = if k-d = 0 then 0 else v f (k-d-1) := by
          rw [prior, he]
          split_ifs <;> first | rfl | omega
        rw [hp, h f (k-d) (by omega), ha]
        congr 1
        funext g
        have hg := g.property
        rw [ih _ (by omega), prior, prior, if_pos (by omega), if_pos (by omega)]
        congr 2 <;> omega
      · rw [if_neg hd, prior, if_neg (by omega)]
    · rw [if_neg he]
      exact ih f (by omega)

theorem state_eq (h : Spec step M v) (hs : ∀ f, dim f ≤ s) (hk : k ≤ M+1) :
    state step s k = prior dim v k := by
  induction k with
  | zero => funext f; simp [state, prior]
  | succ k ih =>
    rw [state, ih (by omega)]
    exact funext fun f => sweep_eq h (by omega) _ f (Nat.lt_succ_of_le (hs f))

/-- Every emitted root order agrees with the full vector, including
the first and last entries and the zero-dimensional case. -/
theorem root (h : Spec step M v) (hs : ∀ f, dim f ≤ s) {f : F} (hf : dim f = s)
    {j : ℕ} (hj : j+s ≤ M) :
    state step s (j+s+1) f = v f j := by
  rw [state_eq h hs (by omega), prior, if_pos (by omega),
    show j+s+1-dim f-1 = j by omega]

/-- Encode free, fixed-to-zero and fixed-to-one by three symbols per
coordinate. Two layers need at most 162 complex residue slots for s ≤ 4. -/
theorem slots (hs : s ≤ 4) : 2 * Fintype.card (Fin s → Fin 3) ≤ 162 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 3) hs)).trans
    (by decide)

#print axioms sweep_eq
#print axioms state_eq
#print axioms root
#print axioms slots

end MomentLayers
