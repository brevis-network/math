import DLog.RationalSum

/-!
# Streaming the integer intervals of a rational ball

The traversal keeps the remaining squared radius and the already assigned
coefficients at each level. A tail-recursive loop passes the running total
through the children, without constructing a finite set of siblings or leaves.
-/

namespace DLog.BallStream

/-- First integer and number of integers in a closed branching interval. -/
def bounds (c q E : ℚ) : ℤ × ℕ :=
  if E < 0 then (0, 0) else
    let d : ℤ := c.den
    let m : ℤ := Nat.sqrt ⌊E / q * (c.den : ℚ) ^ 2⌋₊
    let lo := -((m - c.num) / d)
    let hi := (m + c.num) / d
    (lo, (hi + 1 - lo).toNat)

/-- This identity includes empty intervals and arbitrary rational inputs. -/
theorem bounds_eq (c q E : ℚ) :
    ExactBall.rationalInterval c q E =
      (Finset.range (bounds c q E).2).map
        (Nat.castEmbedding.trans (addLeftEmbedding (bounds c q E).1)) := by
  unfold bounds ExactBall.rationalInterval
  split <;> simp [ExactBall.integerInterval]

variable {M : Type*}

/-- Fold the children in descending order. Only the count, the lower endpoint
and the current accumulator are needed to resume after a child returns. -/
private def sweep (lo : ℤ) (step : ℤ → M → M) : ℕ → M → M
  | 0, acc => acc
  | k + 1, acc => sweep lo step k (step (lo + k) acc)

variable [AddCommMonoid M]

private theorem sweep_eq (lo : ℤ) (step : ℤ → M → M) (f : ℤ → M)
    (hs : ∀ i acc, step i acc = acc + f i) (count : ℕ) (acc : M) :
    sweep lo step count acc = acc + ∑ j ∈ Finset.range count, f (lo + j) := by
  induction count generalizing acc with
  | zero => simp [sweep]
  | succ k ih =>
    rw [sweep, ih, hs, Finset.sum_range_succ]
    ac_rfl

/-- Centers see the newest coefficient first. At full depth the summand
receives the list in the order in which the coefficients were chosen. -/
def fold (center : List ℤ → ℚ) (leaf : List ℤ → M) :
    List ℚ → ℚ → List ℤ → M → M
  | [], _, z, acc => acc + leaf z.reverse
  | q :: t, E, z, acc =>
    let c := center z
    let (lo, count) := bounds c q E
    sweep lo (fun i => fold center leaf t (E - q * ((i : ℚ) - c) ^ 2) (i :: z)) count acc

/-- The incremental budget agrees with the budget recomputed from the
prefix. Every child therefore has the same contribution as in `foldLeaves`. -/
theorem fold_eq (center : List ℤ → ℚ) (leaf : List ℤ → M) (sq : List ℚ) (B : ℚ)
    {t : List ℚ} {E : ℚ} {z : List ℤ} (hz : ExactBall.rationalState center sq B z = (t, E))
    (acc : M) :
    fold center leaf t E z acc =
      acc + RationalSum.foldLeaves (ExactBall.rationalChoices center sq B) leaf t.length z := by
  induction t generalizing z E acc with
  | nil => rfl
  | cons q t ih =>
    let f (i : ℤ) :=
      RationalSum.foldLeaves (ExactBall.rationalChoices center sq B) leaf t.length (i :: z)
    let step (i : ℤ) := fold center leaf t (E - q * ((i : ℚ) - center z) ^ 2) (i :: z)
    have hs (i : ℤ) (x : M) : step i x = x + f i :=
      ih (by rw [ExactBall.rationalState, hz]) x
    have hc : ExactBall.rationalChoices center sq B z =
        ExactBall.rationalInterval (center z) q E := by rw [ExactBall.rationalChoices, hz]
    rw [List.length_cons, RationalSum.foldLeaves, hc, bounds_eq, Finset.sum_map]
    exact sweep_eq _ step f hs _ acc

/-- Stream the two signed numerators using the original product's scalar
evaluator, including its fixed-point rounding at each leaf. -/
@[noinline] def accumulate (P : RationalSum.Product) (ℓ : ℕ) : ℤ × ℤ :=
  fold P.center (fun xs => (P.scalar xs).evaluate ℓ) P.sq (64 * (ℓ : ℚ)) [] 0

theorem accumulate_eq (P : RationalSum.Product) (ℓ : ℕ) :
    accumulate P ℓ = P.accumulate ℓ := by
  unfold accumulate RationalSum.Product.accumulate
  rw [fold_eq P.center _ P.sq (64 * (ℓ : ℚ)) (z := []) rfl, zero_add]

end DLog.BallStream
