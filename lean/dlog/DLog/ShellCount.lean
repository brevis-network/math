import DLog.IntegerBall

/-!
# Growth of integer balls and weighted shells

The argument decreases one nonzero coordinate by one in absolute value.
All radii in this file are squared radii.
-/

namespace DLog.ShellCount

open Finset DLog.IntegerBall

variable {k N P : ℕ}

/-- The possible corrections are zero and the signed unit vectors. -/
private def correction : Option (Bool × Fin k) → (Fin k → ℤ)
  | none => 0
  | some (s, i) => Pi.single i (if s then 1 else -1)

private theorem shrink {x : Fin k → ℤ} {i : Fin k} (hi : x i ≠ 0) :
    ∃ s : Bool, normSq (x - correction (some (s, i))) < normSq x := by
  let s := decide (0 < x i)
  let y := x - correction (some (s, i))
  have hlt : (y i).natAbs ^ 2 < (x i).natAbs ^ 2 := by
    apply pow_lt_pow_left₀ _ (Nat.zero_le _) (by decide)
    simp only [y, s, Pi.sub_apply, correction, Pi.single_eq_same, decide_eq_true_eq]
    split <;> omega
  refine ⟨s, sum_lt_sum ?_ ⟨i, mem_univ i, hlt⟩⟩
  intro j _
  by_cases h : j = i
  · exact h.symm ▸ hlt.le
  · simp [correction, h]

/-- One unit of squared-radius growth multiplies the count by at most
`2 * k + 1`, including when `k = 0`. -/
theorem card_step (k N : ℕ) :
    (ball k (N + 1)).card ≤ (ball k N).card * (2 * k + 1) := by
  let T : Finset (Option (Bool × Fin k)) := univ
  have hT : T.card = 2 * k + 1 := by simp [T]
  rw [← hT, ← card_product]
  apply card_le_card_of_surjOn (fun p => p.1 + correction p.2)
  intro x hx
  by_cases h : x ∈ ball k N
  · exact ⟨(x, none), mem_product.mpr ⟨h, mem_univ _⟩, add_zero x⟩
  have hn : x ≠ 0 := by
    rintro rfl
    exact h (by simp [normSq])
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  obtain ⟨s, hs⟩ := shrink hi
  have hy := Nat.le_of_lt_succ (hs.trans_le (mem_ball.mp hx))
  exact ⟨(x - correction (some (s, i)), some (s, i)),
    mem_product.mpr ⟨mem_ball.mpr hy, mem_univ _⟩, sub_add_cancel ..⟩

theorem card_le (hP : (ball k N).card ≤ P) (j : ℕ) :
    (ball k (N + j)).card ≤ P * (2 * k + 1) ^ j := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ, ← Nat.mul_assoc]
    exact (card_step k (N + j)).trans (Nat.mul_le_mul_right _ ih)

/-- A shell is indexed by the exact squared norm. -/
def shell (k s : ℕ) : Finset (Fin k → ℤ) := (ball k s).filter fun x => normSq x = s

@[simp] theorem mem_shell {s : ℕ} {x : Fin k → ℤ} :
    x ∈ shell k s ↔ normSq x = s := by
  rw [shell, mem_filter, mem_ball, and_iff_right_of_imp]
  exact fun he => he.le

theorem shell_card_le (hP : (ball k N).card ≤ P) (j : ℕ) :
    (shell k (N + j)).card ≤ P * (2 * k + 1) ^ j :=
  (card_filter_le ..).trans (card_le hP j)

variable {M : Type*} [SeminormedAddCommGroup M] {W : ℝ}

/-- A bound on individual weights gives the same growth factor for shell
sums. Complex phases and repeated values are allowed. -/
theorem norm_shell_sum_le (hP : (ball k N).card ≤ P) (j : ℕ)
    (f : (Fin k → ℤ) → M) (hW : 0 ≤ W)
    (hf : ∀ x ∈ shell k (N + j), ‖f x‖ ≤ W) :
    ‖∑ x ∈ shell k (N + j), f x‖ ≤ (P : ℝ) * W * (2 * (k : ℝ) + 1) ^ j := by
  refine ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ W hf)).trans ?_
  rw [nsmul_eq_mul, mul_right_comm (P : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast shell_card_le hP j) hW

/-- Grouping terms by their squared norm recovers the full finite ball sum. -/
theorem sum_shells {E : Type*} [AddCommMonoid E] (N : ℕ) (f : (Fin k → ℤ) → E) :
    ∑ s ∈ range (N + 1), ∑ x ∈ shell k s, f x = ∑ x ∈ ball k N, f x := by
  have hm : ∀ x ∈ ball k N, normSq x ∈ range (N + 1) :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le (mem_ball.mp hx))
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to hm f)
  refine sum_congr rfl fun s hs => ?_
  have he : shell k s = (ball k N).filter fun x => normSq x = s := by
    ext x
    rw [mem_shell, mem_filter, mem_ball, and_iff_right_of_imp]
    exact fun h => h.trans_le (Nat.le_of_lt_succ (mem_range.mp hs))
  rw [he]

/-- The total norm of the first `N + 1` shell coefficients pays for each
point of the initial ball just once. -/
theorem sum_norm_shells_le (hP : (ball k N).card ≤ P) (f : (Fin k → ℤ) → M)
    (hW : 0 ≤ W) (hf : ∀ x ∈ ball k N, ‖f x‖ ≤ W) :
    ∑ s ∈ range (N + 1), ‖∑ x ∈ shell k s, f x‖ ≤ (P : ℝ) * W := by
  apply le_trans (sum_le_sum fun s _ => norm_sum_le (shell k s) f)
  rw [sum_shells]
  refine (sum_le_card_nsmul _ _ W hf).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP) hW

end DLog.ShellCount
