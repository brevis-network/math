import DLog.MeasuredReduction
import DLog.Stream

/-!
# Work of the alternating dual recursion

The first component of the instrumented recursion is Direct.split.
The second counts each Kannan call and all shortest-vector search
nodes, including the extra confirmation pass. The number of active
steps is bounded by the same dimension-dependent fuel as in Direct.
-/

namespace DLog.Measured

open Matrix
open DLog.GramMatrix (change Valid)
open DLog.RationalGeometry (QMat QV)
open DLog.ExactReduction (proposal)
open DLog.GramLoop (Output readTable)
open DLog.ReductionSpec (localWork localWork_le limit)

variable {n d : ℕ}

theorem limit_mono : Monotone limit := by
  apply monotone_nat_of_le_succ
  intro s
  have h₁ : Real.sqrt s ≤ Real.sqrt (s+1 : ℕ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ _)
  have h₂ : 1 ≤ Real.sqrt (s+1 : ℕ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos _)
  have h₃ := (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ s).trans
    (pow_le_pow_right₀ h₂ (Nat.le_succ s))
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_succ s)) h₃
    (by positivity) (by positivity)

/-- Same Gram matrices and stopping rule as in Direct.split. -/
def split : ℕ → {n : ℕ} → QMat n → Output n × ℕ
  | 0, n, _ => (GramLoop.identity n, 0)
  | fuel+1, n, G =>
    if n = 0 then (GramLoop.identity n, 0) else
      let x := MeasuredReduction.proposal G
      let M := readTable x.1
      let E := change G M
      let k := RationalSegment.cut (GramData.squares E)
      let child := split fuel (GramData.dualPrefix E k)
      (GramLoop.combine M child.1, x.2 + child.2)

theorem split_eq (fuel : ℕ) (G : QMat n) : (split fuel G).1 = Direct.split fuel G := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    rw [split, Direct.split, MeasuredReduction.proposal_eq]
    split
    · rfl
    · exact congrArg (GramLoop.combine _) (ih _)

theorem split_le (fuel : ℕ) {G : QMat n} (hg : Valid G) :
    ((split fuel G).2 : ℝ) ≤ fuel * limit n := by
  induction fuel generalizing n with
  | zero => simp [split]
  | succ fuel ih =>
    rw [split, MeasuredReduction.proposal_eq]
    split
    · simp only [Nat.cast_zero]
      unfold limit
      positivity
    · let M := readTable (proposal n G)
      let E := change G M
      let k := RationalSegment.cut (GramData.squares E)
      have hk : k ≤ n := Direct.cut_le G hg
      have hv : Valid E := hg.change (GramLoop.accepts_iff.mp
        (ExactReduction.accepted hg)).1
      have hs := ih (hv.child hk)
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((fuel : ℝ) * _)]
      simp only [Nat.cast_add]
      exact add_le_add (localWork_le hg)
        (hs.trans (mul_le_mul_of_nonneg_left (limit_mono hk) (by positivity)))

def changes (d : ℕ) (A : QMat d) (W : QV (d+d)) :
    RationalFrameSum.Change d d × ℕ :=
  let r : Fin (d+d) ≃ Fin d ⊕ Fin d := finSumFinEquiv.symm
  let F := RationalProducts.orderedBasis A W r
  if ∀ i, 0 < W i then
    let x := split (d+d+1) (Fᵀ * F)
    (Program.toChange r x.1, x.2)
  else (Program.pack r 1 d d rfl, 0)

theorem changes_eq (A : QMat d) (W : QV (d+d)) :
    (changes d A W).1 = Direct.changes d A W := by
  simp only [changes, Direct.changes]
  split
  · exact congrArg (Program.toChange _) (split_eq _ _)
  · rfl

theorem limit_even (d : ℕ) : limit (2*d) = 64^(2*d) * ((2*d : ℕ) : ℝ)^d := by
  unfold limit
  rw [pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]

theorem changes_le (A : QMat d) (W : QV (d+d)) :
    (changes d A W).2 ≤ (2*d+1) * (64^(2*d) * (2*d)^d) := by
  let r : Fin (d+d) ≃ Fin d ⊕ Fin d := finSumFinEquiv.symm
  let F := RationalProducts.orderedBasis A W r
  by_cases hw : ∀ i, 0 < W i
  · have hv := Program.gram_valid F (RationalProducts.orderedBasis_det_pos A hw r)
    have he : limit (d+d) = 64^(2*d) * ((2*d : ℕ) : ℝ)^d := by
      rw [← two_mul, limit_even]
    have hs := split_le (d+d+1) hv
    rw [he] at hs
    simp only [changes, if_pos hw]
    have hl : d+d+1 = 2*d+1 := by omega
    rw [hl] at hs ⊢
    exact_mod_cast hs
  · simp only [changes, if_neg hw, zero_le]

end DLog.Measured
