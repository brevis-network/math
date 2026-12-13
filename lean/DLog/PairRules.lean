import DLog.PairModes
import DLog.PairCombine

/-!
# Paired quadrature rules for the frequency evaluator

This module instantiates the rule fields used by `PairCombine`. In particular
neither a mass estimate nor a sparse quadrature error is needed as an input.
The rule is independent of the damping node. Only the values of the real
quadratic sums vary over the two interpolation grids.
-/

noncomputable section

namespace DLog.PairRules

open Finset Real PairProducts PairSparse PairModes PairCombine AnalyticSums
open BallPhase (Task)
open Precision (eps)

variable {X : Type*} {b d n L : ℕ} {S : Finset X} {W : Window d} {χ : X → Lattice d → ℂ}

/-- Use every counted term, with its rational amplitude divided by `I^(d/2)`.
The factor `π^(-d/2)` is supplied once by `sparseValue`. -/
def rule (b : ℕ) (p : Pairing d) (fine : Fin d → Bool) : Rule (QuadIndex b d) d (d / 2) where
  terms := univ
  weight q := scalar q.2
  pair q := toPairs p fine q.2

theorem weight_eq (p : Pairing d) (fine : Fin d → Bool) (q : QuadIndex b d) :
    (rule b p fine).weight q = (numerator q.2 : ℂ) / Complex.I ^ (d / 2) :=
  scalar_eq q.2

theorem rule_count (p : Pairing d) (fine : Fin d → Bool) (hd : d ≤ b) :
    (rule b p fine).terms.card ≤ 2 ^ (7 * cutoff b d) := by
  rw [rule, card_univ]
  exact PairCombine.quad_count hd

/-- The coefficient mass is bounded before any cancellation of repeated
midpoints or opposite signs. -/
theorem rule_mass (p : Pairing d) (fine : Fin d → Bool) (hd : d ≤ b) :
    (∑ q ∈ (rule b p fine).terms, ‖(rule b p fine).weight q‖) ≤ 2 ^ (7 * cutoff b d) :=
  PairCombine.product_mass hd (fun q => scalar q.2) (fun _ _ v => coeff v)
    (fun _ _ => rfl) (fun _ _ => node_mass _)

/-- The exact weighted sum of `Ψ(I)` values is the retained product rule. -/
theorem sparseValue_eq (b : ℕ) (p : Pairing d) (hT : ∀ i, 0 < W.width i)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) (j : DampingIndex L) :
    sparseValue S χ W (rule b p W.fine) j =
      sparseSum b p S W.width W.center W.fine χ (dampingPoint j) := by
  have h := sparseSum_expansion p W.fine b W.center hT (damping_node_ge L j) hχ
  simp only [sparseValue, linearSum, rule, atImaginary, dampingPoint]
  rw [← h, ← mul_assoc, inversePi, Complex.ofReal_pow, Complex.ofReal_inv, ← mul_pow,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr pi_pos.ne'), one_pow, one_mul]

/-- Verification of the sparse error field at every damping point. -/
theorem sparse_error (p : Pairing d) (hn : 0 < n) (hs : Sizes S W.width n b)
    (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) (j : DampingIndex L) :
    ‖atDamping S χ W j - sparseValue S χ W (rule b p W.fine) j‖ ≤
      eps (cutoff b d / 4) := by
  rw [sparseValue_eq b p hs.width_pos hχ]
  exact (H_sparse_error p hn hs W.center W.fine (damping_node_ge L j) hχ).le

theorem rule_valid (p : Pairing d) (hn : 0 < n) (hs : Sizes S W.width n b)
    (hw : ‖W.sign‖ ≤ 1) (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) :
    PairCombine.Valid S χ W (fun _ : DampingIndex (lam b d) => rule b p W.fine)
      n b (cutoff b d) where
  sizes := hs
  sign_le := hw
  count _ := rule_count p _ (hs.dimension.trans hs.bits)
  mass _ := rule_mass p _ (hs.dimension.trans hs.bits)
  sparse := sparse_error p hn hs hχ

section Task

abbrev TaskWindows (T : Task) := GroupIndex T.b T.L → Window T.d

abbrev TaskSamples (T : Task) :=
  GroupIndex T.b T.L → Samples (QuadIndex T.b T.d) (lam T.b T.d) (cutoff T.b T.d)

/-- The exact samples are sums with real quadratic exponents. Both grids
are indexed independently of the window and node choices. -/
def realValues (T : Task) (p : Pairing T.d) (windows : TaskWindows T) : TaskSamples T :=
  fun g j q k => atReal (IntegerBall.ball T.k T.N) (character T) (windows g)
    (toPairs p (windows g).fine q.2) j k

def taskData (T : Task) (p : Pairing T.d) (windows : TaskWindows T)
    (samples : TaskSamples T) : TaskData T where
  windows := windows
  rules g _ := rule T.b p (windows g).fine
  samples := samples

variable {T : Task} (p : Pairing T.d) (windows : TaskWindows T)

/-- The exact node representation and the coefficient mass are consequences
of the explicit rule. The remaining numerical input is pointwise accuracy
on the real grid. -/
theorem conditions (ht : T.Valid) (hd : T.d ≤ T.b)
    (hw : ∀ g i, 0 < (windows g).width i ∧ (windows g).width i ≤ side T.b T.d)
    (hσ : ∀ g, ‖(windows g).sign‖ ≤ 1)
    (hbox : ‖T.target - exactWindows (IntegerBall.ball T.k T.N) (character T) univ windows‖ ≤
      eps (26 * T.b))
    {samples : TaskSamples T}
    (he : ∀ g j q k, ‖realValues T p windows g j q k - samples g j q k‖ ≤
      eps (384 * cutoff T.b T.d)) :
    (taskData T p windows samples).Conditions where
  dimensions := hd
  widths := hw
  signs := hσ
  mass g _ := rule_mass p (windows g).fine hd
  sparse g j := by
    have hs : Sizes (IntegerBall.ball T.k T.N) (windows g).width T.b T.b :=
      ⟨ht.lattice, hd, le_rfl, fun i => (hw g i).1, fun i => (hw g i).2⟩
    exact sparse_error (W := windows g) p ht.bits hs (fun x _ y => (character_norm T x y).le) j
  real_samples g j q _ k := he g j q k
  windows_error := hbox

/-- Error at a single positive frequency, using the actual two-stage
interpolation and all the dyadic rounding operations in `PairCombine`. -/
theorem task_error (ht : T.Valid) (hd : T.d ≤ T.b)
    (hw : ∀ g i, 0 < (windows g).width i ∧ (windows g).width i ≤ side T.b T.d)
    (hσ : ∀ g, ‖(windows g).sign‖ ≤ 1)
    (hbox : ‖T.target - exactWindows (IntegerBall.ball T.k T.N) (character T) univ windows‖ ≤
      eps (26 * T.b))
    {samples : TaskSamples T}
    (he : ∀ g j q k, ‖realValues T p windows g j q k - samples g j q k‖ ≤
      eps (384 * cutoff T.b T.d)) :
    ‖(taskData T p windows samples).estimate - T.target‖ ≤ eps (20 * T.b) :=
  (taskData T p windows samples).error ht (conditions p windows ht hd hw hσ hbox he)

end Task

end DLog.PairRules
