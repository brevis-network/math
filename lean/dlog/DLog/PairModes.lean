import DLog.PairSparseKernel
import DLog.PairWeights

/-!
# From sparse paired rules to sums of quadratic exponentials

The index types are exactly those counted in `PairProducts`. The midpoint,
the two corner choices and the sine sign select an exponential. The previous
rule contributes the opposite coefficient. The factors `π⁻¹` are extracted
once for all pairs. No cancellation is used for the coefficient budget.
-/

namespace DLog.PairModes

open Finset PairProducts PairSparse AnalyticSums

variable {b d j n : ℕ}

/-- All midpoint and coefficient calculations made here are rational. -/
def abscissa (a : Node j) : ℚ :=
  match a.2.2 with
  | .inl i => PairWeights.node (2 ^ 14) (precision j) a.2.1.val i
  | .inr i => PairWeights.node (2 ^ 14) (previous j) a.2.1.val i

/-- The signed rational numerator for a single pair, including subtraction
of the previous rule. The common complex denominator is `π I`. -/
def amplitude (a : Node j) : ℚ :=
  match a.2.2 with
  | .inl i => PairWeights.amplitude (2 ^ 14) (precision j) a.2.1.val i a.1
  | .inr i => -PairWeights.amplitude (2 ^ 14) (previous j) a.2.1.val i a.1

/-- One local choice per pair for a fixed level vector. -/
abbrev Selection (k : Index b d) := (i : Fin (d / 2)) → Node (k i)

def numerator {k : Index b d} (a : Selection k) : ℚ := ∏ i, amplitude (a i)

noncomputable section

open Real

theorem abscissa_pos (a : Node j) : 0 < abscissa a := by
  unfold abscissa
  split <;> exact PairWeights.node_pos (by positivity) _ _

def coeff (a : Node j) : ℂ := (amplitude a : ℂ) / Complex.I

theorem coeff_left (p : PairWeights.Choice) (r : Fin (2 ^ 14)) (i : Fin (precision j)) :
    coeff (j := j) (p, r, .inl i) =
      PairWeights.coefficient (2 ^ 14) (precision j) r.val i p := by
  rw [PairWeights.coefficient_eq]
  rfl

theorem coeff_right (p : PairWeights.Choice) (r : Fin (2 ^ 14)) (i : Fin (previous j)) :
    coeff (j := j) (p, r, .inr i) =
      -PairWeights.coefficient (2 ^ 14) (previous j) r.val i p := by
  rw [PairWeights.coefficient_eq, coeff]
  simp only [amplitude, Rat.cast_neg, neg_div]

/-- Reorder the finite choice set so each rule uses panel, midpoint, sign
order, as in the definition of `PairWeights.expansion`. -/
theorem node_sum {M : Type*} [AddCommMonoid M] (f : Node j → M) :
    (∑ a, f a) =
    (∑ r : Fin (2 ^ 14), ∑ i : Fin (precision j), ∑ p : PairWeights.Choice, f (p, r, .inl i)) +
    (∑ r : Fin (2 ^ 14), ∑ i : Fin (previous j), ∑ p : PairWeights.Choice, f (p, r, .inr i)) := by
  rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, sum_add_distrib]

theorem node_mass (j : ℕ) :
    (∑ a : Node j, ‖coeff a‖) ≤ (2 : ℝ) ^ (5 * precision j) := by
  rw [node_sum]
  simp_rw [coeff_left, coeff_right, norm_neg]
  have h (n : ℕ) :
      (∑ r : Fin (2 ^ 14), ∑ i : Fin n, ∑ p : PairWeights.Choice,
        ‖PairWeights.coefficient (2 ^ 14) n r.val i p‖) = PairWeights.mass (2 ^ 14) n :=
    Fin.sum_univ_eq_sum_range (fun r => ∑ i : Fin n, ∑ p : PairWeights.Choice,
      ‖PairWeights.coefficient (2 ^ 14) n r i p‖) (2 ^ 14)
  rw [h, h]
  exact PairWeights.level_mass_le j

/-- A signed exponential at the chosen midpoint. -/
def atNode (a : Node j) (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) : ℂ :=
  PairWeights.choiceMode ε z₁ z₂ x₀ x₁ y₀ y₁ (abscissa a) a.1

theorem node_expansion (j : ℕ) (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) :
    (∑ a : Node j, coeff a * atNode a ε z₁ z₂ x₀ x₁ y₀ y₁) =
      (π : ℂ) * (increment
        (fun l => PairKernel.pairedRule (precision l) ε z₁ z₂ x₀ x₁ y₀ y₁) j : ℂ) := by
  have hf (n : ℕ) :
      (∑ r : Fin (2 ^ 14), ∑ i : Fin n, ∑ p : PairWeights.Choice,
        PairWeights.coefficient (2 ^ 14) n r.val i p *
          PairWeights.choiceMode ε z₁ z₂ x₀ x₁ y₀ y₁ (PairWeights.node (2 ^ 14) n r.val i) p) =
        PairWeights.expansion (2 ^ 14) n ε z₁ z₂ x₀ x₁ y₀ y₁ :=
    Fin.sum_univ_eq_sum_range (fun r => ∑ i : Fin n, ∑ p : PairWeights.Choice,
      PairWeights.coefficient (2 ^ 14) n r i p *
        PairWeights.choiceMode ε z₁ z₂ x₀ x₁ y₀ y₁ (PairWeights.node (2 ^ 14) n r i) p)
      (2 ^ 14)
  rw [node_sum]
  simp only [coeff_left, coeff_right, atNode, abscissa, neg_mul, sum_neg_distrib]
  rw [hf, hf, ← sub_eq_add_neg]
  refine (PairWeights.increment_eq j ε z₁ z₂ x₀ x₁ y₀ y₁).trans ?_
  cases j with
  | zero =>
    have hz : PairKernel.pairedRule 0 ε z₁ z₂ x₀ x₁ y₀ y₁ = 0 := by
      simp [PairKernel.pairedRule, PairKernel.quadrature]
    rw [PairWeights.previous, if_pos rfl, hz, sub_zero, increment]
    rfl
  | succ j =>
    rw [PairWeights.previous, if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one, increment]
    rfl

section Products

variable {k : Index b d}

def scalar (a : Selection k) : ℂ := ∏ i, coeff (a i)

theorem scalar_eq (a : Selection k) :
    scalar a = (numerator a : ℂ) / Complex.I ^ (d / 2) := by
  rw [scalar, numerator, Rat.cast_prod]
  simp only [coeff, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]

end Products

section Quadratic

variable {k : Index b d} (p : Pairing d) (fine : Fin d → Bool)

/-- The upper-endpoint flags are transported back to the original axes
using the inverse pairing. All signed products share the same phase parameter. -/
def toPairs (a : Selection k) : Pairs d (d / 2) where
  index := p
  fine := fine
  upper t := Sum.elim (fun i => (a i).1.1) (fun i => (a i).1.2.1) (p.symm t)
  node i := abscissa (a i)
  sign i := PairWeights.sign (a i).1.2.2
  sign_le i := by
    cases (a i).1.2.2 <;> simp [PairWeights.sign]

variable (z : Fin d → ℝ) (ε : ℝ)

theorem left_eq (a : Selection k) (i : Fin (d / 2)) :
    (toPairs p fine a).left z i =
      if (a i).1.1 then z (p (.inl i)) else
        lowerArgument (fine (p (.inl i))) (z (p (.inl i))) := by
  simp [Pairs.left, Pairs.argument, toPairs]

theorem right_eq (a : Selection k) (i : Fin (d / 2)) :
    (toPairs p fine a).right z i =
      if (a i).1.2.1 then z (p (.inr i)) else
        lowerArgument (fine (p (.inr i))) (z (p (.inr i))) := by
  simp [Pairs.right, Pairs.argument, toPairs]

/-- The midpoint mode at one of the pairs in an entire selection. -/
def localMode (i : Fin (d / 2)) (a : Node j) : ℂ :=
  let l := p (.inl i)
  let r := p (.inr i)
  atNode a ε (z l) (z r) (lowerArgument (fine l) (z l)) (z l)
    (lowerArgument (fine r) (z r)) (z r)

private def localDiagonal (P : Pairs d (d / 2)) (i : Fin (d / 2)) : ℝ :=
  ε * (z (p (.inl i)) ^ 2 + z (p (.inr i)) ^ 2) +
    Plackett.A (P.node i) ^ 2 * (P.left z i ^ 2 + P.right z i ^ 2)

private def localCross (P : Pairs d (d / 2)) (i : Fin (d / 2)) : ℝ :=
  2 * P.sign i * Plackett.A (P.node i) * Plackett.B (P.node i) * P.left z i * P.right z i

private theorem local_exp (a : Selection k) (i : Fin (d / 2)) :
    localMode p fine z ε i (a i) =
      (exp (-π * localDiagonal p z ε (toPairs p fine a) i) : ℂ) *
      Complex.exp ((π : ℂ) * Complex.I * (localCross z (toPairs p fine a) i : ℂ)) := by
  simp only [localMode, atNode, PairWeights.choiceMode]
  rw [← left_eq p fine z a i, ← right_eq p fine z a i, PairWeights.mode_as_exp,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  unfold localDiagonal localCross Plackett.phase
  congr 1
  push_cast
  simp only [toPairs, Complex.ofReal_ratCast]
  ring

/-- The quadratic exponential in `Ψ(I)` before multiplication by the character. -/
def oscillator (z : Fin d → ℝ) (ε : ℝ) (P : Pairs d (d / 2)) : ℂ :=
  (exp (-π * P.diagonalForm ε z) : ℂ) *
    Complex.exp ((π : ℂ) * Complex.I * (P.crossForm z : ℂ))

/-- Equalities of the exponents are proved before applying the complex
exponential, so there is no choice of a logarithm or a phase branch. -/
theorem mode_product (a : Selection k) :
    (∏ i, localMode p fine z ε i (a i)) = oscillator z ε (toPairs p fine a) := by
  have hd (P : Pairs d (d / 2)) :
      (∑ i, localDiagonal p z ε P i) = P.diagonalForm ε z := by
    unfold localDiagonal Pairs.diagonalForm
    rw [sum_add_distrib, ← mul_sum, sum_pairs p (fun i => z i ^ 2)]
  simp_rw [local_exp p fine z ε a]
  rw [prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, ← mul_sum, hd,
    ← Complex.exp_sum, ← mul_sum, ← Complex.ofReal_sum]
  rfl

theorem local_expansion (k : Index b d) (i : Fin (d / 2)) :
    (π : ℂ) * (increment (rules p fine z ε i) (k i) : ℂ) =
      ∑ a : Node (k i), coeff a * localMode p fine z ε i a := by
  let l := p (.inl i)
  let r := p (.inr i)
  exact (node_expansion (k i) ε (z l) (z r) (lowerArgument (fine l) (z l)) (z l)
    (lowerArgument (fine r) (z r)) (z r)).symm

/-- Exact product expansion for one fixed multi-index. -/
theorem term_expansion (k : Index b d) :
    (π : ℂ) ^ (d / 2) * (term (rules p fine z ε) k : ℂ) =
      ∑ a : Selection k, scalar a * oscillator z ε (toPairs p fine a) := by
  calc
    _ = ∏ i, (π : ℂ) * (increment (rules p fine z ε i) (k i) : ℂ) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, term, Complex.ofReal_prod]
    _ = ∏ i, ∑ a : Node (k i), coeff a * localMode p fine z ε i a :=
      prod_congr rfl fun i _ => local_expansion p fine z ε k i
    _ = _ := by
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [prod_mul_distrib, mode_product p fine z ε a]
      rfl

end Quadratic

section Lattice

variable {X : Type*} {T : Fin d → ℝ} {ε : ℝ}

theorem norm_oscillator (z : Fin d → ℝ) (ε : ℝ) (P : Pairs d (d / 2)) :
    ‖oscillator z ε P‖ = exp (-π * P.diagonalForm ε z) := by
  have he : (π : ℂ) * Complex.I * (P.crossForm z : ℂ) =
      ((π * P.crossForm z : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [oscillator, norm_mul, he, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (exp_pos _)]

/-- Each expanded mode is controlled by the diagonal lattice Gaussian,
without appealing to cancellation among the eight signs. -/
theorem mode_summable (e : Fin d → ℝ) (P : Pairs d (d / 2))
    (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) {c : Lattice d → ℂ} (hc : ∀ y, ‖c y‖ ≤ 1) :
    Summable (fun y => c y * oscillator (coord T e y) ε P) := by
  apply (Poisson.hasSum_sample hT e).summable.of_norm_bounded
  intro y
  rw [norm_mul, norm_oscillator]
  refine (mul_le_of_le_one_left (exp_nonneg _) (hc y)).trans ?_
  apply exp_le_exp.mpr
  have h := P.diagonal_lower T e hε y
  have hl : energy T e y ≤ P.diagonal T e ε y := by linarith [energy_nonneg T e y]
  exact mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr pi_pos.le)

theorem oscillator_sum (S : Finset X) (T e : Fin d → ℝ) (χ : X → Lattice d → ℂ)
    (ε : ℝ) (P : Pairs d (d / 2)) :
    Ψ S χ (P.diagonal T e ε) (P.cross T e) Complex.I =
      ∑ x ∈ S, ∑' y, χ x y * oscillator (coord T e y) ε P := by
  rw [Ψ_I]
  simp only [oscillator, Pairs.diagonal, Pairs.cross, mul_assoc]

variable (p : Pairing d) (fine : Fin d → Bool)

theorem lattice_expansion (e : Fin d → ℝ) (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε)
    {c : Lattice d → ℂ} (hc : ∀ y, ‖c y‖ ≤ 1) (k : Index b d) :
    (π : ℂ) ^ (d / 2) *
      (∑' y, c y * (term (rules p fine (coord T e y) ε) k : ℂ)) =
    ∑ a : Selection k, scalar a *
      (∑' y, c y * oscillator (coord T e y) ε (toPairs p fine a)) := by
  let f (a : Selection k) (y : Lattice d) :=
    scalar a * (c y * oscillator (coord T e y) ε (toPairs p fine a))
  have hf (a : Selection k) (_ : a ∈ univ) : Summable (f a) :=
    (mode_summable e _ hT hε hc).mul_left _
  calc
    _ = ∑' y, ∑ a : Selection k, f a y := by
      rw [← tsum_mul_left]
      refine tsum_congr fun y => ?_
      rw [mul_left_comm, term_expansion, mul_sum]
      exact sum_congr rfl fun a _ => mul_left_comm _ _ _
    _ = _ := by
      rw [Summable.tsum_finsetSum hf]
      exact sum_congr rfl fun a _ => (mode_summable e (toPairs p fine a) hT hε hc).tsum_mul_left _

/-- A level vector expands into the exact set of choices counted by
`PairProducts.fixedCount`. -/
theorem levelSum_expansion (e : Fin d → ℝ) (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε)
    {S : Finset X} {χ : X → Lattice d → ℂ} (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1)
    (k : Index b d) :
    (π : ℂ) ^ (d / 2) * levelSum p S T e fine χ ε k =
    ∑ a : Selection k, scalar a * Ψ S χ
      ((toPairs p fine a).diagonal T e ε) ((toPairs p fine a).cross T e) Complex.I := by
  simp only [levelSum, oscillator_sum, mul_sum]
  rw [sum_comm (s := univ) (t := S)]
  exact sum_congr rfl fun x hx => lattice_expansion p fine e hT hε (hχ x hx) k

/-- Summing over the dependent `QuadIndex` retains every predecessor sign
and every occurrence of a repeated midpoint. -/
theorem sparseSum_expansion (b : ℕ) (e : Fin d → ℝ) (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε)
    {S : Finset X} {χ : X → Lattice d → ℂ} (hχ : ∀ x ∈ S, ∀ y, ‖χ x y‖ ≤ 1) :
    (π : ℂ) ^ (d / 2) * sparseSum b p S T e fine χ ε =
    ∑ q : QuadIndex b d, scalar q.2 * Ψ S χ
      ((toPairs p fine q.2).diagonal T e ε) ((toPairs p fine q.2).cross T e) Complex.I := by
  rw [sparseSum, mul_sum, Fintype.sum_sigma,
    sum_subtype (retained b d) (p := fun k => k ∈ retained b d) (fun _ => Iff.rfl)]
  exact sum_congr rfl fun k _ => levelSum_expansion p fine e hT hε hχ k.val

end Lattice

end

end DLog.PairModes
