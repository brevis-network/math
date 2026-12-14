import BinaryCM.Periods
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Period lattices of index two and homotheties

Reindexing the defining convergent series respects even the values assigned to
`℘` at lattice points. We keep the two terms of each summand together throughout.
-/

noncomputable section
namespace BinaryCM

variable {L M : PeriodPair} {T μ : ℂ}

/-- The original lattice lies in the enlarged one. -/
theorem Step.le (h : Step L M T) : L.lattice ≤ M.lattice :=
  fun z hz ↦ (h.2.2 z).mpr (.inl hz)

/-- Every regular parameter of the quotient is regular for the original lattice. -/
theorem Step.notMem_left (h : Step L M T) {z : ℂ} (hz : z ∉ M.lattice) :
    z ∉ L.lattice :=
  fun hL ↦ hz (h.le hL)

/-- Membership in the second coset can also be tested by adding the half-period. -/
theorem Step.mem_iff_add (h : Step L M T) (z : ℂ) :
    z ∈ M.lattice ↔ z ∈ L.lattice ∨ z + T ∈ L.lattice := by
  rw [h.2.2 z]
  apply or_congr_right
  constructor
  · intro hz
    rw [show z + T = z - T + 2 * T by ring]
    exact L.lattice.add_mem hz h.2.1
  · intro hz
    rw [show z - T = z + T - 2 * T by ring]
    exact L.lattice.sub_mem hz h.2.1

private def Step.cosets (h : Step L M T) : L.lattice ⊕ L.lattice ≃ M.lattice :=
  Equiv.ofBijective
    (Sum.elim (fun a ↦ ⟨a.1, (h.2.2 _).mpr (.inl a.2)⟩)
      (fun a ↦ ⟨a.1 - T, (h.mem_iff_add _).mpr (.inr (by simp))⟩)) (by
    have disjoint (a b : L.lattice) (e : a.1 = b.1 - T) : False := by
      apply h.1
      rw [show T = b.1 - a.1 by rw [e, sub_sub_cancel]]
      exact L.lattice.sub_mem b.2 a.2
    constructor
    · intro a b e
      have he := congrArg Subtype.val e
      cases a <;> cases b
      · exact congrArg Sum.inl (Subtype.ext he)
      · exact (disjoint _ _ he).elim
      · exact (disjoint _ _ he.symm).elim
      · exact congrArg Sum.inr (Subtype.ext (sub_left_inj.mp (show _ - T = _ - T from he)))
    · intro z
      rcases (h.mem_iff_add z).mp z.2 with hz | hz
      · exact ⟨.inl ⟨z.1, hz⟩, rfl⟩
      · refine ⟨.inr ⟨z.1 + T, hz⟩, Subtype.ext ?_⟩
        exact add_sub_cancel_right _ _)

/-- Splitting the lattice sum over the two cosets gives the index-two formula. -/
theorem Step.x_sum (h : Step L M T) (z : ℂ) :
    x M z = x L z + x L (z + T) - x L T := by
  rw [add_sub_assoc]
  apply (M.hasSum_weierstrassP z).unique
  apply h.cosets.hasSum_iff.mp
  refine HasSum.sum (L.hasSum_weierstrassP z) ?_
  apply ((L.hasSum_weierstrassP (z + T)).sub (L.hasSum_weierstrassP T)).congr_fun
  intro l
  change 1 / (z - (l.1 - T)) ^ 2 - 1 / (l.1 - T) ^ 2 =
    (1 / (z + T - l.1) ^ 2 - 1 / l.1 ^ 2) - (1 / (T - l.1) ^ 2 - 1 / l.1 ^ 2)
  rw [sub_sq_comm l.1 T, show z - (l.1 - T) = z + T - l.1 by ring]
  abel

private def Scale.mulEquiv (h : Scale L M μ) : M.lattice ≃ L.lattice where
  toFun z := ⟨μ * z.1, (h.2 _).mp z.2⟩
  invFun z := ⟨z.1 / μ, (h.2 _).mpr (by rw [mul_div_cancel₀ _ h.1]; exact z.2)⟩
  left_inv z := Subtype.ext (mul_div_cancel_left₀ _ h.1)
  right_inv z := Subtype.ext (mul_div_cancel₀ _ h.1)

/-- The homothety of lattices by `μ⁻¹` induces the weight-two scaling of `℘`. -/
theorem Scale.x_eq (h : Scale L M μ) (z : ℂ) :
    x M z = μ ^ 2 * x L (μ * z) := by
  apply (M.hasSum_weierstrassP z).unique
  apply (h.mulEquiv.hasSum_iff.mpr ((L.hasSum_weierstrassP (μ * z)).mul_left (μ ^ 2))).congr_fun
  intro l
  change 1 / (z - l.1) ^ 2 - 1 / l.1 ^ 2 =
    μ ^ 2 * (1 / (μ * z - μ * l.1) ^ 2 - 1 / (μ * l.1) ^ 2)
  rw [← mul_sub, mul_sub (μ ^ 2)]
  simp only [mul_pow, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 h.1),
    one_mul]

/-- The horizontal coordinate depends only on the lattice. -/
theorem x_eq_of_lattice_eq (h : L.lattice = M.lattice) : x L = x M := by
  unfold x PeriodPair.weierstrassP
  rw [h]

/-- The vertical coordinate also depends only on the lattice. -/
theorem y_eq_of_lattice_eq (h : L.lattice = M.lattice) : y L = y M := by
  unfold y PeriodPair.derivWeierstrassP
  rw [h]

end BinaryCM
