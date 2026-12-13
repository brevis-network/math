import DLog.Polyspace.ContinuousWindow
import DLog.Polyspace.PrefixBlocks
import DLog.Stream

/-!
# From continuous Gaussian integrals to the least discrete logarithm

'boxValue' is the continuous expression in the paper before numerical
integration. 'estimate' rounds its exact mathematical value on a dyadic
grid and is noncomputable. Its correctness theorem has no accuracy
hypothesis. The refinement theorem allows any rational implementation
with the given error relative to these integrals. The polynomial-space
evaluation and the bit cost of attaining that error are proved in the paper.

For prime fields we construct the prime stream from the inputs. For
extensions we retain the local block certificates in PrefixBlocks.Plan.
-/

namespace DLog.ContinuousSolver

open Finset Matrix DLog.DigitPhase
open DLog.RationalInput (value)
open DLog.Precision (eps eps_anti scale_eps_le)
open PrefixBlocks (Input Plan Task)
open scoped BigOperators

noncomputable section

variable {p m d : ℕ} {I : Input p m}

/-- The continuous representation on the retained grid, before lattice truncation or rounding. -/
def integral {D : ℕ} (b : ℕ) (z : Fin D → ℤ) (L : Fin D → ℕ) (χ : (Fin D → ℤ) → ℂ) : ℂ :=
  ContinuousWindow.truncated z χ (ContinuousWindow.retained
    (ContinuousWindow.gridWidth b D) (b := b) (length := L))

/-- A rational pair on the grid with denominator 2^k. This definition
uses exact real floors and serves as a specification. -/
def down (k : ℕ) (z : ℂ) : ℚ × ℚ :=
  ((Precision.numerator k z.re : ℚ) / 2^k, (Precision.numerator k z.im : ℚ) / 2^k)

theorem value_down (k : ℕ) (z : ℂ) :
    value (down k z) = Precision.rounded k z := by
  apply Complex.ext <;> simp only [value, down, Precision.rounded, Precision.decode,
    Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add] <;> push_cast <;> rfl

theorem down_error {b : ℕ} (hb : 1 ≤ b) (z : ℂ) :
    ‖value (down (24*b) z) - z‖ ≤ eps (22*b) := by
  rw [value_down, norm_sub_rev]
  refine (Precision.rounded_error _ _).le.trans ?_
  simpa only [pow_one] using scale_eps_le (i := 1) (j := 24*b) (k := 22*b) (by omega)

/-- The extra slack isolates the real approximation theorem from the
outer arithmetic. The implementation can round in either direction. -/
theorem round_bound {b : ℕ} (hb : 1 ≤ b) {x y z : ℂ}
    (h₁ : ‖x - y‖ ≤ eps (22*b)) (h₂ : ‖z - y‖ ≤ eps (24*b)) :
    ‖x - z‖ ≤ ((2 : ℝ)^(20*b))⁻¹ := by
  have h := (norm_sub_le_norm_sub_add_norm_sub x y z).trans
    (add_le_add h₁ ((norm_sub_rev y z).le.trans (h₂.trans
      (eps_anti (show 22*b ≤ 24*b by omega)))))
  rw [← two_mul] at h
  have h' : 2 * eps (22*b) ≤ eps (20*b) := by
    simpa only [pow_one] using scale_eps_le (i := 1) (j := 22*b) (k := 20*b) (by omega)
  simpa only [eps, one_div, inv_pow] using h.trans h'

/-- A phase on the joined integer lattice, with the exact rational
matrix and linear term produced by the scalar reduction. -/
def character (T : Task d) :=
  WindowTheta.phase (fun i j => (T.A i j : ℝ)) (fun j => (T.c j : ℝ))

def boxValue (T : Task d) : ℂ :=
  integral T.b (corner T.B T.u T.v T.k) (lengths T.B T.u T.v T.k) (character T)

def estimate (T : Task d) : ℚ × ℚ := down (24*T.b) (boxValue T)

theorem target_eq (T : Task d) :
    T.target = ∑ x ∈ Fintype.piFinset (sides T.B T.u T.v T.k), character T x := by
  rw [← joined_box, sum_image join_injective.injOn]
  apply sum_congr rfl
  intro x _
  simp only [character, join, WindowTheta.phase, Fin.append_left, Fin.append_right]
  simp [Poisson.e, PrefixBlocks.Task.phase, dotProduct, mulVec]

theorem integral_error (T : Task d) (hT : T.Valid) :
    ‖T.target - boxValue T‖ ≤ eps (24*T.b) := by
  have hl : ∀ i, 0 < lengths T.B T.u T.v T.k i := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨l,u,h,_,he⟩ := (hT.sides i).1
      simp only [lengths, Fin.append_left, sideLength_eq, he, Nat.card_Ico]
      omega
    | right i =>
      obtain ⟨l,u,h,_,he⟩ := (hT.sides i).2
      simp only [lengths, Fin.append_right, sideLength_eq, he, Nat.card_Ico]
      omega
  have hd := hT.dimension.2
  rw [target_eq]
  have hd' := hT.dimension.1
  have ha := ContinuousWindow.grid_prefix (b := T.b) (corner T.B T.u T.v T.k) hl
    (by omega) (by omega) ((volume _ _ _ _).le.trans hT.volume) (character T)
    (fun x => (WindowTheta.phase_norm _ _ x).le)
  refine ha.trans ?_
  have hΛ := Precision.base_le_bits T.b (d+d)
  have ht : eps (100 * Precision.bits T.b (d+d)) ≤ eps (26*T.b) := eps_anti (by omega)
  refine (add_le_add le_rfl ht).trans ?_
  rw [← two_mul]
  simpa only [pow_one] using
    scale_eps_le (i := 1) (j := 26*T.b) (k := 24*T.b) (by omega)

/-- A local implementation may approximate the integrals instead of
performing exact real rounding. Only valid rectangles are queried. -/
def Refines (S : Task d → ℚ × ℚ) : Prop :=
  ∀ T : Task d, T.Valid → ‖value (S T) - boxValue T‖ ≤ eps (22*T.b)

theorem estimate_refines : Refines (estimate (d := d)) :=
  fun _ hT => down_error (hT.dimension.1.trans hT.dimension.2) _

theorem refines_close {S : Task d → ℚ × ℚ} (hS : Refines S) (T : Task d) (hT : T.Valid) :
    T.Close (S T) :=
  round_bound (hT.dimension.1.trans hT.dimension.2) (hS T hT) (integral_error T hT)

theorem extension_refinement [Fact p.Prime] (P : Plan I) (hp : P.Usable) (fit : I.Fits)
    {S : Task I.d → ℚ × ℚ} (hS : Refines S) :
    I.Correct (PrefixBlocks.solve P S) :=
  PrefixBlocks.solve_from_boxes P hp fit (refines_close hS)

/-- No analytic-estimator hypothesis for the continuous specification. -/
theorem extension_correct [Fact p.Prime] (P : Plan I) (hp : P.Usable) (fit : I.Fits) :
    I.Correct (PrefixBlocks.solve P estimate) :=
  extension_refinement P hp fit estimate_refines

section PrimeField

open DLog.Auxiliary (bits reducedA reducedC generator)
open DLog.FiniteField (radix)
open DLog.PrimeTable (table table_spec)

/-- The data sent to the continuous sum for a given prime, box and frequency. -/
def request (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t : ℕ) : Task d where
  b := bits p r
  B := radix p d
  u := U
  v := p - 1
  k := k
  A := reducedA g d (radix p d) (generator r) t
  c := reducedC h d (radix p d) (generator r) t

theorem request_target (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t : ℕ) :
    (request g h U r k t).target = Pipeline.rationalBox g h U r k t := by
  rw [target_eq, rationalBox_eq]
  rfl

theorem request_valid (g h : (ZMod p)ˣ) {U r : ℕ} [Fact r.Prime]
    (hd : 0 < d) (hup : d ≤ Nat.clog 2 p) (hU : U < p)
    {k : Fin d × Fin d} (hk : k ∈ Recover.indices p d U) (t : ℕ) :
    (request g h U r k t).Valid := by
  rw [Recover.indices_eq] at hk
  have hB : 0 < radix p d := by unfold radix; positivity
  have hcov := FiniteField.radix_covers p hd
  have hbud : radix p d ^ d ≤ 2 ^ (2 * bits p r) := by
    have h := LatticeRecovery.radix_budget r hd hup
    rw [pow_add, ← sq, show 4 * bits p r = 2 * bits p r * 2 by omega, pow_mul] at h
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) h
  obtain ⟨_,_,hr⟩ := Auxiliary.bits_bounds p r
  have hpos := Auxiliary.order_pos r
  refine ⟨⟨hd, hup.trans (Nat.le_add_right _ _)⟩, hB, hbud,
    ⟨hU.trans_le hcov, (show p - 1 < p by omega).trans_le hcov⟩,
    DigitBoxes.activePairs_side_intervals hB hk, ?_, ?_⟩
  · have hv := LatticeRecovery.volume_bound hd hU r k hk
    rw [volume] at hv
    exact hv
  · refine ⟨r - 1, hpos, (Nat.sub_le r 1).trans hr, ?_, ?_⟩
    · intro i j
      exact ⟨_, Nat.mod_lt (t * Auxiliary.A g (radix p d) (generator r) i j) hpos, rfl⟩
    · intro j
      exact ⟨_, Nat.mod_lt (t * Auxiliary.c h (radix p d) (generator r) j) hpos, rfl⟩

/-- The auxiliary prime scan and its negative transforms are the rational
algorithms in DLog. The positive transform is a replaceable local routine. -/
def search (g h : (ZMod p)ˣ) (d : ℕ) (S : Task d → ℚ × ℚ) : Option ℕ :=
  let T := fun U r k t => S (request g h U r k t)
  let F := RationalInput.transform (Exponentials.negativeRoot p)
  PrimeStream.solve g h d (RationalInput.residues p F T)

theorem search_correct [Fact p.Prime] (g h : (ZMod p)ˣ)
    (hd : 0 < d) (hup : d ≤ Nat.clog 2 p)
    {S : Task d → ℚ × ℚ} (hS : Refines S) :
    match search g h d S with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  unfold search
  dsimp only
  rw [PrimeStream.solve_eq]
  apply RationalInput.solve_rational_correct g h hd
  · exact fun r _ t _ u _ => Exponentials.negativeRoot_error p r t u
  · intro U hU r hr k hk t _
    let _ : Fact r.Prime := ⟨((table_spec g h d).2.2 r hr).1⟩
    have he := refines_close hS _ (request_valid g h (r := r) hd hup hU hk t)
    rw [PrefixBlocks.Task.Close, request_target] at he
    exact he

/-- The exact continuous specification at the coefficient-3 dimension. -/
def prime (g h : (ZMod p)ˣ) : Option ℕ :=
  if p = 2 then some 0 else search g h (Cost.dimension (Nat.clog 2 p) 3) estimate

/-- A prime-field theorem depending only on primality and the two units. -/
theorem prime_correct [Fact p.Prime] (g h : (ZMod p)ˣ) :
    match prime g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  by_cases hp : p = 2
  · have he : prime g h = Solver.solve g h := by
      rw [prime, Solver.solve, if_pos hp, if_pos hp]
    rw [he]
    exact Solver.solve_correct g h
  · have hp' : 3 ≤ p := by
      have := (Fact.out : p.Prime).two_le
      omega
    rw [prime, if_neg hp]
    obtain ⟨hd, hu⟩ := Cost.dimension_bounds (LatticeRecovery.big_enough hp') 3
    exact search_correct g h hd hu estimate_refines

end PrimeField

end

end DLog.ContinuousSolver
