import DLog.Recover
import DLog.Auxiliary
import DLog.DigitBoxes

/-!
# From frequency estimates to the least discrete logarithm

We treat both whole-prefix and per-box frequency sums. The negative
weight transform is independent of the prefix. Each error is measured before
multiplying the two factors.
-/

namespace DLog.Recover

open Finset DLog.FiniteField DLog.Auxiliary DLog.Fourier

variable {p r d U : ℕ} {rs : List ℕ}

noncomputable def tolerance (p r : ℕ) : ℝ := ((2 : ℝ) ^ (20 * bits p r))⁻¹

/-- The signed rounded integer is reduced in the residue ring before taking
its least nonnegative representative. -/
noncomputable def residue (F : ℕ → ℕ → ℂ) (S : ℕ → ℕ → ℕ → ℂ) (U r : ℕ) : ℕ :=
  (round (average (r - 1) (fun t => F r t * S U r t)).re : ZMod r).val

variable (g h : (ZMod p)ˣ) {F : ℕ → ℕ → ℂ} {S : ℕ → ℕ → ℕ → ℂ}

theorem residue_modEq (hU : U < p) (hr : Nat.Prime r)
    (hv : Valid g h d (radix p d) r)
    (hF : ∀ t ∈ range (r - 1), ‖F r t - factorF (generator r) t‖ ≤ tolerance p r)
    (hS : ∀ t ∈ range (r - 1),
      ‖S U r t - prefixS g h U d (radix p d) (generator r)
        (digit (radix p d)) (digit (radix p d)) t‖ ≤ tolerance p r) :
    residue F S U r ≡ lift g h d U [MOD r] := by
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨hb, hp, hr'⟩ := bits_bounds p r
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [residue, ZMod.natCast_zmod_val]
  exact recover_liftedSum g h (digit (radix p d)) (digit (radix p d)) hv
    (generator r) (generator_spec r) hb hp hr' hU hF hS

/-- The analytic hypotheses concern only the two frequency estimates. The
choice of generator, local rounding, CRT, normalization and bisection are
all included in the statement. -/
theorem solve_from_factors [Fact p.Prime] (hd : 0 < d) (hnd : rs.Nodup)
    (hr : ∀ r ∈ rs, Nat.Prime r) (hsize : modulusCount p d ≤ rs.length)
    (hv : ∀ r ∈ rs, Valid g h d (radix p d) r)
    (hF : ∀ r ∈ rs, ∀ t ∈ range (r - 1),
      ‖F r t - factorF (generator r) t‖ ≤ tolerance p r)
    (hS : ∀ U < p, ∀ r ∈ rs, ∀ t ∈ range (r - 1),
      ‖S U r t - prefixS g h U d (radix p d) (generator r)
        (digit (radix p d)) (digit (radix p d)) t‖ ≤ tolerance p r) :
    match solve p rs (residue F S) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  solve_correct g h hd hnd hr hsize fun U hU r hmem =>
    residue_modEq g h hU (hr r hmem) (hv r hmem) (hF r hmem) (hS U hU r hmem)

/-! ## Rounding separately for each nonempty digit box -/

open DLog.DigitBoxes

/-- Identify nonempty boxes by two digit tests, without constructing their points. -/
def indices (p d U : ℕ) : Finset (Fin d × Fin d) :=
  univ.filter fun k =>
    digit (radix p d) U k.1.val ≠ 0 ∧ digit (radix p d) (p - 1) k.2.val ≠ 0

theorem indices_eq (p d U : ℕ) :
    indices p d U = activePairs d (radix p d) U (p - 1) := by
  have hB : 0 < radix p d := by unfold radix; positivity
  ext k
  simp [indices, activePairs, pairBox, nonempty_iff_ne_empty, product_eq_empty,
    box_empty_iff hB]

/-- Exact positive-frequency factor on one pair of digit boxes. -/
noncomputable def boxFactor (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t : ℕ) : ℂ :=
  factorS g h d (radix p d) (generator r) (pairBox (radix p d) U (p - 1) k)
    (fun z => extend z.1) (fun z => extend z.2) t

/-- Round each box average independently, then sum inside the small field. -/
noncomputable def boxResidue (p : ℕ) (F : ℕ → ℕ → ℂ)
    (T : ℕ → ℕ → Fin d × Fin d → ℕ → ℂ) (U r : ℕ) : ℕ :=
  (∑ k ∈ indices p d U,
    (round (average (r - 1) (fun t => F r t * T U r k t)).re : ZMod r)).val

variable {T : ℕ → ℕ → Fin d × Fin d → ℕ → ℂ}

private theorem pairBox_card_le (hd : 0 < d) (hU : U < p)
    {k : Fin d × Fin d} (hk : k ∈ activePairs d (radix p d) U (p - 1))
    (hp : p ≤ 2 ^ bits p r) :
    (pairBox (radix p d) U (p - 1) k).card ≤ 2 ^ (2 * bits p r) := by
  have hB : 0 < radix p d := by unfold radix; positivity
  have hcap := radix_covers p hd
  have hM : p - 1 < p := by omega
  have hle := single_le_sum
    (f := fun j => (pairBox (radix p d) U (p - 1) j).card) (fun _ _ => Nat.zero_le _) hk
  rw [sum_card_active_pairs hB (hU.trans_le hcap) (hM.trans_le hcap)] at hle
  rw [two_mul, pow_add]
  exact hle.trans (Nat.mul_le_mul (hU.le.trans hp) (hM.le.trans hp))

theorem boxResidue_modEq (hd : 0 < d) (hU : U < p) (hr : Nat.Prime r)
    (hv : Valid g h d (radix p d) r)
    (hF : ∀ t ∈ range (r - 1), ‖F r t - factorF (generator r) t‖ ≤ tolerance p r)
    (hT : ∀ k ∈ indices p d U, ∀ t ∈ range (r - 1),
      ‖T U r k t - boxFactor g h U r k t‖ ≤ tolerance p r) :
    boxResidue p F T U r ≡ lift g h d U [MOD r] := by
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨hb, hp, hr'⟩ := bits_bounds p r
  have hdecomp := radix_liftedSum_active_pairs g h hU hd
  dsimp only at hdecomp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [boxResidue, ZMod.natCast_zmod_val, indices_eq]
  rw [indices_eq] at hT
  unfold lift
  dsimp only
  rw [hdecomp, Nat.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  exact recover_box (F := F r) (S := T U r k) (b := bits p r) g h
    (pairBox (radix p d) U (p - 1) k) (fun z => extend z.1) (fun z => extend z.2)
    hv (generator r) (generator_spec r) hb hr' (pairBox_card_le hd hU hk hp) hF (hT k hk)

/-- Independent errors of size `2^(-20b)` per factor and per nonempty box
suffice. The number of boxes does not enter the precision requirement. -/
theorem solve_from_boxes [Fact p.Prime] (hd : 0 < d) (hnd : rs.Nodup)
    (hr : ∀ r ∈ rs, Nat.Prime r) (hsize : modulusCount p d ≤ rs.length)
    (hv : ∀ r ∈ rs, Valid g h d (radix p d) r)
    (hF : ∀ r ∈ rs, ∀ t ∈ range (r - 1),
      ‖F r t - factorF (generator r) t‖ ≤ tolerance p r)
    (hT : ∀ U < p, ∀ r ∈ rs, ∀ k ∈ indices p d U, ∀ t ∈ range (r - 1),
      ‖T U r k t - boxFactor g h U r k t‖ ≤ tolerance p r) :
    match solve p rs (boxResidue p F T) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  solve_correct g h hd hnd hr hsize fun U hU r hmem =>
    boxResidue_modEq g h hd hU (hr r hmem) (hv r hmem) (hF r hmem) (hT U hU r hmem)

end DLog.Recover
