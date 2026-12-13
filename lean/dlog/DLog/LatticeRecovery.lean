import DLog.DigitPhase
import DLog.ExpansionPrecision
import DLog.RationalInput

/-!
# Discrete logs from the lattice sum and local numerical estimates

Each retained Gaussian product is supplied with its lattice data. The
interface below explicitly lists the exact transformation identity and
the per-factor accuracy conditions. It does not assume that a box sum
has already been evaluated accurately. That bound is derived here.
-/

namespace DLog.LatticeRecovery

open Finset DLog.DigitBoxes DLog.FiniteField DLog.Auxiliary DLog.DigitPhase
open DLog.PrimeTable

noncomputable section
variable {p d U r : ℕ}

def stop (b : ℕ) := Nat.clog 2 (b + 1)

theorem stop_spec {b : ℕ} (hb : 4 ≤ b) :
    0 < stop b ∧ 64 * b < 2 ^ stop b * Box.basePrecision b := by
  obtain ⟨J, hJ, hpos, hcut⟩ := Box.exists_cutoff hb
  exact ⟨hpos.trans_le hJ, hcut.trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hJ))⟩

theorem big_enough {x : ℕ} (h : 3 ≤ x) : 2 ≤ Nat.clog 2 x := by
  by_contra! he
  have h' := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (show Nat.clog 2 x ≤ 1 by omega)
  omega

theorem radix_le (p r : ℕ) (hd : 0 < d) : radix p d ≤ 2 ^ bits p r := by
  apply Nat.pow_le_pow_right (by decide)
  apply (ceilDiv_le_iff_le_mul hd).mpr
  exact le_trans (Nat.le_add_right _ (Nat.clog 2 r)) (Nat.le_mul_of_pos_left _ hd)

theorem radix_budget (r : ℕ) (hd : 0 < d) (hd' : d ≤ Nat.clog 2 p) :
    radix p d ^ (d+d) ≤ 2 ^ (4 * bits p r) := by
  let n := Nat.clog 2 p
  have hdiv : n ⌈/⌉ d ≤ n / d + 1 := by
    rw [ceilDiv_le_iff_le_mul hd, mul_add, mul_one]
    have := Nat.div_add_mod n d
    have := Nat.mod_lt n hd
    omega
  have hprod := Nat.mul_le_mul_left d hdiv
  rw [mul_add, mul_one] at hprod
  have := Nat.div_add_mod n d
  rw [radix, ← pow_mul, mul_comm _ (d+d), add_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold bits
  unfold n at *
  omega

theorem realA_bound [Fact r.Prime] (g h : (ZMod p)ˣ) (d t : ℕ) :
    ∀ i j, |realA g d r t i j| ≤ 1 := by
  intro i j
  obtain ⟨hn, hl⟩ := (coefficients_mem g h d (radix p d) (generator r) t).1 i j
  unfold realA
  rw [abs_of_nonneg (by exact_mod_cast hn)]
  exact_mod_cast hl.le

theorem volume_bound (hd : 0 < d) (hU : U < p) (r : ℕ) (k : Fin d × Fin d)
    (hk : k ∈ activePairs d (radix p d) U (p - 1)) :
    ∏ i, lengths (radix p d) U (p - 1) k i ≤ 2 ^ (2 * bits p r) := by
  have hb : 0 < radix p d := by unfold radix; positivity
  have hM : p - 1 < p := by omega
  have hcap := radix_covers p hd
  have hp : p ≤ 2 ^ bits p r := (Nat.le_pow_clog (by decide : 1 < 2) p).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  rw [volume]
  refine (single_le_sum (f := fun j => (pairBox (radix p d) U (p - 1) j).card)
    (fun _ _ => Nat.zero_le _) hk).trans ?_
  rw [sum_card_active_pairs hb (hU.trans_le hcap) (hM.trans_le hcap),
      mul_comm 2, pow_mul, sq]
  exact Nat.mul_le_mul (hU.le.trans hp) (hM.le.trans hp)

def radius (b D : ℕ) := Real.sqrt (64 * (Precision.bits b D : ℝ))

abbrev Data (p d r : ℕ) :=
  Box.ProductIndex (d+d) (stop (bits p r)) → Precision.LatticeData (d+d)

def result (p U r : ℕ) (k : Fin d × Fin d) (Z : Data p d r) : ℂ :=
  let b := bits p r
  let L := lengths (radix p d) U (p-1) k
  (Precision.boxExpansion b (stop b) L Z (radius b (d+d))).output (Precision.bits b (d+d))

def ValidProducts (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t : ℕ)
    (Z : Data p d r) : Prop :=
  let b := bits p r
  let L := lengths (radix p d) U (p-1) k
  let z := corner (radix p d) U (p-1) k
  ∀ a ∈ Box.products b (stop b) L,
    (Z a).Accuracy (Precision.bits b (d+d)) (radius b (d+d)) ∧
    Box.joint z L (DigitPhase.phase g h d r t) b a = (Z a).value

theorem frequency_error (g h : (ZMod p)ˣ) (hp : 3 ≤ p) (hd : 0 < d)
    (hd' : d ≤ Nat.clog 2 p) (hr : 3 ≤ r) (hU : U < p)
    {k : Fin d × Fin d} (hk : k ∈ Recover.indices p d U) (t : ℕ) (Z : Data p d r)
    (hz : ValidProducts g h U r k t Z) :
    ‖result p U r k Z - Pipeline.rationalBox g h U r k t‖ ≤ Recover.tolerance p r := by
  rw [Recover.indices_eq] at hk
  have hb : 4 ≤ bits p r := Nat.add_le_add (big_enough hp) (big_enough hr)
  have hD : d+d ≤ 2 * bits p r := by unfold bits; omega
  have hB : 0 < radix p d := by unfold radix; positivity
  obtain ⟨hJ, hcut⟩ := stop_spec hb
  have hs := length_bounds hB hk
  have hR : radius (bits p r) (d+d) ^ 2 = 64 * (Precision.bits (bits p r) (d+d) : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [rationalBox_eq, Recover.tolerance, ← one_div, ← one_div_pow]
  exact (Precision.transformed_box_error_lt hb (by omega : 2 ≤ d+d) hD hJ hcut
    (corner (radix p d) U (p-1) k) (lengths (radix p d) U (p-1) k)
    (fun i => (hs i).1) (fun i => (hs i).2.trans (radix_le p r hd))
    (volume_bound hd hU r k hk) (DigitPhase.phase g h d r t)
    (fun x => (WindowTheta.phase_norm _ _ x).le)
    (Real.sqrt_nonneg _) hR Z (fun a ha => (hz a ha).1) (fun a ha => (hz a ha).2)).le

/-- A uniform conditional specification of the complete search, with the
analytic inputs stated at the level of individual Gaussian products. -/
theorem solve_correct [Fact p.Prime] (g h : (ZMod p)ˣ) (hp : 3 ≤ p)
    (hd : 0 < d) (hd' : d ≤ Nat.clog 2 p) (E : ℕ → ℕ → ℕ → ℂ)
    (Z : ∀ (_ : ℕ) (r : ℕ) (_ : Fin d × Fin d) (_ : ℕ), Data p d r)
    (hE : ∀ r ∈ table g h d, ∀ t ∈ range (r-1), ∀ s ∈ range (r-1),
      ‖E r t s - Fourier.term (r-1) 0 s t‖ ≤ ((2 : ℝ) ^ (24 * bits p r))⁻¹)
    (hz : ∀ U < p, ∀ r ∈ table g h d, ∀ k ∈ Recover.indices p d U,
      ∀ t ∈ range (r-1), ValidProducts g h U r k t (Z U r k t)) :
    match Pipeline.solve g h d (Pipeline.transform E)
      (fun U r k t => result p U r k (Z U r k t)) with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  apply Pipeline.solve_rational_correct g h hd hE
  intro U hU r hr k hk t ht
  obtain ⟨hprime, hodd, _⟩ := (table_spec g h d).2.2 r hr
  have h₁ := hprime.two_le
  obtain ⟨a, ha⟩ := hodd
  exact frequency_error g h hp hd hd' (by omega) hU hk t (Z U r k t) (hz U hU r hr k hk t ht)

end
end DLog.LatticeRecovery
