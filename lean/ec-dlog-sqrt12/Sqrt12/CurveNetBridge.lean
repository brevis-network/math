import Sqrt12.ExplicitDenom
import Sqrt12.TateSphereBridge
import Sqrt12.EllipticNetSphere
import Sqrt12.SphereSearchEquiv
import ECSolve.ColumnsGreedy
import ECSolve.Family
import ECSolve.FamilySeeds
import ECSolve.Quotient
import ECSolve.Pointwise
import ECSolve.Search
import Mathlib.Tactic

/-!
# Curve-to-Tate-Family Bridge for Balanced Sphere Queries (`CurveNetBridge`)

Connects a normalized odd-primary elliptic curve chart `C : ECSolve.Chart.Input K`
and any balanced base-`B` sphere query `(isLog, k₀, center, H_sh)` to:
1. Exact base-`B` signed digit expansion of `center` and base-`Y` expansion of `A_q < Y^d`.
2. The `s = M₁ + d = (g * d + 2 * a + 5) + d ≤ 14 √n + 10` sphere columns
   `rawCol = {B^m • e₁ (0 ≤ m < M₁), Y^r • e₂ (0 ≤ r < d)}`, shifted deterministically
   by `ECSolve.Columns.shifts` (`shifts_ok` holds whenever `12 * s + 6 < addOrderOf P`).
3. Explicit integral affine index maps `ordVec` (for `W_{A_q v + c e}`) and `quotVec`
   (for `C_{b, Y^r v}`), proving exact pullback equality and coordinate bounds
   `‖ordVec x‖_∞ ≤ H_W ≤ overhead * Y` and `‖quotVec x‖_∞ ≤ H_C ≤ overhead` (NO `Y`!).
4. Chain-step pullback normal form (`sphereStep_normalForm`) and exact cleared
   branch-recombination identity (`sphereStep_cleared_recover`) using
   `ExplicitDenom.denomCommon_spec`, `ECSolve.Degree.Cleared`, `ECSolve.Quotient.path_regular`,
   and `ECSolve.Project.Valid.recover_branches` with `K ≤ overhead C_K n * Y^2`!
-/

namespace Sqrt12.CurveNetBridge

open Finset ECSolve ECSolve.Height ECIdentity ECIdentity.Pullback ECIdentity.Uniqueness
open SqrtTwelveRate Sqrt12.EllipticNetSphere Sqrt12.ExplicitDenom Sqrt12.TateSphereBridge
open Sqrt12.PTKit

/-! ## Section 1: Exact Base-`B` and Base-`Y` Digit Expansions -/

/-- Exact base-`B` unsigned digit extraction of `m : ℕ` into `L` digits (`0 ≤ digit < B`). -/
def baseNatDigits (B L m : ℕ) : Fin L → ℕ :=
  fun j => (m / B ^ j.val) % B

theorem baseNatDigits_lt {B : ℕ} (hB : 0 < B) (L m : ℕ) (j : Fin L) :
    baseNatDigits B L m j < B :=
  Nat.mod_lt _ hB

theorem baseNatDigits_sum {B : ℕ} (hB : 0 < B) (L : ℕ) :
    ∀ m : ℕ, m < B ^ L → ∑ j : Fin L, baseNatDigits B L m j * B ^ j.val = m := by
  induction L with
  | zero =>
    intro m hm; simp only [pow_zero] at hm; simp [show m = 0 by omega]
  | succ L ih =>
    intro m hm
    rw [Fin.sum_univ_succ]
    have h0 : baseNatDigits B (L + 1) m 0 * B ^ (0 : Fin (L + 1)).val = m % B := by
      simp [baseNatDigits]
    have hdiv : m / B < B ^ L := by
      rw [Nat.div_lt_iff_lt_mul hB, mul_comm, ← pow_succ']
      exact hm
    have htail : ∑ j : Fin L, baseNatDigits B (L + 1) m j.succ * B ^ j.succ.val =
        (∑ j : Fin L, baseNatDigits B L (m / B) j * B ^ j.val) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [baseNatDigits, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [h0, htail, ih (m / B) hdiv]
    have := Nat.div_add_mod m B
    linarith

/-- Signed base-`B` digit expansion of `z : ℤ` into `L` digits in `(-B, B)`. -/
def signedBaseDigits (B L : ℕ) (z : ℤ) : Fin L → ℤ :=
  fun j => if 0 ≤ z then (baseNatDigits B L z.natAbs j : ℤ)
           else -((baseNatDigits B L z.natAbs j : ℤ))

theorem signedBaseDigits_natAbs_lt {B : ℕ} (hB : 0 < B) (L : ℕ) (z : ℤ) (j : Fin L) :
    (signedBaseDigits B L z j).natAbs < B := by
  unfold signedBaseDigits
  split_ifs
  · simpa using baseNatDigits_lt hB L z.natAbs j
  · simpa using baseNatDigits_lt hB L z.natAbs j

theorem signedBaseDigits_sum {B : ℕ} (hB : 0 < B) (L : ℕ) (z : ℤ) (hz : z.natAbs < B ^ L) :
    ∑ j : Fin L, signedBaseDigits B L z j * (B : ℤ) ^ j.val = z := by
  unfold signedBaseDigits
  have hnat : ((∑ j : Fin L, baseNatDigits B L z.natAbs j * B ^ j.val : ℕ) : ℤ) =
      (z.natAbs : ℤ) := by exact_mod_cast baseNatDigits_sum hB L z.natAbs hz
  have hnat' : ∑ j : Fin L, (baseNatDigits B L z.natAbs j : ℤ) * (B : ℤ) ^ j.val =
      (z.natAbs : ℤ) := by
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using hnat
  split_ifs with h0
  · rw [hnat']
    exact Int.natAbs_of_nonneg h0
  · simp only [neg_mul, Finset.sum_neg_distrib]
    rw [hnat']
    omega

private theorem natAbs_sum_le {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-! ## Section 2: Sphere Column Layout (`s = M₁ + d ≤ 14 √n + 10`) & Affine Maps -/

/-- Number of `e₁`-columns `B^m • e₁`: `M₁ = g * d + 2 * a + 5`. -/
def e1Cols (a d g : ℕ) : ℕ := g * d + 2 * a + 5

/-- Total number of sphere columns `s = M₁ + d`. -/
def sphereCols (a d g : ℕ) : ℕ := e1Cols a d g + d

theorem e1Cols_pos (a d g : ℕ) : 0 < e1Cols a d g := by unfold e1Cols; omega
theorem sphereCols_pos (a d g : ℕ) : 0 < sphereCols a d g := by unfold sphereCols e1Cols; omega

/-- Raw unshifted columns in `Fin 2 → ℤ`:
- `j < M₁ ↦ (B^j, 0)` (in particular `0 ↦ (1, 0) = Chart.Input.first`)
- `M₁ + r ↦ (0, Y^r)` for `0 ≤ r < d`. -/
def rawCol (B Y M₁ d : ℕ) (idx : Fin (M₁ + d)) : Fin 2 → ℤ :=
  if idx.val < M₁ then ((B : ℤ) ^ idx.val) • Chart.Input.first
  else ((Y : ℤ) ^ (idx.val - M₁)) • Chart.Input.second

theorem rawCol_zero (B Y M₁ d : ℕ) (hM : 0 < M₁) :
    rawCol B Y M₁ d ⟨0, by omega⟩ = Chart.Input.first := by
  simp [rawCol, hM]

/-- Given shifts `sh : Fin (M₁ + d) → ℕ` with `sh 0 = 0`, compensate any vector `v : Fin (M₁ + d) → ℤ`
so that `Pullback.matrix (Digits.shift rawCol 0 sh) (compensate sh v) = Pullback.matrix rawCol v`! -/
def compensate {s : ℕ} (sh : Fin s → ℕ) (v : Fin s → ℤ) : Fin s → ℤ :=
  fun i => if i.val = 0 then v i - ∑ j : Fin s, (sh j : ℤ) * v j else v i

theorem matrix_shift_compensate {A : Type*} [AddCommGroup A] {s : ℕ} (hs : 0 < s)
    (T : Fin s → A) (sh : Fin s → ℕ) (h0 : sh ⟨0, hs⟩ = 0) (v : Fin s → ℤ) :
    Pullback.matrix (ECIdentity.Digits.shift T ⟨0, hs⟩ sh) (compensate sh v) =
      Pullback.matrix T v := by
  let o : Fin s := ⟨0, hs⟩
  change ∑ i : Fin s, compensate sh v i • (T i + sh i • T o) = ∑ i : Fin s, v i • T i
  have hsplit : ∀ i : Fin s,
      compensate sh v i • (T i + sh i • T o) =
        v i • T i + (if i = o then -(∑ j : Fin s, (sh j : ℤ) * v j) • T o
                     else ((sh i : ℤ) * v i) • T o) := by
    intro i
    by_cases hi : i = o
    · subst hi
      simp only [compensate, o, ↓reduceIte, h0, zero_smul, add_zero, sub_eq_add_neg, add_zsmul]
    · have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp only [compensate, hne, ↓reduceIte, hi, smul_add, natCast_zsmul, mul_zsmul]
      rw [smul_comm]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hcancel : (∑ i : Fin s, if i = o then -(∑ j : Fin s, (sh j : ℤ) * v j) • T o
      else ((sh i : ℤ) * v i) • T o) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o), if_pos rfl]
    have hrest : (∑ i ∈ Finset.univ.erase o, if i = o then -(∑ j : Fin s, (sh j : ℤ) * v j) • T o
        else ((sh i : ℤ) * v i) • T o) = (∑ j : Fin s, (sh j : ℤ) * v j) • T o := by
      have h1 : ∀ i ∈ Finset.univ.erase o,
          (if i = o then -(∑ j : Fin s, (sh j : ℤ) * v j) • T o else ((sh i : ℤ) * v i) • T o) =
          ((sh i : ℤ) * v i) • T o := fun i hi => if_neg (Finset.ne_of_mem_erase hi)
      rw [Finset.sum_congr rfl h1, ← Finset.sum_smul]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o), h0, Nat.cast_zero, zero_mul, zero_add]
    rw [hrest, neg_smul, neg_add_cancel]
  rw [hcancel, add_zero]

/-- Bound on `compensate sh v` in terms of `max sh` and `‖v‖_∞`! -/
theorem compensate_bound {s : ℕ} (sh : Fin s → ℕ) (S_max H : ℕ)
    (hsh : ∀ j, sh j ≤ S_max) (v : Fin s → ℤ) (hv : ∀ j, (v j).natAbs ≤ H) :
    ∀ i, (compensate sh v i).natAbs ≤ (1 + s * S_max) * H := by
  intro i
  unfold compensate
  split_ifs
  · have hsum : (∑ j : Fin s, (sh j : ℤ) * v j).natAbs ≤ s * S_max * H := by
      calc (∑ j : Fin s, (sh j : ℤ) * v j).natAbs
          ≤ ∑ j : Fin s, ((sh j : ℤ) * v j).natAbs := natAbs_sum_le _ _
        _ ≤ ∑ _j : Fin s, S_max * H := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul (hsh j) (hv j)
        _ = s * (S_max * H) := by simp
        _ = s * S_max * H := by ring
    have htri : (v i - ∑ j : Fin s, (sh j : ℤ) * v j).natAbs ≤
        (v i).natAbs + (∑ j : Fin s, (sh j : ℤ) * v j).natAbs := Int.natAbs_sub_le _ _
    have h1 := hv i
    have hring : (1 + s * S_max) * H = H + s * S_max * H := by ring
    omega
  · have h1 := hv i
    have h2 : H ≤ (1 + s * S_max) * H := Nat.le_mul_of_pos_left H (by omega)
    omega

/-- Unshifted raw vector representing `A_q • ((center + ∑_{j<k₀} x_j B^j) • e₁ - u) + c₀ • e₁`
using `Y = B^g`, base-`Y` digits of `A_q < Y^d`, and signed base-`B` digits of `center`
(`|center| < B^(2a+4)`). Completely affine in `x : Fin k₀ → ℤ`! -/
def rawOrdVec (a d g B Y : ℕ) (k₀ : ℕ) (center : ℤ) (isLog : Bool)
    (A_q : ℕ) (c₀ : ℤ) (x : Fin k₀ → ℤ) : Fin (sphereCols a d g) → ℤ :=
  let M₁ := e1Cols a d g
  let α : Fin d → ℕ := baseNatDigits Y d A_q
  let γ : Fin (2 * a + 4) → ℤ := signedBaseDigits B (2 * a + 4) center
  fun idx =>
    if idx.val < M₁ then
      let m := idx.val
      let constPart : ℤ :=
        (if m = 0 then c₀ else 0) +
        ∑ r : Fin d, ∑ j : Fin (2 * a + 4), if g * r.val + j.val = m then (α r : ℤ) * γ j else 0
      let linPart : ℤ :=
        ∑ r : Fin d, ∑ j : Fin k₀, if g * r.val + j.val = m then (α r : ℤ) * x j else 0
      constPart + linPart
    else
      let r := idx.val - M₁
      if isLog then
        if h : r < d then -((α ⟨r, h⟩ : ℤ)) else 0
      else 0

/-- Exact representation identity for `rawOrdVec`! -/
theorem rawOrdVec_eq {a d g B Y k₀ : ℕ} (hB : 0 < B) (hY_eq : Y = B ^ g)
    (hk₀ : k₀ ≤ a) (center : ℤ) (hcenter : center.natAbs < B ^ (2 * a + 4))
    (isLog : Bool) (A_q : ℕ) (hAq : A_q < Y ^ d) (c₀ : ℤ) (x : Fin k₀ → ℤ) :
    let u : Fin 2 → ℤ := if isLog then Chart.Input.second else 0
    Pullback.matrix (rawCol B Y (e1Cols a d g) d)
      (rawOrdVec a d g B Y k₀ center isLog A_q c₀ x) =
    (A_q : ℤ) • ((center + ∑ j : Fin k₀, x j * (B : ℤ) ^ j.val) • Chart.Input.first - u) +
      c₀ • Chart.Input.first := by
  intro u
  have hY : 0 < Y := by rw [hY_eq]; exact pow_pos hB g
  set M₁ := e1Cols a d g
  set α : Fin d → ℕ := baseNatDigits Y d A_q
  set γ : Fin (2 * a + 4) → ℤ := signedBaseDigits B (2 * a + 4) center
  have hα_sum : (∑ r : Fin d, (α r : ℤ) * (Y : ℤ) ^ r.val) = (A_q : ℤ) := by
    exact_mod_cast baseNatDigits_sum hY d A_q hAq
  have hγ_sum : (∑ j : Fin (2 * a + 4), γ j * (B : ℤ) ^ j.val) = center :=
    signedBaseDigits_sum hB (2 * a + 4) center hcenter
  -- Split the Fin (M₁ + d) sum into the first M₁ terms (e₁) and last d terms (e₂):
  change ∑ idx : Fin (M₁ + d),
      rawOrdVec a d g B Y k₀ center isLog A_q c₀ x idx • rawCol B Y M₁ d idx = _
  rw [Fin.sum_univ_add]
  -- Part 1 (`e₁` terms, `idx = Fin.castAdd d m`):
  have hpart1 : (∑ m : Fin M₁,
      rawOrdVec a d g B Y k₀ center isLog A_q c₀ x (Fin.castAdd d m) •
        rawCol B Y M₁ d (Fin.castAdd d m)) =
      ((A_q : ℤ) * (center + ∑ j : Fin k₀, x j * (B : ℤ) ^ j.val) + c₀) • Chart.Input.first := by
    have hterm : ∀ m : Fin M₁,
        rawOrdVec a d g B Y k₀ center isLog A_q c₀ x (Fin.castAdd d m) •
          rawCol B Y M₁ d (Fin.castAdd d m) =
        (rawOrdVec a d g B Y k₀ center isLog A_q c₀ x (Fin.castAdd d m) * (B : ℤ) ^ m.val) •
          Chart.Input.first := fun m => by
      ext k
      simp [rawCol, m.isLt]
      ring
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1
    have hinner : ∀ m : Fin M₁,
        rawOrdVec a d g B Y k₀ center isLog A_q c₀ x (Fin.castAdd d m) * (B : ℤ) ^ m.val =
        (if m.val = 0 then c₀ * (B : ℤ) ^ m.val else 0) +
        (∑ r : Fin d, ∑ j : Fin (2 * a + 4),
          if g * r.val + j.val = m.val then (α r : ℤ) * γ j * (B : ℤ) ^ m.val else 0) +
        (∑ r : Fin d, ∑ j : Fin k₀,
          if g * r.val + j.val = m.val then (α r : ℤ) * x j * (B : ℤ) ^ m.val else 0) := by
      intro m
      have hm : m.val < e1Cols a d g := m.isLt
      unfold rawOrdVec
      simp only [Fin.val_castAdd, hm, ↓reduceIte]
      simp only [add_mul, Finset.sum_mul, ite_mul, zero_mul, add_assoc]
      rfl
    simp_rw [hinner, Finset.sum_add_distrib]
    have hc0 : (∑ m : Fin M₁, if m.val = 0 then c₀ * (B : ℤ) ^ m.val else 0) = c₀ := by
      have hM0 : 0 < M₁ := e1Cols_pos a d g
      rw [Finset.sum_eq_single ⟨0, hM0⟩]
      · simp
      · intro m _ hm
        rw [if_neg (fun h => hm (Fin.ext h))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hconst : (∑ m : Fin M₁, ∑ r : Fin d, ∑ j : Fin (2 * a + 4),
        if g * r.val + j.val = m.val then (α r : ℤ) * γ j * (B : ℤ) ^ m.val else 0) =
        (A_q : ℤ) * center := by
      rw [Finset.sum_comm]
      calc ∑ r : Fin d, ∑ m : Fin M₁, ∑ j : Fin (2 * a + 4),
              (if g * r.val + j.val = m.val then (α r : ℤ) * γ j * (B : ℤ) ^ m.val else 0)
          = ∑ r : Fin d, ∑ j : Fin (2 * a + 4), ∑ m : Fin M₁,
              (if g * r.val + j.val = m.val then (α r : ℤ) * γ j * (B : ℤ) ^ m.val else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : Fin d, ∑ j : Fin (2 * a + 4), (α r : ℤ) * γ j * (B : ℤ) ^ (g * r.val + j.val) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
            have hlt : g * r.val + j.val < M₁ := by
              have hr : g * r.val + g ≤ g * d := by
                have := r.isLt
                calc g * r.val + g = g * (r.val + 1) := by ring
                  _ ≤ g * d := Nat.mul_le_mul_left g this
              have hj := j.isLt
              dsimp only [M₁, e1Cols]; omega
            rw [Finset.sum_eq_single ⟨g * r.val + j.val, hlt⟩]
            · simp
            · intro m _ hm
              rw [if_neg (fun h => hm (Fin.ext h.symm))]
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = (∑ r : Fin d, (α r : ℤ) * (Y : ℤ) ^ r.val) *
            (∑ j : Fin (2 * a + 4), γ j * (B : ℤ) ^ j.val) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hY_eq, Nat.cast_pow, ← pow_mul, pow_add]; ring
        _ = (A_q : ℤ) * center := by rw [hα_sum, hγ_sum]
    have hlin : (∑ m : Fin M₁, ∑ r : Fin d, ∑ j : Fin k₀,
        if g * r.val + j.val = m.val then (α r : ℤ) * x j * (B : ℤ) ^ m.val else 0) =
        (A_q : ℤ) * ∑ j : Fin k₀, x j * (B : ℤ) ^ j.val := by
      rw [Finset.sum_comm]
      calc ∑ r : Fin d, ∑ m : Fin M₁, ∑ j : Fin k₀,
              (if g * r.val + j.val = m.val then (α r : ℤ) * x j * (B : ℤ) ^ m.val else 0)
          = ∑ r : Fin d, ∑ j : Fin k₀, ∑ m : Fin M₁,
              (if g * r.val + j.val = m.val then (α r : ℤ) * x j * (B : ℤ) ^ m.val else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : Fin d, ∑ j : Fin k₀, (α r : ℤ) * x j * (B : ℤ) ^ (g * r.val + j.val) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
            have hlt : g * r.val + j.val < M₁ := by
              have hr : g * r.val + g ≤ g * d := by
                have := r.isLt
                calc g * r.val + g = g * (r.val + 1) := by ring
                  _ ≤ g * d := Nat.mul_le_mul_left g this
              have hj := j.isLt
              dsimp only [M₁, e1Cols]; omega
            rw [Finset.sum_eq_single ⟨g * r.val + j.val, hlt⟩]
            · simp
            · intro m _ hm
              rw [if_neg (fun h => hm (Fin.ext h.symm))]
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = (∑ r : Fin d, (α r : ℤ) * (Y : ℤ) ^ r.val) *
            (∑ j : Fin k₀, x j * (B : ℤ) ^ j.val) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hY_eq, Nat.cast_pow, ← pow_mul, pow_add]; ring
        _ = (A_q : ℤ) * ∑ j : Fin k₀, x j * (B : ℤ) ^ j.val := by rw [hα_sum]
    rw [hc0, hconst, hlin]; ring
  -- Part 2 (`e₂` terms, `idx = Fin.natAdd M₁ r`):
  have hpart2 : (∑ r : Fin d,
      rawOrdVec a d g B Y k₀ center isLog A_q c₀ x (Fin.natAdd M₁ r) •
        rawCol B Y M₁ d (Fin.natAdd M₁ r)) =
      -((A_q : ℤ) • u) := by
    cases isLog
    · simp only [u, Bool.false_eq_true, ↓reduceIte, smul_zero, neg_zero]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hge : ¬ (M₁ + r.val < e1Cols a d g) := by dsimp only [M₁]; omega
      simp [rawOrdVec, hge]
    · simp only [u, ↓reduceIte]
      have hterm : ∀ r : Fin d,
          rawOrdVec a d g B Y k₀ center true A_q c₀ x (Fin.natAdd M₁ r) •
            rawCol B Y M₁ d (Fin.natAdd M₁ r) =
          (-((α r : ℤ) * (Y : ℤ) ^ r.val)) • Chart.Input.second := fun r => by
        have hge : ¬ (M₁ + r.val < e1Cols a d g) := by dsimp only [M₁]; omega
        have hsub : M₁ + r.val - e1Cols a d g = r.val := by dsimp only [M₁]; omega
        ext k
        simp only [rawOrdVec, rawCol, Fin.val_natAdd, hge, ↓reduceIte, show ¬ M₁ + r.val < M₁ by omega,
          Nat.add_sub_cancel_left, hsub, r.isLt, ↓reduceDIte, Pi.smul_apply, zsmul_eq_mul]
        change -((α r : ℤ)) * ((Y : ℤ) ^ r.val * Chart.Input.second k) =
          -((α r : ℤ) * (Y : ℤ) ^ r.val) * Chart.Input.second k
        ring
      simp_rw [hterm, ← Finset.sum_smul, Finset.sum_neg_distrib, hα_sum, neg_zsmul]
  rw [hpart1, hpart2, smul_sub, add_zsmul, mul_zsmul]
  abel

/-- Coordinate `ℓ∞` bound for `rawOrdVec`: at most `|c₀| + d * Y * (2a + 4 + k₀) * max(B, X_max)`! -/
theorem rawOrdVec_bound {a d g B Y k₀ : ℕ} (hB : 0 < B) (hY : 0 < Y)
    (center : ℤ) (isLog : Bool) (A_q : ℕ) (c₀ : ℤ) (x : Fin k₀ → ℤ)
    (X_max : ℕ) (hx : ∀ j, (x j).natAbs ≤ X_max) :
    ∀ idx, (rawOrdVec a d g B Y k₀ center isLog A_q c₀ x idx).natAbs ≤
      c₀.natAbs + d * Y * ((2 * a + 4) * B + k₀ * X_max) + Y := by
  intro idx
  unfold rawOrdVec
  dsimp only
  by_cases h1 : idx.val < e1Cols a d g
  · rw [if_pos h1]
    have htri1 := Int.natAbs_add_le
      ((if idx.val = 0 then c₀ else 0) +
        ∑ r : Fin d, ∑ j : Fin (2 * a + 4),
          if g * r.val + j.val = idx.val then (baseNatDigits Y d A_q r : ℤ) * signedBaseDigits B (2 * a + 4) center j else 0)
      (∑ r : Fin d, ∑ j : Fin k₀,
        if g * r.val + j.val = idx.val then (baseNatDigits Y d A_q r : ℤ) * x j else 0)
    have htri2 := Int.natAbs_add_le (if idx.val = 0 then c₀ else 0)
      (∑ r : Fin d, ∑ j : Fin (2 * a + 4),
        if g * r.val + j.val = idx.val then (baseNatDigits Y d A_q r : ℤ) * signedBaseDigits B (2 * a + 4) center j else 0)
    have hc0_le : (if idx.val = 0 then c₀ else 0).natAbs ≤ c₀.natAbs := by
      split_ifs <;> simp
    have hs1 : (∑ r : Fin d, ∑ j : Fin (2 * a + 4),
        if g * r.val + j.val = idx.val then (baseNatDigits Y d A_q r : ℤ) * signedBaseDigits B (2 * a + 4) center j else 0).natAbs ≤
        d * (2 * a + 4) * (Y * B) := by
      calc _ ≤ ∑ r : Fin d, (∑ j : Fin (2 * a + 4),
              if g * r.val + j.val = idx.val then (baseNatDigits Y d A_q r : ℤ) * signedBaseDigits B (2 * a + 4) center j else 0).natAbs :=
            natAbs_sum_le _ _
        _ ≤ ∑ r : Fin d, ∑ j : Fin (2 * a + 4),
              (if g * r.val + j.val = idx.val then (baseNatDigits Y d A_q r : ℤ) * signedBaseDigits B (2 * a + 4) center j else 0).natAbs :=
            Finset.sum_le_sum fun _ _ => natAbs_sum_le _ _
        _ ≤ ∑ _r : Fin d, ∑ _j : Fin (2 * a + 4), Y * B := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · rw [Int.natAbs_mul, Int.natAbs_natCast]
              exact Nat.mul_le_mul (baseNatDigits_lt hY d A_q r).le
                (signedBaseDigits_natAbs_lt hB (2 * a + 4) center j).le
            · simp
        _ = d * (2 * a + 4) * (Y * B) := by simp [mul_assoc]
    have hs2 : (∑ r : Fin d, ∑ j : Fin k₀,
        if g * r.val + j.val = idx.val then (baseNatDigits Y d A_q r : ℤ) * x j else 0).natAbs ≤
        d * k₀ * (Y * X_max) := by
      calc _ ≤ ∑ r : Fin d, (∑ j : Fin k₀,
              if g * r.val + j.val = idx.val then (baseNatDigits Y d A_q r : ℤ) * x j else 0).natAbs :=
            natAbs_sum_le _ _
        _ ≤ ∑ r : Fin d, ∑ j : Fin k₀,
              (if g * r.val + j.val = idx.val then (baseNatDigits Y d A_q r : ℤ) * x j else 0).natAbs :=
            Finset.sum_le_sum fun _ _ => natAbs_sum_le _ _
        _ ≤ ∑ _r : Fin d, ∑ _j : Fin k₀, Y * X_max := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · rw [Int.natAbs_mul, Int.natAbs_natCast]
              exact Nat.mul_le_mul (baseNatDigits_lt hY d A_q r).le (hx j)
            · simp
        _ = d * k₀ * (Y * X_max) := by simp [mul_assoc]
    have hring : d * (2 * a + 4) * (Y * B) + d * k₀ * (Y * X_max) =
        d * Y * ((2 * a + 4) * B + k₀ * X_max) := by ring
    omega
  · rw [if_neg h1]
    by_cases h2 : isLog = true
    · rw [if_pos h2]
      by_cases h3 : idx.val - e1Cols a d g < d
      · rw [dif_pos h3, Int.natAbs_neg, Int.natAbs_natCast]
        have := (baseNatDigits_lt hY d A_q ⟨idx.val - e1Cols a d g, h3⟩).le
        omega
      · rw [dif_neg h3]; simp
    · rw [if_neg h2]; simp

/-- Unshifted raw vector representing `Y^r • ((center + ∑_{j<k₀} x_j B^j) • e₁ - u)`
(`0 ≤ r < d`) for quotient factors `C_{b_ν, Y^r v}`!
CRITICAL: its coordinates have **NO factor of `Y`** (`≤ B + X_max + 1 ≤ overhead`)! -/
def rawQuotVec (a d g B : ℕ) (k₀ : ℕ) (center : ℤ) (isLog : Bool)
    (r : Fin d) (x : Fin k₀ → ℤ) : Fin (sphereCols a d g) → ℤ :=
  let M₁ := e1Cols a d g
  let γ : Fin (2 * a + 4) → ℤ := signedBaseDigits B (2 * a + 4) center
  fun idx =>
    if idx.val < M₁ then
      let m := idx.val
      let cPart : ℤ :=
        ∑ j : Fin (2 * a + 4), if g * r.val + j.val = m then γ j else 0
      let xPart : ℤ :=
        ∑ j : Fin k₀, if g * r.val + j.val = m then x j else 0
      cPart + xPart
    else
      if isLog ∧ idx.val - M₁ = r.val then -1 else 0

theorem rawQuotVec_eq {a d g B Y k₀ : ℕ} (hB : 0 < B) (hY_eq : Y = B ^ g)
    (hk₀ : k₀ ≤ a) (center : ℤ) (hcenter : center.natAbs < B ^ (2 * a + 4))
    (isLog : Bool) (r : Fin d) (x : Fin k₀ → ℤ) :
    let u : Fin 2 → ℤ := if isLog then Chart.Input.second else 0
    Pullback.matrix (rawCol B Y (e1Cols a d g) d)
      (rawQuotVec a d g B k₀ center isLog r x) =
    ((Y : ℤ) ^ r.val) • ((center + ∑ j : Fin k₀, x j * (B : ℤ) ^ j.val) • Chart.Input.first - u) := by
  intro u
  set M₁ := e1Cols a d g
  set γ : Fin (2 * a + 4) → ℤ := signedBaseDigits B (2 * a + 4) center
  have hγ_sum : (∑ j : Fin (2 * a + 4), γ j * (B : ℤ) ^ j.val) = center :=
    signedBaseDigits_sum hB (2 * a + 4) center hcenter
  change ∑ idx : Fin (M₁ + d),
      rawQuotVec a d g B k₀ center isLog r x idx • rawCol B Y M₁ d idx = _
  rw [Fin.sum_univ_add]
  have hpart1 : (∑ m : Fin M₁,
      rawQuotVec a d g B k₀ center isLog r x (Fin.castAdd d m) •
        rawCol B Y M₁ d (Fin.castAdd d m)) =
      ((Y : ℤ) ^ r.val * (center + ∑ j : Fin k₀, x j * (B : ℤ) ^ j.val)) • Chart.Input.first := by
    have hterm : ∀ m : Fin M₁,
        rawQuotVec a d g B k₀ center isLog r x (Fin.castAdd d m) •
          rawCol B Y M₁ d (Fin.castAdd d m) =
        (rawQuotVec a d g B k₀ center isLog r x (Fin.castAdd d m) * (B : ℤ) ^ m.val) •
          Chart.Input.first := fun m => by ext k; simp [rawCol, m.isLt]; ring
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1
    have hinner : ∀ m : Fin M₁,
        rawQuotVec a d g B k₀ center isLog r x (Fin.castAdd d m) * (B : ℤ) ^ m.val =
        (∑ j : Fin (2 * a + 4), if g * r.val + j.val = m.val then γ j * (B : ℤ) ^ m.val else 0) +
        (∑ j : Fin k₀, if g * r.val + j.val = m.val then x j * (B : ℤ) ^ m.val else 0) := by
      intro m
      have hm : m.val < e1Cols a d g := m.isLt
      unfold rawQuotVec
      simp only [Fin.val_castAdd, hm, ↓reduceIte]
      simp only [add_mul, Finset.sum_mul, ite_mul, zero_mul]
      rfl
    simp_rw [hinner, Finset.sum_add_distrib]
    have hc : (∑ m : Fin M₁, ∑ j : Fin (2 * a + 4),
        if g * r.val + j.val = m.val then γ j * (B : ℤ) ^ m.val else 0) =
        (Y : ℤ) ^ r.val * center := by
      rw [Finset.sum_comm]
      calc ∑ j : Fin (2 * a + 4), ∑ m : Fin M₁,
              (if g * r.val + j.val = m.val then γ j * (B : ℤ) ^ m.val else 0)
          = ∑ j : Fin (2 * a + 4), γ j * (B : ℤ) ^ (g * r.val + j.val) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hlt : g * r.val + j.val < M₁ := by
              have hr : g * r.val + g ≤ g * d := by
                calc g * r.val + g = g * (r.val + 1) := by ring
                  _ ≤ g * d := Nat.mul_le_mul_left g r.isLt
              have hj := j.isLt; dsimp only [M₁, e1Cols]; omega
            rw [Finset.sum_eq_single ⟨g * r.val + j.val, hlt⟩]
            · simp
            · intro m _ hm; rw [if_neg (fun h => hm (Fin.ext h.symm))]
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = (Y : ℤ) ^ r.val * ∑ j : Fin (2 * a + 4), γ j * (B : ℤ) ^ j.val := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hY_eq, Nat.cast_pow, ← pow_mul, pow_add]; ring
        _ = (Y : ℤ) ^ r.val * center := by rw [hγ_sum]
    have hx : (∑ m : Fin M₁, ∑ j : Fin k₀,
        if g * r.val + j.val = m.val then x j * (B : ℤ) ^ m.val else 0) =
        (Y : ℤ) ^ r.val * ∑ j : Fin k₀, x j * (B : ℤ) ^ j.val := by
      rw [Finset.sum_comm]
      calc ∑ j : Fin k₀, ∑ m : Fin M₁,
              (if g * r.val + j.val = m.val then x j * (B : ℤ) ^ m.val else 0)
          = ∑ j : Fin k₀, x j * (B : ℤ) ^ (g * r.val + j.val) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hlt : g * r.val + j.val < M₁ := by
              have hr : g * r.val + g ≤ g * d := by
                calc g * r.val + g = g * (r.val + 1) := by ring
                  _ ≤ g * d := Nat.mul_le_mul_left g r.isLt
              have hj := j.isLt; dsimp only [M₁, e1Cols]; omega
            rw [Finset.sum_eq_single ⟨g * r.val + j.val, hlt⟩]
            · simp
            · intro m _ hm; rw [if_neg (fun h => hm (Fin.ext h.symm))]
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = (Y : ℤ) ^ r.val * ∑ j : Fin k₀, x j * (B : ℤ) ^ j.val := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hY_eq, Nat.cast_pow, ← pow_mul, pow_add]; ring
    rw [hc, hx]; ring
  have hpart2 : (∑ r' : Fin d,
      rawQuotVec a d g B k₀ center isLog r x (Fin.natAdd M₁ r') •
        rawCol B Y M₁ d (Fin.natAdd M₁ r')) =
      -(((Y : ℤ) ^ r.val) • u) := by
    cases isLog
    · simp only [u, Bool.false_eq_true, ↓reduceIte, smul_zero, neg_zero]
      refine Finset.sum_eq_zero fun r' _ => ?_
      have hge : ¬ (M₁ + r'.val < e1Cols a d g) := by dsimp only [M₁]; omega
      simp [rawQuotVec, hge]
    · simp only [u, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · have hge : ¬ (M₁ + r.val < e1Cols a d g) := by dsimp only [M₁]; omega
        have hsub : M₁ + r.val - e1Cols a d g = r.val := by dsimp only [M₁]; omega
        simp [rawQuotVec, rawCol, hge, hsub, show ¬ M₁ + r.val < M₁ by omega]
      · intro r' _ hr'
        have hge : ¬ (M₁ + r'.val < e1Cols a d g) := by dsimp only [M₁]; omega
        have hsub : M₁ + r'.val - e1Cols a d g ≠ r.val := by
          have : r'.val ≠ r.val := fun h => hr' (Fin.ext h)
          dsimp only [M₁]; omega
        simp [rawQuotVec, hge, hsub]
      · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hpart1, hpart2, smul_sub, mul_zsmul]
  abel

/-- Coordinate `ℓ∞` bound for `rawQuotVec` — **NO factor of `Y`!** -/
theorem rawQuotVec_bound {a d g B k₀ : ℕ} (hB : 0 < B)
    (center : ℤ) (isLog : Bool) (r : Fin d) (x : Fin k₀ → ℤ)
    (X_max : ℕ) (hx : ∀ j, (x j).natAbs ≤ X_max) :
    ∀ idx, (rawQuotVec a d g B k₀ center isLog r x idx).natAbs ≤ B + X_max + 1 := by
  intro idx
  unfold rawQuotVec
  dsimp only
  split_ifs with h1 h2
  · have htri := Int.natAbs_add_le
      (∑ j : Fin (2 * a + 4), if g * r.val + j.val = idx.val then signedBaseDigits B (2 * a + 4) center j else 0)
      (∑ j : Fin k₀, if g * r.val + j.val = idx.val then x j else 0)
    have h1_le : (∑ j : Fin (2 * a + 4),
        if g * r.val + j.val = idx.val then signedBaseDigits B (2 * a + 4) center j else 0).natAbs ≤ B := by
      by_cases hex : ∃ j : Fin (2 * a + 4), g * r.val + j.val = idx.val
      · obtain ⟨j₀, hj₀⟩ := hex
        rw [Finset.sum_eq_single j₀]
        · rw [if_pos hj₀]; exact (signedBaseDigits_natAbs_lt hB (2 * a + 4) center j₀).le
        · intro j _ hne; rw [if_neg (fun h => hne (Fin.ext (by omega)))]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · push Not at hex
        have : ∀ j : Fin (2 * a + 4), (if g * r.val + j.val = idx.val then signedBaseDigits B (2 * a + 4) center j else 0) = 0 :=
          fun j => if_neg (hex j)
        simp [this]
    have h2_le : (∑ j : Fin k₀, if g * r.val + j.val = idx.val then x j else 0).natAbs ≤ X_max := by
      by_cases hex : ∃ j : Fin k₀, g * r.val + j.val = idx.val
      · obtain ⟨j₀, hj₀⟩ := hex
        rw [Finset.sum_eq_single j₀]
        · rw [if_pos hj₀]; exact hx j₀
        · intro j _ hne; rw [if_neg (fun h => hne (Fin.ext (by omega)))]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · push Not at hex
        have : ∀ j : Fin k₀, (if g * r.val + j.val = idx.val then x j else 0) = 0 :=
          fun j => if_neg (hex j)
        simp [this]
    omega
  · simp
  · simp

/-! ## Section 3: Chain-Step Normal Form & Cleared Branch-Recombination Identity -/

section ChainStepBridge

variable {K : Type*} [Field K]

/-- One chain-step normal-form summand on the pulled-back frame `G : Frame (Fin s → ℤ) R`
(polymorphic in ANY commutative ring `R`, so it evaluates identically in `Project.Ring`, `K`,
and every branch `PowerSeries K`!). -/
noncomputable def stepSummand {s : ℕ} {R : Type*} [CommRing R]
    (G : Frame (Fin s → ℤ) R) (Y d M : ℕ) (j : Fin (oddSteps Y d 0 M).length)
    (v_ord : ℕ → Fin s → ℤ) (v_top : Fin s → ℤ) (v_q : ℕ → Fin s → ℤ)
    (extScalar : R) : R :=
  let step := (oddSteps Y d 0 M)[j.val]'j.isLt
  let c_j := step.1
  let h_j := step.2
  let q_part : R :=
    ECIdentity.Division.regular G.curve G.W G.e 0 c_j (v_q h_j) *
      ∏ r ∈ Finset.range h_j, ECIdentity.Division.regular G.curve G.W G.e 0 Y (v_q r)
  let w_part : R :=
    G.W v_top * ∏ q ∈ ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val, (G.W (v_ord q)) ^ 2
  extScalar * q_part * w_part

/-- **Master Cleared Branch-Recombination Theorem (`sphereStep_cleared_recover`)**:
For any sphere family `T : Family.Data (Fin s) K` with `H_pos : T.Positions`, explicit short
denominator `D₀ = denomCommon (familyRingData T) T.o axes nz`, and any finite domain `dom`
(specifically `ECIdentity.Shell.shell k₀ H_sh`) where every `x ∈ dom` has:
- ordinary net vectors bounded by `H_W ≥ 1`,
- quotient vectors bounded by `H_C ≥ 1`,
- external unit scalars `extScalar x : K`,
the cleared sum `D₀ ^ e₀ * stepSum` has `Poly T.vars K_deg` with
- `e₀ = 8 * (H_C + 1)^2 * (d + 1) * Y^2 + 8 * H_W^2 * (4 * d + 1)`,
- `K_deg = (denomDegree s + 1) * e₀`,
AND `ECSolve.Project.Valid.recover_branches` recovers the EXACT destination sphere chain-step sum
in `K` from the truncated branch sums `H_ε mod S^(K_deg + 1)` and `cut K_deg (D₀.2 ε)^e₀`! -/
theorem sphereStep_cleared_recover {s : ℕ} (T : Family.Data (Fin s) K) (H_pos : T.Positions)
    (axes : List (Fin s)) (haxes_nd : axes.Nodup) (haxes_mem : ∀ i, i ∈ axes)
    (nz : (Fin s → ℤ) → Bool) (hnz : ∀ v, nz v = true ↔ T.F.W v ≠ 0)
    (Y d M : ℕ) (hY : 1 < Y) (hY_odd : Odd Y)
    (j : Fin (oddSteps Y d 0 M).length)
    {α : Type*} (dom : Finset α)
    (v_ord : α → ℕ → Fin s → ℤ) (v_top : α → Fin s → ℤ) (v_q : α → ℕ → Fin s → ℤ)
    (extScalar : α → K)
    (H_W H_C : ℕ) (hHW : 1 ≤ H_W) (hHC : 1 ≤ H_C)
    (hb_ord : ∀ x ∈ dom, ∀ q, ∀ i, (v_ord x q i).natAbs ≤ H_W)
    (hb_top : ∀ x ∈ dom, ∀ i, (v_top x i).natAbs ≤ H_W)
    (hb_q : ∀ x ∈ dom, ∀ r, ∀ i, (v_q x r i).natAbs ≤ H_C) :
    let D₀ := denomCommon (familyRingData T) T.o axes nz
    let L₀ := denomDegree s
    let e_q := 8 * (H_C + 1) ^ 2 * ((d + 1) * (Y ^ 2 - 1))
    let e_w := 8 * H_W ^ 2 * (4 * d + 1)
    let e₀ := e_q + e_w
    let K_deg := (L₀ + 1) * e₀
    let f : Project.Ring (Fin s) K :=
      ∑ x ∈ dom, stepSummand T.frame Y d M j (v_ord x) (v_top x) (v_q x) (T.vars.C (extScalar x))
    D₀.1 ≠ 0 ∧
    Poly T.vars K_deg (D₀ ^ e₀ * f) ∧
    (∀ (U : Fin s → Bool → ECIdentity.Flatten.Jet K K_deg)
       (I : Fin s → ECIdentity.Flatten.Jet K K_deg),
       (∀ i b, U i b = cut K K_deg (T.Y i b)) →
       (∀ i, (U i true - U i false) * I i = 1) →
      (ECIdentity.Flatten.rep
        (∑ ε : Fin s → Bool,
          Project.jetWeight K_deg T.y₀ U I ε *
            (cut K K_deg ((D₀.2 ε) ^ e₀ * f.2 ε)))).eval 1 / (D₀.1 ^ e₀) = f.1) := by
  intro D₀ L₀ e_q e_w e₀ K_deg f
  obtain ⟨hD_ne, hD_poly, hW_all, hC_all⟩ := denomCommon_spec H_pos axes haxes_nd haxes_mem nz hnz
  have hcard_s : Fintype.card (Fin s) = s := Fintype.card_fin s
  rw [hcard_s] at hD_poly hW_all hC_all
  have hD_poly' : Poly T.vars (L₀ + 1) D₀ := hD_poly.mono (Nat.le_succ L₀)
  have hstep_props := oddSteps_props hY d 0 M (List.getElem_mem j.isLt)
  set c_j := ((oddSteps Y d 0 M)[j.val]'j.isLt).1
  set h_j := ((oddSteps Y d 0 M)[j.val]'j.isLt).2
  have hc_odd : Odd c_j := hstep_props.1
  have hc_lt : c_j < Y := hstep_props.2.2.1
  have hh_lt : h_j < d := by have := hstep_props.2.2.2.2; omega
  have ht_le : (oddSteps Y d 0 M).length ≤ 2 * d := oddSteps_length Y d 0 M
  -- Show each summand `x ∈ dom` is `Cleared T.vars D₀ (L₀ + 1) e₀`:
  have hsum_cleared : Degree.Cleared T.vars D₀ (L₀ + 1) e₀ f := by
    apply Degree.Cleared.sum
    intro x hx
    unfold stepSummand
    dsimp only
    -- 1. Quotient part: `c_j` and `h_j` copies of `Y`, total exponent `≤ e_q`
    have hq_c : Degree.Cleared T.vars D₀ (L₀ + 1) (8 * (H_C + 1) ^ 2 * (c_j ^ 2 - 1))
        (ECIdentity.Division.regular T.frame.curve T.frame.W T.frame.e 0 c_j (v_q x h_j)) := by
      unfold Degree.Cleared
      have h1 := hC_all H_C hHC c_j hc_odd (v_q x h_j) (hb_q x hx h_j)
      refine h1.mono ?_
      have hpos : 1 ≤ 8 * (H_C + 1) ^ 2 := by nlinarith
      have hmul : L₀ * (8 * (H_C + 1) ^ 2) + 1 ≤ (L₀ + 1) * (8 * (H_C + 1) ^ 2) := by nlinarith
      calc (L₀ * (8 * (H_C + 1) ^ 2) + 1) * (c_j ^ 2 - 1)
          ≤ ((L₀ + 1) * (8 * (H_C + 1) ^ 2)) * (c_j ^ 2 - 1) := Nat.mul_le_mul_right _ hmul
        _ = (L₀ + 1) * (8 * (H_C + 1) ^ 2 * (c_j ^ 2 - 1)) := by ring
    have hq_Y : ∀ r ∈ Finset.range h_j,
        Degree.Cleared T.vars D₀ (L₀ + 1) (8 * (H_C + 1) ^ 2 * (Y ^ 2 - 1))
          (ECIdentity.Division.regular T.frame.curve T.frame.W T.frame.e 0 Y (v_q x r)) := by
      intro r _
      unfold Degree.Cleared
      have h1 := hC_all H_C hHC Y hY_odd (v_q x r) (hb_q x hx r)
      refine h1.mono ?_
      have hpos : 1 ≤ 8 * (H_C + 1) ^ 2 := by nlinarith
      have hmul : L₀ * (8 * (H_C + 1) ^ 2) + 1 ≤ (L₀ + 1) * (8 * (H_C + 1) ^ 2) := by nlinarith
      calc (L₀ * (8 * (H_C + 1) ^ 2) + 1) * (Y ^ 2 - 1)
          ≤ ((L₀ + 1) * (8 * (H_C + 1) ^ 2)) * (Y ^ 2 - 1) := Nat.mul_le_mul_right _ hmul
        _ = (L₀ + 1) * (8 * (H_C + 1) ^ 2 * (Y ^ 2 - 1)) := by ring
    have hq_prod := Degree.Cleared.prod hq_Y
    have hq_all : Degree.Cleared T.vars D₀ (L₀ + 1) e_q
        (ECIdentity.Division.regular T.frame.curve T.frame.W T.frame.e 0 c_j (v_q x h_j) *
          ∏ r ∈ Finset.range h_j,
            ECIdentity.Division.regular T.frame.curve T.frame.W T.frame.e 0 Y (v_q x r)) := by
      refine (hq_c.mul hq_prod).mono hD_poly' ?_
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hcsq : c_j ^ 2 - 1 ≤ Y ^ 2 - 1 := by
        have := Nat.pow_le_pow_left hc_lt.le 2; omega
      have h1 : 8 * (H_C + 1) ^ 2 * (c_j ^ 2 - 1) ≤ 8 * (H_C + 1) ^ 2 * (Y ^ 2 - 1) :=
        Nat.mul_le_mul_left _ hcsq
      have h2 : h_j * (8 * (H_C + 1) ^ 2 * (Y ^ 2 - 1)) ≤ d * (8 * (H_C + 1) ^ 2 * (Y ^ 2 - 1)) :=
        Nat.mul_le_mul_right _ hh_lt.le
      have h3 : 8 * (H_C + 1) ^ 2 * (Y ^ 2 - 1) + d * (8 * (H_C + 1) ^ 2 * (Y ^ 2 - 1)) = e_q := by
        dsimp only [e_q]; ring
      omega
    -- 2. Ordinary net part: `v_top` + `2 * |rest|` copies of `W`, total exponent `≤ e_w`
    have hw_top : Degree.Cleared T.vars D₀ (L₀ + 1) (8 * H_W ^ 2) (T.frame.W (v_top x)) := by
      unfold Degree.Cleared
      exact (hW_all H_W hHW (v_top x) (hb_top x hx)).mono (Nat.mul_le_mul_right _ (Nat.le_succ L₀))
    have hw_rest : ∀ q ∈ ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val,
        Degree.Cleared T.vars D₀ (L₀ + 1) (8 * H_W ^ 2 * 2) ((T.frame.W (v_ord x q)) ^ 2) := by
      intro q _
      have h1 : Degree.Cleared T.vars D₀ (L₀ + 1) (8 * H_W ^ 2) (T.frame.W (v_ord x q)) := by
        unfold Degree.Cleared
        exact (hW_all H_W hHW (v_ord x q) (hb_ord x hx q)).mono (Nat.mul_le_mul_right _ (Nat.le_succ L₀))
      exact h1.pow 2
    have hw_prod := Degree.Cleared.prod hw_rest
    have hw_all : Degree.Cleared T.vars D₀ (L₀ + 1) e_w
        (T.frame.W (v_top x) *
          ∏ q ∈ ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val, (T.frame.W (v_ord x q)) ^ 2) := by
      refine (hw_top.mul hw_prod).mono hD_poly' ?_
      rw [Finset.sum_const, smul_eq_mul]
      have hrcard : (ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val).card ≤ 2 * d := by
        unfold ECIdentity.Telescope.rest
        have hsub : ((Finset.range ((oddSteps Y d 0 M).length + 1)).erase j.val).erase (j.val + 1) ⊆
            Finset.range ((oddSteps Y d 0 M).length + 1) :=
          (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have hmem1 : j.val ∈ Finset.range ((oddSteps Y d 0 M).length + 1) :=
          Finset.mem_range.mpr (by omega)
        have hmem2 : j.val + 1 ∈ (Finset.range ((oddSteps Y d 0 M).length + 1)).erase j.val :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1, Finset.card_range]
        omega
      have hmul : (ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val).card * (8 * H_W ^ 2 * 2) ≤
          (2 * d) * (8 * H_W ^ 2 * 2) := Nat.mul_le_mul_right _ hrcard
      have hring : 8 * H_W ^ 2 + (2 * d) * (8 * H_W ^ 2 * 2) = e_w := by dsimp only [e_w]; ring
      omega
    -- 3. Combine external constant scalar, quotient part, and ordinary net part:
    have hconst : Degree.Cleared T.vars D₀ (L₀ + 1) 0 (T.vars.C (extScalar x)) :=
      Degree.Cleared.constant (Poly.const (extScalar x))
    have hcomb := (hconst.mul hq_all).mul hw_all
    simpa only [zero_add] using hcomb
  refine ⟨hD_ne, hsum_cleared, ?_⟩
  intro U I hU hI
  have hrec := T.valid.recover_branches hsum_cleared le_rfl hU hI
    (u := fun ε => cut K K_deg ((D₀.2 ε) ^ e₀ * f.2 ε)) (fun ε => by simp only [map_mul, map_pow]; rfl)
  rw [hrec]
  change (D₀.1 ^ e₀ * f.1) / D₀.1 ^ e₀ = f.1
  exact mul_div_cancel_left₀ f.1 (pow_ne_zero e₀ hD_ne)

end ChainStepBridge

/-! ## Section 4: Asymptotic `overhead` Bounds on `sphereCols`, `denomDegree`, `e₀`, `K_deg` -/

theorem sphereCols_le_overhead {n : ℕ} (hn : 4 ≤ n) :
    (sphereCols (a n) (d n) (g n) : ℝ) ≤ 14 * √(n : ℝ) + 5 := by
  have hn1 : 1 < n := by omega
  have ha := a_le_two_sqrt hn1
  have hd := d_le_four_sqrt hn
  have hgd := g_mul_d_le_six_sqrt hn
  unfold sphereCols e1Cols
  push_cast
  linarith

/-- `denomDegree (sphereCols (a n) (d n) (g n)) ≤ overhead 320 n` for all `n ≥ 4`! -/
theorem denomDegree_sphereCols_le_overhead {n : ℕ} (hn : 4 ≤ n) :
    (denomDegree (sphereCols (a n) (d n) (g n)) : ℝ) ≤ overhead 320 n := by
  set s := sphereCols (a n) (d n) (g n)
  have hs : (s : ℝ) ≤ 14 * √(n : ℝ) + 5 := sphereCols_le_overhead hn
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  unfold denomDegree Height.cap
  have h16 : (16 : ℝ) ^ (4 * s + 6 + 1) = (2 : ℝ) ^ ((16 * s + 28 : ℕ) : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have h3 : (3 : ℝ) ^ (s - 1) ≤ (2 : ℝ) ^ ((2 * s : ℕ) : ℝ) := by
    have hle : (3 : ℕ) ≤ 2 ^ 2 := by decide
    have hp : 3 ^ (s - 1) ≤ (2 ^ 2) ^ (s - 1) := Nat.pow_le_pow_left hle _
    rw [← pow_mul] at hp
    have hp2 : 2 ^ (2 * (s - 1)) ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
    have hnat : ((3 ^ (s - 1) : ℕ) : ℝ) ≤ ((2 ^ (2 * s) : ℕ) : ℝ) := by exact_mod_cast hp.trans hp2
    rw [Real.rpow_natCast]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnat
  have h26 : (26 : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ) := by norm_num
  have hprod : (2 * 16 ^ (4 * s + 6 + 1) * (13 * 3 ^ (s - 1)) : ℝ) ≤
      (2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ ((16 * s + 28 : ℕ) : ℝ) * (2 : ℝ) ^ ((2 * s : ℕ) : ℝ) := by
    calc (2 * 16 ^ (4 * s + 6 + 1) * (13 * 3 ^ (s - 1)) : ℝ)
        = 26 * ((16 : ℝ) ^ (4 * s + 6 + 1)) * ((3 : ℝ) ^ (s - 1)) := by ring
      _ ≤ (2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ ((16 * s + 28 : ℕ) : ℝ) * (2 : ℝ) ^ ((2 * s : ℕ) : ℝ) := by
          rw [← h16]
          have h1 := mul_le_mul_of_nonneg_right h26 (by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ (4 * s + 6 + 1))
          exact mul_le_mul h1 h3 (by positivity) (by positivity)
  have hcomb : (2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ ((16 * s + 28 : ℕ) : ℝ) * (2 : ℝ) ^ ((2 * s : ℕ) : ℝ) =
      (2 : ℝ) ^ ((5 : ℝ) + (16 * s + 28 : ℕ) + (2 * s : ℕ)) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  calc (2 * 16 ^ (4 * s + 6 + 1) * (13 * 3 ^ (s - 1)) : ℕ)
      = (2 * 16 ^ (4 * s + 6 + 1) * (13 * 3 ^ (s - 1)) : ℝ) := by push_cast; ring
    _ ≤ (2 : ℝ) ^ ((5 : ℝ) + (16 * s + 28 : ℕ) + (2 * s : ℕ)) := by rw [← hcomb]; exact hprod
    _ ≤ overhead 320 n := by
        unfold overhead
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        linarith

end Sqrt12.CurveNetBridge

#print axioms Sqrt12.CurveNetBridge.signedBaseDigits_sum
#print axioms Sqrt12.CurveNetBridge.matrix_shift_compensate
#print axioms Sqrt12.CurveNetBridge.rawOrdVec_eq
#print axioms Sqrt12.CurveNetBridge.rawQuotVec_eq
#print axioms Sqrt12.CurveNetBridge.rawQuotVec_bound
#print axioms Sqrt12.CurveNetBridge.sphereStep_cleared_recover
#print axioms Sqrt12.CurveNetBridge.denomDegree_sphereCols_le_overhead
