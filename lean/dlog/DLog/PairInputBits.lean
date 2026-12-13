import DLog.PairRows
import DLog.PairReference
import DLog.PairFactor

/-!
# Bit bounds for the rectangular lattice data

The data and magnitude bounds here are polynomials in the rank, ambient
dimension and entry bit bounds. These estimates do not bound the number
of points visited by the direct reference evaluator.
-/

namespace DLog.PairRows

open Matrix Finset

variable {H J : ℕ}

theorem Height.neg {q : ℚ} (h : Height q H) : Height (-q) H := by
  rw [Height, Rat.neg_num, Int.natAbs_neg, Rat.neg_den]
  exact h

theorem Height.add {q r : ℚ} (hq : Height q H) (hr : Height r J) :
    Height (q + r) (H + J + 1) := by
  have hp : (q.den : ℤ) * r.den ≠ 0 := by positivity
  obtain ⟨c, hc, hd⟩ := Rat.num_den_mk hp (Rat.add_num_den q r)
  have hn : c ≠ 0 := by
    intro h
    rw [h, zero_mul] at hd
    exact hp hd
  rw [Height, pow_succ, pow_add]
  constructor
  · calc
      _ ≤ c.natAbs * (q + r).num.natAbs :=
        Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hn)
      _ = (q.num * r.den + q.den * r.num).natAbs := by rw [← Int.natAbs_mul, hc]
      _ ≤ (q.num * r.den).natAbs + ((q.den : ℤ) * r.num).natAbs := Int.natAbs_add_le _ _
      _ ≤ _ := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, mul_two]
        exact Nat.add_le_add (Nat.mul_le_mul hq.1 hr.2) (Nat.mul_le_mul hq.2 hr.1)
  · refine (Nat.le_of_dvd (Nat.mul_pos q.den_pos r.den_pos) (Rat.add_den_dvd q r)).trans ?_
    exact (Nat.mul_le_mul hq.2 hr.2).trans (Nat.le_mul_of_pos_right _ (by decide))

theorem Height.sum {ι : Type} {f : ι → ℚ} (s : Finset ι)
    (h : ∀ i, Height (f i) H) : Height (∑ i ∈ s, f i) (s.card * (H + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [Height]
  | @insert x s hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx, Nat.add_mul, one_mul]
    exact ((h x).add ih).mono (by omega)

def Entries {ι κ : Type} (M : Matrix ι κ ℚ) (H : ℕ) : Prop := ∀ i j, Height (M i j) H

def Coordinates {ι : Type} (x : ι → ℚ) (H : ℕ) : Prop := ∀ i, Height (x i) H

variable {ι κ ρ : Type}

theorem Entries.mono {M : Matrix ι κ ℚ} (h : Entries M H) (e : H ≤ J) :
    Entries M J := fun i j => (h i j).mono e

theorem Entries.transpose {M : Matrix ι κ ℚ} (h : Entries M H) : Entries Mᵀ H :=
  fun i j => h j i

theorem Entries.mul [Fintype κ] {A : Matrix ι κ ℚ} {B : Matrix κ ρ ℚ}
    (hA : Entries A H) (hB : Entries B J) :
    Entries (A * B) (Fintype.card κ * (H + J + 1)) := by
  intro i j
  rw [mul_apply, ← card_univ]
  exact Height.sum _ (fun t => (hA i t).mul (hB t j))

theorem Entries.mulVec [Fintype κ] {A : Matrix ι κ ℚ} {x : κ → ℚ}
    (hA : Entries A H) (hx : Coordinates x J) :
    Coordinates (A *ᵥ x) (Fintype.card κ * (H + J + 1)) := by
  intro i
  rw [← card_univ]
  exact Height.sum (f := fun t => A i t * x t) _ (fun t => (hA i t).mul (hx t))

section Realization

open PairPoisson (basis shift modulation)
open PairSquares (factor)
open RationalGeometry (castMatrix QMat QCols QV)

variable {m d k : ℕ}

/-- Common bit bound for all three arrays. The outer coordinates use
one scalar and the other coordinates involve at most two products. -/
def dataBits (d H J : ℕ) := H + J + d * (J + H + 1) + d * (J + d * (H + H + 1) + 1)

private theorem zero_height (H : ℕ) : Height 0 H :=
  (show Height 0 0 by norm_num [Height]).mono (Nat.zero_le _)

theorem data_bounds {σ : ℚ} {G : QMat d} {A : QCols k d} {R : QCols m d} {β c : QV d}
    (hs : Height σ H) (hG : Entries G H) (hA : Entries A H) (hR : Entries R J)
    (hβ : Coordinates β H) (hc : Coordinates c H) :
    let B := dataBits d H J
    Entries (basis σ A R) B ∧ Coordinates (shift k R c) B ∧ Coordinates (modulation k R G β) B := by
  have hx := hR.mul hA.transpose
  have ha := hR.mulVec hc
  have hy := hR.mulVec (hG.mulVec hβ)
  simp only [Fintype.card_fin] at hx ha hy
  unfold dataBits
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [basis, fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split
        · rw [mul_one]
          exact hs.mono (by omega)
        · rw [mul_zero]
          exact zero_height _
      | inr j => exact zero_height _
    | inr i =>
      cases j with
      | inl j => exact (hx i j).neg.mono (by omega)
      | inr j => exact (hR i j).mono (by omega)
  · intro i
    cases i with
    | inl i => exact zero_height _
    | inr i => exact (ha i).neg.mono (by omega)
  · intro i
    cases i with
    | inl i => exact zero_height _
    | inr i => exact (hy i).neg.mono (by omega)

/-- Applies to the stored rational inverse in a paired Gram output. -/
theorem inverse_data_bounds {σ : ℚ} {G Q : QMat d} {A : QCols k d} {β c : QV d}
    (hg : (castMatrix G).PosDef) (hq : Q = G⁻¹) (hs : Height σ H)
    (hG : Entries G H) (hA : Entries A H) (hβ : Coordinates β H) (hc : Coordinates c H) :
    let B := dataBits d H (16 * detBits d (4 * detBits d H) + 1)
    (factor Q).m ≤ rowBound d (4 * detBits d H) ∧
    Entries (basis σ A (factor Q).R) B ∧ Coordinates (shift k (factor Q).R c) B ∧
    Coordinates (modulation k (factor Q).R G β) B := by
  subst Q
  have hp : (castMatrix G⁻¹).PosDef := by rw [RationalGeometry.cast_inv]; exact hg.inv
  have he : HeightMatrix G⁻¹ (4 * detBits d H) := inverse hG
  exact ⟨factor_rows_bound hp he,
    data_bounds hs hG hA (factor_entry_bound hp he) hβ hc⟩

end Realization

section Majorant

open PairReference (plan budget majorant)

variable {n : ℕ} [Fintype ι]

def leftBits (n m H : ℕ) := n * (4 * detBits n (m * (H + H + 1)) + H + 1)

def widthBits (n m H : ℕ) := (1 + (n + m) + 2 * leftBits n m H) + 2

def massBits (n m H : ℕ) := widthBits n m H * n

theorem left_entries {F : Matrix ι (Fin n) ℚ} (h : Entries F H) :
    Entries (PairReference.left F) (leftBits n (Fintype.card ι) H) := by
  rw [PairReference.left, FastMatrix.tabulate_eq, RationalGeometry.inverse_eq]
  have hi : Entries (Fᵀ * F)⁻¹ (4 * detBits n (Fintype.card ι * (H + H + 1))) :=
    inverse (h.transpose.mul h)
  simpa only [Fintype.card_fin, leftBits] using hi.mul h.transpose

theorem center_entries {F : Matrix ι (Fin n) ℚ} {a : ι → ℚ} (h : Entries F H)
    (ha : Coordinates a H) :
    Coordinates (plan F a).center (Fintype.card ι * (leftBits n (Fintype.card ι) H + H + 1)) :=
  fun i => ((left_entries h).mulVec ha i).neg

private theorem sum_sq_le {M : Matrix (Fin n) ι ℚ} (h : Entries M H) :
    2 * (∑ i, ∑ j, (M i j)^2) ≤ (2 : ℚ)^(1 + (n + Fintype.card ι) + 2 * H) := by
  have hb : (∑ i, ∑ j, (M i j)^2) ≤ ∑ _ : Fin n, ∑ _ : ι, ((2 : ℚ)^H)^2 :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => sq_le_sq.mpr
      ((h i j).abs_le.trans (le_abs_self _))
  have hn : (n : ℚ) ≤ (2 : ℚ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hm : (Fintype.card ι : ℚ) ≤ (2 : ℚ)^Fintype.card ι :=
    by exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card ι)).le
  refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 2)).trans ?_
  rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
    pow_add, pow_add, pow_one, pow_add, Nat.mul_comm 2 H, pow_mul]
  simp only [mul_assoc]
  gcongr

/-- The width in the absolute tail estimate has polynomial bit length. -/
theorem width_le {F : Matrix ι (Fin n) ℚ} (h : Entries F H) (a : ι → ℚ) :
    1 + (plan F a).width ≤ 2 ^ widthBits n (Fintype.card ι) H := by
  let s := 1 + (n + Fintype.card ι) + 2 * leftBits n (Fintype.card ι) H
  have hc : ⌈2 * (∑ i, ∑ j, (PairReference.left F i j)^2)⌉₊ ≤ 2^s := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact sum_sq_le (left_entries h)
  have hs := (Nat.sqrt_le_self _).trans hc
  have hp := Nat.one_le_two_pow (n := s)
  rw [widthBits, pow_add _ _ 2, plan]
  dsimp only
  change 1 + (_ + 1) ≤ 2^s * 2^2
  omega

theorem power_le {F : Matrix ι (Fin n) ℚ} (h : Entries F H) (a : ι → ℚ) :
    (1 + (plan F a).width)^n ≤ 2 ^ massBits n (Fintype.card ι) H := by
  rw [massBits, pow_mul]
  exact Nat.pow_le_pow_left (width_le h a) _

theorem budget_le {F : Matrix ι (Fin n) ℚ} (h : Entries F H) (a : ι → ℚ) (t : ℕ) :
    budget (plan F a) t ≤ massBits n (Fintype.card ι) H + (t + 1) :=
  Nat.add_le_add_right (Nat.clog_le_of_le_pow (power_le h a)) _

/-- A binary mass bound for arbitrary translations, in terms of the
original rational basis alone. -/
theorem majorant_sum_le {F : Matrix ι (Fin n) ℚ} (hf : Function.Injective F.mulVec)
    (h : Entries F H) (a : ι → ℚ) :
    (∑' z, majorant F a z) ≤ (2 : ℝ)^massBits n (Fintype.card ι) H :=
  (PairReference.sum_majorant hf a).2.trans (by exact_mod_cast power_le h a)

/-- The phase never increases this absolute bound for the theta sum. -/
theorem lattice_norm_le {F : Matrix ι (Fin n) ℚ} (hf : Function.Injective F.mulVec)
    (h : Entries F H) (a ξ : ι → ℚ) :
    ‖PairNode.lattice F a ξ‖ ≤ (2 : ℝ)^massBits n (Fintype.card ι) H := by
  let f := fun z => (PairReference.scalar F a ξ z).exactValue
  have hm : ∀ z, ‖f z‖ ≤ majorant F a z := by
    intro z
    have hp : 0 ≤ (PairReference.energy F a z : ℝ) := by
      exact_mod_cast PairReference.energy_nonneg F a z
    unfold f
    rw [PairReference.norm_scalar, majorant, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  have hg := (PairReference.sum_majorant hf a).1
  have hs := hg.of_nonneg_of_le (fun z => norm_nonneg (f z)) hm
  have he : (∑' z, f z) = PairNode.lattice F a ξ := by
    unfold f at hs ⊢
    simp_rw [PairReference.scalar_eq] at hs ⊢
    exact (PairPoisson.theta_reindex (PairReference.embed_injective hf) _ _ hs).2
  rw [← he]
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum hm hg).trans (majorant_sum_le hf h a))

end Majorant

/-- The extra guard bits for the inverse square root are polynomial as well. -/
theorem determinant_guard {n : ℕ} {G : RationalGeometry.QMat n} (h : HeightMatrix G H) :
    PairFactor.detBits G.det ≤ 2 * detBits n H + 1 := by
  have hi := (determinant h).inv.abs_le
  have he : ⌈G.det⁻¹⌉₊ ≤ 2 ^ (detBits n H + detBits n H) := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (le_abs_self _).trans hi
  apply Nat.clog_le_of_le_pow
  rw [two_mul, pow_succ]
  have := Nat.one_le_two_pow (n := detBits n H + detBits n H)
  omega

end DLog.PairRows
