import DLog.PairSquares
import DLog.LLLPotential

/-!
# Polynomial row count for the rational rectangular realization

All pivots in the actual elimination are quotients of consecutive leading
principal minors. Common denominators and the determinant expansion give
a uniform bound in terms of the dimension and entry bit lengths.
-/

namespace DLog.PairRows

open Matrix Finset PairSquares
open RationalGeometry (QMat castMatrix)
open RationalLLL (coefficients project leading_det_pos leading_det_succ)
open GramData (leading)
open GramMatrix (Valid)

variable {n k H J : ℕ}

/-- A bound on the normalized numerator and denominator. -/
def Height (q : ℚ) (H : ℕ) : Prop := q.num.natAbs ≤ 2^H ∧ q.den ≤ 2^H

theorem Height.mono {q : ℚ} (h : Height q H) (e : H ≤ J) : Height q J :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) e),
    h.2.trans (Nat.pow_le_pow_right (by decide) e)⟩

theorem Height.inv {q : ℚ} (h : Height q H) : Height q⁻¹ H := by
  by_cases he : q = 0
  · simp [he, Height, Nat.one_le_two_pow]
  · rw [Height, Rat.den_inv_of_ne_zero he]
    have hp := Rat.den_inv_of_ne_zero (inv_ne_zero he)
    rw [inv_inv] at hp
    exact ⟨hp.symm.trans_le h.2, h.1⟩

theorem Height.mul {q r : ℚ} (hq : Height q H) (hr : Height r J) :
    Height (q * r) (H + J) := by
  have h := congrArg Int.natAbs (Rat.num_mul_num_eq_num_mul_gcd q r)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h
  have hg := Nat.gcd_pos_of_pos_right (q.num.natAbs * r.num.natAbs) (Nat.mul_pos q.den_pos r.den_pos)
  rw [Height, pow_add]
  exact ⟨(Nat.le_mul_of_pos_right _ hg).trans (h.symm.trans_le (Nat.mul_le_mul hq.1 hr.1)),
    (Nat.le_of_dvd (Nat.mul_pos q.den_pos r.den_pos) (Rat.mul_den_dvd q r)).trans
      (Nat.mul_le_mul hq.2 hr.2)⟩

theorem Height.div {q r : ℚ} (hq : Height q H) (hr : Height r J) :
    Height (q / r) (H + J) := by rw [div_eq_mul_inv]; exact hq.mul hr.inv

theorem Height.places_le {q : ℚ} (h : Height q H) : places q ≤ H + 1 := by
  have hp : q.num.natAbs * q.den ≤ 4 ^ H := by
    rw [show 4 = (2 : ℕ) ^ 2 by decide, ← pow_mul, Nat.mul_comm 2, pow_mul, sq]
    exact Nat.mul_le_mul h.1 h.2
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have := Nat.one_le_pow H 4 (by decide)
  omega

def HeightMatrix (G : QMat n) (H : ℕ) : Prop := ∀ i j, Height (G i j) H

def detBits (n H : ℕ) := (n + H*n*n + H) * n

private def common (G : QMat n) := ∏ i, ∏ j, (G i j).den

private theorem common_pos (G : QMat n) : 0 < common G :=
  prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _

private theorem common_bound {G : QMat n} (h : HeightMatrix G H) : common G ≤ 2^(H*n*n) := by
  rw [pow_mul, pow_mul]
  calc
    _ ≤ ∏ _ : Fin n, ∏ _ : Fin n, (2 : ℕ)^H := by
      apply prod_le_prod'
      intro i _
      exact prod_le_prod' fun j _ => (h i j).2
    _ = _ := by simp

private theorem integral (G : QMat n) (i j : Fin n) :
    ∃ a : ℤ, ((common G : ℚ) • G) i j = (a : ℚ) := by
  have hd : (G i j).den ∣ common G :=
    dvd_trans (dvd_prod_of_mem (fun j => (G i j).den) (mem_univ j))
      (dvd_prod_of_mem (fun i => ∏ j, (G i j).den) (mem_univ i))
  obtain ⟨a, ha⟩ := hd
  refine ⟨(G i j).num * a, ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, ha, Nat.cast_mul, mul_right_comm,
    Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]

theorem Height.abs_le {q : ℚ} (h : Height q H) : |q| ≤ (2 : ℚ)^H := by
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hn : |(q.num : ℚ)| ≤ (2 : ℚ)^H := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h.1
  have he := congrArg (fun x : ℚ => |x|) (Rat.den_mul_eq_num q)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ q.den)] at he
  exact (le_mul_of_one_le_left (abs_nonneg q) hd).trans (he.trans_le hn)

theorem Height.int {a : ℤ} (h : a.natAbs ≤ 2^H) : Height (a : ℚ) H := by
  simpa only [Height, Rat.num_intCast, Rat.den_intCast] using
    And.intro h (Nat.one_le_two_pow (n := H))

private theorem scaled_det_le {G : QMat n} (h : HeightMatrix G H) :
    |((common G : ℚ) • G).det| ≤ (2 : ℚ) ^ detBits n H := by
  have hd : (common G : ℚ) ≤ (2 : ℚ)^(H*n*n) := by exact_mod_cast common_bound h
  have hb (i j : Fin n) :
      |((common G : ℚ) • G) i j| ≤ (2 : ℚ) ^ (H*n*n + H) := by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_add]
    exact mul_le_mul hd (h i j).abs_le (abs_nonneg _) (by positivity)
  have hs := Matrix.det_le (abv := AbsoluteValue.abs) (A := (common G : ℚ) • G) hb
  rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at hs
  have hf : (n.factorial : ℚ) ≤ ((2 : ℚ)^n)^n := by
    exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  refine hs.trans ((mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq ?_)
  rw [← mul_pow, ← pow_add, detBits, pow_mul, add_assoc n]

private theorem integral_det (G : QMat n) :
    ∃ b : ℤ, ((common G : ℚ) • G).det = (b : ℚ) := by
  choose f hf using integral G
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of f
  have he : (common G : ℚ) • G = M.map (fun x => (x : ℚ)) := by
    ext i j
    exact hf i j
  exact ⟨M.det, by rw [he, Int.cast_det]⟩

/-- A minor of order n has polynomial numerator and denominator bit lengths. -/
theorem determinant {G : QMat n} (h : HeightMatrix G H) :
    Height G.det (detBits n H + detBits n H) := by
  obtain ⟨b, hb⟩ := integral_det G
  have hn : b.natAbs ≤ 2^(detBits n H) := by
    have he := scaled_det_le h
    rw [hb, ← Int.cast_abs, ← Int.natCast_natAbs] at he
    exact_mod_cast he
  have hd : common G ^ n ≤ 2 ^ detBits n H := by
    refine (Nat.pow_le_pow_left (common_bound h) n).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n (by omega))
  have hr : Height (((common G ^ n : ℕ) : ℤ) : ℚ) (detBits n H) :=
    Height.int (by simpa only [Int.natAbs_natCast] using hd)
  have hq := (Height.int hn).div hr
  have he : (b : ℚ) / (((common G ^ n : ℕ) : ℤ) : ℚ) = G.det := by
    have hp : 0 < (common G : ℚ) := by exact_mod_cast common_pos G
    rw [← hb, det_smul, Fintype.card_fin, Int.cast_natCast, Nat.cast_pow]
    field_simp
  rwa [he] at hq

theorem detBits_mono (hk : k ≤ n) : detBits k H ≤ detBits n H := by
  unfold detBits
  gcongr

theorem subdet {G : QMat n} (h : HeightMatrix G H) (hk : k ≤ n) (u v : Fin k → Fin n) :
    Height (G.submatrix u v).det (detBits n H + detBits n H) :=
  (determinant (G := G.submatrix u v) (H := H) fun i j => h (u i) (v j)).mono
    (Nat.add_le_add (detBits_mono hk) (detBits_mono hk))

private theorem neg_one_pow (k : ℕ) : Height ((-1 : ℚ)^k) 0 := by
  induction k with
  | zero => norm_num [Height]
  | succ k ih =>
    rw [pow_succ, mul_neg_one, Height, Rat.neg_num, Int.natAbs_neg, Rat.neg_den]
    exact ih

/-- Same height convention for the entries of the inverse, using signed cofactors. -/
theorem inverse {G : QMat n} (h : HeightMatrix G H) :
    HeightMatrix G⁻¹ (4 * detBits n H) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    intro i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      adjugate_fin_succ_eq_det_submatrix]
    have hs := subdet h (Nat.le_succ n) j.succAbove i.succAbove
    exact ((determinant h).inv.mul ((neg_one_pow _).mul hs)).mono (by omega)

private theorem valid_project {G : QMat (n + 1)} (hg : Valid G) :
    Valid (project G (coefficients G)) := by
  obtain ⟨F, hf, he⟩ := hg
  obtain ⟨U, hu, hp⟩ := Triangular.triangularize hf
  have hr : castMatrix G = (U * F)ᵀ * (U * F) := by
    rw [he, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul]
  have ht : Triangular.Positive ((U * F).submatrix Fin.succ Fin.succ) :=
    ⟨fun {_ _} h => hp.upper (Fin.succ_lt_succ_iff.mpr h), fun i => hp.diag i.succ⟩
  exact ⟨_, ht.det_pos.ne', RationalLLL.projected_gram hp hr⟩

/-- The digit budgets recorded by elimination depend only on ratios of
two consecutive leading principal minors of the original matrix. -/
theorem budget_eq {G : QMat n} (hg : Valid G) {b : ℕ} (hb : b ∈ budgets G) :
    ∃ j < n, b = places ((leading G (j + 1)).det / (leading G j).det) := by
  induction n with
  | zero => simp [budgets] at hb
  | succ n ih =>
    rw [budgets, FastMatrix.tabulate_eq, List.mem_cons] at hb
    rcases hb with hb | hb
    · refine ⟨0, Nat.succ_pos _, ?_⟩
      rw [leading_det_succ hg (Nat.zero_le n), det_isEmpty, det_isEmpty, mul_one, div_one]
      exact hb
    · obtain ⟨j, hj, he⟩ := ih (valid_project hg) hb
      have hp : G 0 0 ≠ 0 := by
        have h := leading_det_pos hg (Nat.succ_le_succ (Nat.zero_le n))
        rw [leading_det_succ hg (Nat.zero_le n), det_isEmpty, mul_one] at h
        exact h.ne'
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      rw [leading_det_succ hg (Nat.succ_le_of_lt hj), leading_det_succ hg hj.le,
        mul_div_mul_left _ _ hp]
      exact he

theorem leading_height {G : QMat n} (h : HeightMatrix G H) (hk : k ≤ n) :
    Height (leading G k).det (detBits n H + detBits n H) := by
  rw [leading, dif_pos hk]
  exact subdet h hk _ _

def rowBound (n H : ℕ) : ℕ := 3 * (n * (4 * detBits n H + 1))

theorem factor_rows_bound {G : QMat n} (hg : (castMatrix G).PosDef) (h : HeightMatrix G H) :
    (factor G).m ≤ rowBound n H := by
  obtain ⟨U, hu, hd⟩ := PairPoisson.factor_exists hg
  have hv : Valid G := ⟨U, hd, hu.symm⟩
  have hb (b : ℕ) (hmem : b ∈ budgets G) : b ≤ 4 * detBits n H + 1 := by
    obtain ⟨j, hj, rfl⟩ := budget_eq hv hmem
    exact ((leading_height h (Nat.succ_le_of_lt hj)).div
      (leading_height h hj.le)).places_le.trans (by omega)
  have hsum := List.sum_le_card_nsmul _ _ hb
  rw [(rows_length G).1, smul_eq_mul] at hsum
  exact (factor_rows _).trans (Nat.mul_le_mul_left 3 hsum)

/-- The number of ambient rows added to the outer block is polynomial
in the original rank and the bit bounds on the input form. -/
theorem inverseFactor_rows_bound {G : QMat n} (hg : (castMatrix G).PosDef)
    (h : HeightMatrix G H) :
    (inverseFactor G).m ≤ rowBound n (4 * detBits n H) := by
  rw [inverseFactor, RationalGeometry.inverse_eq]
  exact factor_rows_bound (by rw [RationalGeometry.cast_inv]; exact hg.inv) (inverse h)

section Entries

private theorem digit_height {t a : ℕ} {x : ℚ} (h : x ∈ digits t a) : Height x t := by
  induction t generalizing a x with
  | zero => simp [digits] at h
  | succ t ih =>
    rw [digits, List.mem_append] at h
    rcases h with h | h
    · have he : x = 1 := (List.mem_replicate.mp h).2
      rw [he]
      exact (show Height 1 0 by norm_num [Height]).mono (Nat.zero_le _)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      rw [Nat.add_comm t]
      exact (show Height 2 1 by norm_num [Height]).mul (ih hy)

private theorem split_height {q x : ℚ} (hq : Height q H) (h : x ∈ PairSquares.split q) :
    Height x (2 * H + 1) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  have hd : Height (q.den : ℚ) H := by
    simpa only [Height, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast] using
      And.intro hq.2 (Nat.one_le_two_pow (n := H))
  exact (hd.inv.mul (digit_height ha)).mono (by have := hq.places_le; omega)

private theorem row_height {G : QMat (n + 1)} (h : HeightMatrix G H) (i : Fin (n + 1)) :
    Height (row (coefficients G) i) (2 * H) := by
  cases i using Fin.cases with
  | zero =>
    rw [PairSquares.row, Fin.cons_zero]
    exact (show Height 1 0 by norm_num [Height]).mono (Nat.zero_le _)
  | succ i =>
    rw [PairSquares.row, Fin.cons_succ, coefficients, Vector.get_ofFn, two_mul]
    exact (h _ _).div (h _ _)

/-- Add the first pivot to an arbitrary row or column selection. -/
private def prepend (f : Fin k → Fin n) : Fin (k + 1) → Fin (n + 1) :=
  Fin.cons 0 fun i => (f i).succ

/-- A minor after eliminating the first column comes from a bordered
minor before elimination, divided by the same pivot. -/
private theorem minor_step {G : QMat (n + 1)} (hp : G 0 0 ≠ 0) (u v : Fin k → Fin n) :
    (G.submatrix (prepend u) (prepend v)).det =
      G 0 0 * ((project G (coefficients G)).submatrix u v).det := by
  let M := G.submatrix (prepend u) (prepend v)
  let c := fun i : Fin (k + 1) => if i = 0 then 0 else -(M i 0 / G 0 0)
  let B : QMat (k + 1) := Matrix.of fun i j => M i j + c i * M 0 j
  have hm : M 0 0 = G 0 0 := rfl
  have hb : B.det = M.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ => rfl)
  have hz (i : Fin (k + 1)) (hi : i ≠ 0) : B i 0 = 0 := by
    simp [B, c, hi, hm, div_mul_cancel₀ _ hp]
  have hs : B.submatrix Fin.succ Fin.succ =
      (project G (coefficients G)).submatrix u v := by
    ext i j
    simp [B, c, M, prepend, project, coefficients]
    ring
  change M.det = _
  rw [← hb, Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · rw [Fin.succAbove_zero, hs]
    simp [B, c, hm]
  · intro i _ hi
    rw [hz i hi, mul_zero, zero_mul]
  · simp

/-- During elimination all minors can be multiplied by the same nonzero
rational number to recover minors of the original matrix. -/
private def BoundedMinors (M : QMat n) (B : ℕ) : Prop :=
  ∃ s : ℚ, s ≠ 0 ∧ ∀ k ≤ n, ∀ u v : Fin k → Fin n, Height (s * (M.submatrix u v).det) B

private theorem bounded_of_height {M : QMat n} (h : HeightMatrix M H) :
    BoundedMinors M (detBits n H + detBits n H) := by
  refine ⟨1, one_ne_zero, fun k hk u v => ?_⟩
  rw [one_mul]
  exact subdet h hk u v

private theorem bounded_project {M : QMat (n + 1)} (h : BoundedMinors M H)
    (hp : M 0 0 ≠ 0) : BoundedMinors (project M (coefficients M)) H := by
  obtain ⟨s, hs, hb⟩ := h
  refine ⟨s * M 0 0, mul_ne_zero hs hp, fun k hk u v => ?_⟩
  rw [mul_assoc, ← minor_step hp]
  exact hb (k + 1) (Nat.succ_le_succ hk) _ _

private theorem height_of_bounded {M : QMat (n + 1)} (h : BoundedMinors M H) :
    HeightMatrix M (2 * H) := by
  obtain ⟨s, hs, hb⟩ := h
  have h0 := hb 0 (Nat.zero_le _) Fin.elim0 Fin.elim0
  rw [det_isEmpty, mul_one] at h0
  intro i j
  have he := hb 1 (Nat.succ_pos _) (fun _ => i) (fun _ => j)
  rw [det_fin_one, submatrix_apply] at he
  have hq := he.div h0
  rwa [mul_div_cancel_left₀ _ hs, ← two_mul] at hq

private theorem rows_height {M : QMat n} (hm : Valid M) (hb : BoundedMinors M H)
    (v : RationalGeometry.QV n) (hv : v ∈ rows M) (i : Fin n) : Height (v i) (8 * H + 1) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hp : M 0 0 ≠ 0 := by
      have h := leading_det_pos hm (Nat.succ_le_succ (Nat.zero_le n))
      rw [leading_det_succ hm (Nat.zero_le n), det_isEmpty, mul_one] at h
      exact h.ne'
    have hM := height_of_bounded hb
    rw [rows, FastMatrix.tabulate_eq, List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      rw [Pi.smul_apply, smul_eq_mul]
      exact ((split_height (hM 0 0) hx).mul (row_height hM i)).mono (by omega)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
      cases i using Fin.cases with
      | zero =>
        rw [PairSquares.extend, Fin.cons_zero]
        exact (show Height 0 0 by norm_num [Height]).mono (Nat.zero_le _)
      | succ i =>
        rw [PairSquares.extend, Fin.cons_succ]
        exact ih (valid_project hm) (bounded_project hb hp) y hy i

/-- Polynomial bit bound for every rational output entry. -/
theorem factor_entry_bound {G : QMat n} (hg : (castMatrix G).PosDef) (h : HeightMatrix G H)
    (i : Fin (factor G).m) (j : Fin n) :
    Height ((factor G).R i j) (16 * detBits n H + 1) := by
  obtain ⟨U, hu, hd⟩ := PairPoisson.factor_exists hg
  have hv : Valid G := ⟨U, hd, hu.symm⟩
  have hall (i : Fin (rows G).length) :
      Height ((rows G)[i.val] j) (16 * detBits n H + 1) := by
    exact (rows_height hv (bounded_of_height h) _ (List.getElem_mem i.isLt) j).mono (by omega)
  revert i
  rw [factor, FastMatrix.tabulate_eq]
  intro i
  change Height (((rows G).toArray[i.val]'(by rw [List.size_toArray]; exact i.isLt)) j) _
  rw [List.getElem_toArray]
  exact hall i

theorem inverseFactor_entry_bound {G : QMat n} (hg : (castMatrix G).PosDef)
    (h : HeightMatrix G H) (i : Fin (inverseFactor G).m) (j : Fin n) :
    Height ((inverseFactor G).R i j) (16 * detBits n (4 * detBits n H) + 1) := by
  revert i
  rw [inverseFactor, RationalGeometry.inverse_eq]
  exact fun i => factor_entry_bound (by rw [RationalGeometry.cast_inv]; exact hg.inv) (inverse h) i j

end Entries

end DLog.PairRows
