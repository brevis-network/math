import DLog.PairPoisson
import DLog.RationalLLL

/-!
# A rectangular rational factor of a positive definite matrix

Exact rational elimination gives one positive pivot per column. The base
four digits group pairs of binary digits of the numerator times the
denominator. A digit contributes at most three identical squares. This
constructs a rational factor without integer factorization.
-/

namespace DLog.PairSquares

open Matrix
open RationalGeometry (QMat QV QCols castMatrix)
open RationalLLL (coefficients project)
open FastMatrix (tabulate tabulate_eq)
open Triangular (Positive Mat)

section Digits

/-- Decompose the first t base-four digits of n as a list of squares. -/
def digits : ℕ → ℕ → List ℚ
  | 0, _ => []
  | t + 1, n => List.replicate (n % 4) 1 ++ (digits t (n / 4)).map (2 * ·)

theorem digits_length (t n : ℕ) : (digits t n).length ≤ 3 * t := by
  induction t generalizing n with
  | zero => simp [digits]
  | succ t ih =>
    simp only [digits, List.length_append, List.length_replicate, List.length_map]
    have := ih (n / 4)
    omega

def squares (xs : List ℚ) : ℚ := (xs.map fun x => x ^ 2).sum

theorem squares_scale (xs : List ℚ) (q : ℚ) :
    squares (xs.map (q * ·)) = q ^ 2 * squares xs := by
  simp only [squares, List.map_map, Function.comp_def, mul_pow]
  exact List.sum_map_mul_left _ _ _

theorem digits_sum (t n : ℕ) (h : n < 4 ^ t) : squares (digits t n) = (n : ℚ) := by
  induction t generalizing n with
  | zero =>
    rw [pow_zero, Nat.lt_one_iff] at h
    simp [digits, squares, h]
  | succ t ih =>
    rw [pow_succ] at h
    have hd := ih (n / 4) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr h)
    rw [digits, show ∀ l r, squares (l ++ r) = squares l + squares r by
      intros; simp [squares], squares_scale, hd]
    have he : squares (List.replicate (n % 4) 1) = ((n % 4 : ℕ) : ℚ) := by
      simp [squares]
    rw [he, show (2 : ℚ)^2 = 4 by norm_num]
    exact_mod_cast Nat.mod_add_div n 4

def places (q : ℚ) : ℕ := Nat.clog 4 (q.num.natAbs * q.den + 1)

/-- The square roots of the natural summands are divided by the denominator. -/
def split (q : ℚ) : List ℚ :=
  (digits (places q) (q.num.natAbs * q.den)).map ((q.den : ℚ)⁻¹ * ·)

theorem split_length (q : ℚ) : (split q).length ≤ 3 * places q := by
  rw [split, List.length_map]
  exact digits_length _ _

theorem split_sum {q : ℚ} (hq : 0 ≤ q) : squares (split q) = q := by
  have hn : q.num.natAbs * q.den < 4 ^ places q :=
    Nat.le_pow_clog (by decide : 1 < 4) _
  have hs : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos q).ne'
  rw [split, squares_scale, digits_sum _ _ hn, Nat.cast_mul, hs, ← Rat.den_mul_eq_num]
  field_simp

end Digits

variable {n : ℕ}

/-- Leading row of a unit upper triangular factor. -/
def row (u : Vector ℚ n) : QV (n + 1) := Fin.cons (1 : ℚ) u.get

def extend (v : QV n) : QV (n + 1) := Fin.cons (0 : ℚ) v

/-- Each elimination step emits the rows for the pivot before the remaining rows. -/
def rows : {n : ℕ} → QMat n → List (QV n)
  | 0, _ => []
  | _ + 1, G =>
    let u := coefficients G
    let rs := rows (tabulate (project G u))
    ((split (G 0 0)).map fun x => x • row u) ++ rs.map extend

/-- Recorded digit budgets of the exact rational pivots. -/
def budgets : {n : ℕ} → QMat n → List ℕ
  | 0, _ => []
  | _ + 1, G => places (G 0 0) :: budgets (tabulate (project G (coefficients G)))

theorem rows_length (G : QMat n) :
    (budgets G).length = n ∧ (rows G).length ≤ 3 * (budgets G).sum := by
  induction n with
  | zero => simp [rows, budgets]
  | succ n ih =>
    obtain ⟨hl, hr⟩ := ih (tabulate (project G (coefficients G)))
    have := split_length (G 0 0)
    simp only [rows, budgets, List.length_cons, List.length_append, List.length_map, List.sum_cons]
    omega

private def entry (rs : List (QV n)) (i j : Fin n) : ℚ :=
  (rs.map fun v => v i * v j).sum

private theorem entry_append (rs rt : List (QV n)) (i j : Fin n) :
    entry (rs ++ rt) i j = entry rs i j + entry rt i j := by
  simp [entry]

private theorem entry_head (xs : List ℚ) (u : QV n) (i j : Fin n) :
    entry (xs.map fun q => q • u) i j = squares xs * (u i * u j) := by
  induction xs with
  | nil => simp [entry, squares]
  | cons q xs ih =>
    simp only [entry, squares, List.map_cons, List.sum_cons, Pi.smul_apply, smul_eq_mul] at ih ⊢
    rw [ih]
    ring

private theorem entry_zero (rs : List (QV n)) (i : Fin (n + 1)) :
    entry (rs.map extend) 0 i = 0 ∧ entry (rs.map extend) i 0 = 0 := by
  simp [entry, Function.comp_def, extend]

private theorem entry_succ (rs : List (QV n)) (i j : Fin n) :
    entry (rs.map extend) i.succ j.succ = entry rs i j := by
  simp [entry, Function.comp_def, extend]

private theorem rows_entry {G : QMat n} {U : Mat n}
    (hu : Positive U) (hg : castMatrix G = Uᵀ * U) (i j : Fin n) :
    entry (rows G) i j = G i j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hp : 0 < G 0 0 := by
      have hp : 0 < (G 0 0 : ℝ) := by
        rw [RationalLLL.gram_first hu hg]
        exact mul_pos (hu.diag _) (hu.diag _)
      exact_mod_cast hp
    have he (a : Fin (n + 1)) : G 0 a = G a 0 := by
      have ht : (castMatrix G)ᵀ = castMatrix G := by rw [hg, transpose_mul, transpose_transpose]
      have hs : (G 0 a : ℝ) = (G a 0 : ℝ) := congrArg (fun H => H a 0) ht
      exact_mod_cast hs
    have ht : Positive (U.submatrix Fin.succ Fin.succ) :=
      ⟨fun {_ _} h => hu.upper (Fin.succ_lt_succ_iff.mpr h), fun a => hu.diag a.succ⟩
    have hi := ih ht (RationalLLL.projected_gram hu hg)
    simp only [rows, tabulate_eq, entry_append, entry_head, split_sum hp.le]
    cases i using Fin.cases with
    | zero =>
      rw [(entry_zero _ _).1, add_zero]
      cases j using Fin.cases with
      | zero => simp [row]
      | succ j =>
        simp only [row, Fin.cons_zero, Fin.cons_succ, one_mul, coefficients, Vector.get_ofFn]
        field_simp
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rw [(entry_zero _ _).2, add_zero, ← he i.succ]
        simp only [row, Fin.cons_zero, Fin.cons_succ, mul_one, coefficients, Vector.get_ofFn]
        field_simp
      | succ j =>
        rw [entry_succ, hi]
        simp only [row, Fin.cons_succ, coefficients, Vector.get_ofFn, project, of_apply]
        rw [he i.succ]
        field_simp
        ring

/-- Store the row count with the rational rectangular matrix. -/
structure Factor (n : ℕ) where
  m : ℕ
  R : QCols m n

private def pack (rs : List (QV n)) : Factor n :=
  let a := rs.toArray
  ⟨rs.length, of fun i j => (a[i.val]'(by simp [a])) j⟩

private theorem pack_entry (rs : List (QV n)) (i j : Fin n) :
    ((pack rs).Rᵀ * (pack rs).R) i j = entry rs i j := by
  rw [mul_apply, ← List.sum_ofFn]
  simp only [transpose_apply, pack, of_apply, List.getElem_toArray]
  exact congrArg List.sum (List.ofFn_getElem_eq_map rs (fun v => v i * v j))

/-- A complete factorization. The matrix at each step is cached before
recursion to prevent repeated evaluation of previous Schur complements. -/
def factor (G : QMat n) : Factor n := pack (rows (tabulate G))

theorem factor_rows (G : QMat n) :
    (factor G).m ≤ 3 * (budgets G).sum := by
  rw [factor, tabulate_eq]
  exact (rows_length G).2

theorem factor_eq {G : QMat n} (hg : (castMatrix G).PosDef) :
    (factor G).Rᵀ * (factor G).R = G := by
  obtain ⟨F, he, hf⟩ := PairPoisson.factor_exists hg
  obtain ⟨U, hu, hp⟩ := Triangular.triangularize hf
  have hr : castMatrix G = (U * F)ᵀ * (U * F) := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul, he]
  rw [factor, tabulate_eq]
  ext i j
  rw [pack_entry]
  exact rows_entry hp hr i j

/-- The inverse form needed for the real-node Poisson sum. -/
def inverseFactor (G : QMat n) : Factor n := factor (RationalGeometry.inverse G)

theorem inverseFactor_eq {G : QMat n} (hg : (castMatrix G).PosDef) :
    (inverseFactor G).Rᵀ * (inverseFactor G).R = G⁻¹ := by
  rw [inverseFactor, RationalGeometry.inverse_eq]
  exact factor_eq (by rw [RationalGeometry.cast_inv]; exact hg.inv)

theorem inverseFactor_rows (G : QMat n) :
    (inverseFactor G).m ≤ 3 * (budgets G⁻¹).sum := by
  rw [inverseFactor, RationalGeometry.inverse_eq]
  exact factor_rows _

end DLog.PairSquares
