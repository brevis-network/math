import DLog.RationalLLL

/-!
# A square rational approximation to a positive quadratic form

Take exact rational Schur complements. Replace the square root of each
positive pivot by an upper rational approximation. The same relative
factor is valid for the sum of the squares, in every dimension.
-/

namespace DLog.SquareApprox

open Matrix
open DLog.RationalGeometry (QMat QV)
open DLog.RationalLLL (coefficients project)
open DLog.FastMatrix (tabulate tabulate_eq)

variable {n : ℕ}

private def radicand (d : ℚ) (p : ℕ) : ℕ :=
  d.num.natAbs * d.den * (2 ^ (p + 3)) ^ 2

/-- A rational upper approximation to the square root of `d`. -/
private def inflated (d : ℚ) (p : ℕ) : ℚ :=
  ((Nat.sqrt (radicand d p) + 1 : ℕ) : ℚ) / ((d.den * 2 ^ (p + 3) : ℕ) : ℚ)

private theorem rounded_square {N p : ℕ} (h : (2 ^ (p + 3)) ^ 2 ≤ N) :
    2 ^ p * (Nat.sqrt N + 1) ^ 2 ≤ (2 ^ p + 1) * N := by
  have h₁ := Nat.le_sqrt'.mpr h
  rw [pow_add] at h₁
  have h₂ : 2 ^ p * (2 * Nat.sqrt N + 1) ≤ Nat.sqrt N ^ 2 := by
    have h₃ : 1 ≤ Nat.sqrt N := lt_of_lt_of_le (by positivity) h₁
    nlinarith [Nat.mul_le_mul_right (Nat.sqrt N) h₁, Nat.mul_le_mul_left (2 ^ p) h₃]
  nlinarith only [h₂, Nat.mul_le_mul_left (2 ^ p + 1) (Nat.sqrt_le' N)]

private theorem inflated_bounds {d : ℚ} (hd : 0 < d) (p : ℕ) :
    d ≤ inflated d p ^ 2 ∧ inflated d p ^ 2 ≤ (1 + (1 / 2 : ℚ) ^ p) * d := by
  let N := radicand d p
  let q := d.den * 2 ^ (p + 3)
  have hden := d.den_pos
  have hnum := Rat.num_pos.mpr hd
  have hpos : 0 < d.num.natAbs := Int.natAbs_pos.mpr hnum.ne'
  have hN : (2 ^ (p + 3)) ^ 2 ≤ N := Nat.le_mul_of_pos_left _ (by positivity)
  have hq : 0 < (q : ℚ) := by unfold q; positivity
  have hcast : (N : ℚ) = d * (q : ℚ) ^ 2 := by
    have he : (d.num.natAbs : ℚ) = d.den * d := by
      rw [Rat.den_mul_eq_num, ← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
    unfold N radicand q
    push_cast
    rw [he]
    ring
  change d ≤ (↑(Nat.sqrt N + 1) / (q : ℚ)) ^ 2 ∧
    (↑(Nat.sqrt N + 1) / (q : ℚ)) ^ 2 ≤ _
  rw [div_pow, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), ← hcast,
    mul_assoc, ← hcast]
  constructor
  · exact_mod_cast (Nat.lt_succ_sqrt' N).le
  · have h' : (2 : ℚ) ^ p * (↑(Nat.sqrt N + 1) : ℚ) ^ 2 ≤ (2 ^ p + 1) * (N : ℚ) := by
      exact_mod_cast rounded_square hN
    rw [one_div, inv_pow]
    apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℚ) < 2 ^ p)).mp
    rw [← mul_assoc, mul_add, mul_one, mul_inv_cancel₀ (by positivity)]
    exact h'

/-- Avoid introducing extra denominator bits when a pivot is an exact square. -/
def upperRoot (d : ℚ) (p : ℕ) : ℚ :=
  let r := ((Nat.sqrt (d.num.natAbs * d.den) : ℕ) : ℚ) / (d.den : ℚ)
  if r ^ 2 = d then r else inflated d p

theorem upperRoot_bounds {d : ℚ} (hd : 0 < d) (p : ℕ) :
    d ≤ upperRoot d p ^ 2 ∧ upperRoot d p ^ 2 ≤ (1 + (1 / 2 : ℚ) ^ p) * d := by
  unfold upperRoot
  dsimp only
  split
  · rename_i h
    rw [h]
    exact ⟨le_rfl, le_mul_of_one_le_left hd.le (le_add_of_nonneg_right (by positivity))⟩
  · exact inflated_bounds hd p

private abbrev Table (n : ℕ) := Vector (Vector ℚ n) n

@[noinline] private def store (M : QMat n) : Table n :=
  Vector.ofFn fun i => Vector.ofFn (M i)

private def read (T : Table n) : QMat n :=
  Matrix.of fun i j => (T.get i).get j

private theorem read_store (M : QMat n) : read (store M) = M := by
  ext i j
  simp [store, read]

private def join (r : ℚ) (u : Vector ℚ n) (M : QMat n) : QMat (n+1) :=
  of (vecCons (vecCons r fun j => r * u.get j) fun i => vecCons 0 (M i))

/-- Cache every Schur complement and the recursively computed suffix. -/
private def build (p : ℕ) : {n : ℕ} → QMat n → Table n
  | 0, _ => store 1
  | _+1, G =>
    let u := coefficients G
    let tail := build p (tabulate (project G u))
    store (join (upperRoot (G 0 0) p) u (read tail))

/-- A rational upper triangular square factor, at binary precision `p`. -/
@[macro_inline] def approx (G : QMat n) (p : ℕ) : QMat n :=
  read (build p (tabulate G))

private theorem approx_step (G : QMat (n+1)) (p : ℕ) : approx G p =
    join (upperRoot (G 0 0) p) (coefficients G)
      (approx (project G (coefficients G)) p) := by
  simp only [approx, tabulate_eq, build, read_store]

private def pivot (G : QMat (n+1)) (x : QV (n+1)) : ℚ :=
  x 0 + ((coefficients G).get ⬝ᵥ vecTail x)

private def schur (G : QMat (n+1)) : QMat n := project G (coefficients G)

private theorem symmetry {G : QMat n} (hg : G.PosDef) (i j : Fin n) :
    G i j = G j i := by
  simpa only [star_trivial] using hg.isHermitian.apply j i

private theorem first_mul {G : QMat (n+1)} (hg : G.PosDef) (x : QV (n+1)) :
    (G *ᵥ x) 0 = G 0 0 * pivot G x := by
  have hp : G 0 0 ≠ 0 := hg.diag_pos.ne'
  rw [mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [pivot, coefficients, Vector.get_ofFn, dotProduct, mul_add, Finset.mul_sum,
    ← mul_assoc, mul_div_cancel₀ _ hp]
  rfl

private theorem tail_mul (G : QMat (n+1)) (x : QV (n+1)) (i : Fin n) :
    (G *ᵥ x) i.succ = G i.succ 0 * pivot G x + (schur G *ᵥ vecTail x) i := by
  rw [mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [pivot, schur, project, mulVec, dotProduct, of_apply, mul_add, Finset.mul_sum,
    sub_mul, Finset.sum_sub_distrib, mul_assoc]
  rw [add_assoc, add_sub_cancel]
  rfl

/-- Completing the first square leaves precisely the rational Schur complement. -/
private theorem split_form {G : QMat (n+1)} (hg : G.PosDef) (x : QV (n+1)) :
    x ⬝ᵥ (G *ᵥ x) =
      G 0 0 * pivot G x ^ 2 + vecTail x ⬝ᵥ (schur G *ᵥ vecTail x) := by
  have h : ∑ i : Fin n, x i.succ * G i.succ 0 = G 0 0 * ((coefficients G).get ⬝ᵥ vecTail x) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, coefficients, Vector.get_ofFn,
      mul_div_cancel₀ _ (show G 0 0 ≠ 0 from hg.diag_pos.ne'), symmetry hg 0 i.succ]
    exact mul_comm _ _
  rw [dotProduct, Fin.sum_univ_succ, first_mul hg]
  simp only [tail_mul, mul_add, Finset.sum_add_distrib]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, h]
  unfold pivot dotProduct
  simp only [vecTail, Function.comp_apply]
  ring

/-- Minimize the first square by an exact rational choice of the leading
coordinate. Every nonzero suffix then has positive energy. -/
private theorem schur_pos {G : QMat (n+1)} (hg : G.PosDef) : (schur G).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial, schur, project, of_apply, coefficients, Vector.get_ofFn]
    rw [symmetry hg j.succ i.succ, symmetry hg i.succ 0, symmetry hg j.succ 0]
    ring
  intro x hx
  let y := vecCons (-((coefficients G).get ⬝ᵥ x)) x
  have he : vecTail y = x := rfl
  have hy : y ≠ 0 := by
    intro h
    apply hx
    rw [← he, h]
    rfl
  have hz : pivot G y = 0 := by simp [pivot, he, y]
  have hp := hg.dotProduct_mulVec_pos hy
  rw [star_trivial, split_form hg, hz, he, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hp
  rw [star_trivial]
  exact hp

private theorem approx_mul (G : QMat (n+1)) (p : ℕ) (x : QV (n+1)) :
    approx G p *ᵥ x =
      vecCons (upperRoot (G 0 0) p * pivot G x) (approx (schur G) p *ᵥ vecTail x) := by
  rw [approx_step]
  funext i
  rw [mulVec, dotProduct, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero =>
    simp only [join, of_apply, cons_val_zero, cons_val_succ, pivot, dotProduct, mul_add,
      Finset.mul_sum, mul_assoc]
    rfl
  | succ i =>
    simp only [join, of_apply, cons_val_zero, cons_val_succ, zero_mul, zero_add]
    rfl

/-- Every pivot is inflated by at most the same relative tolerance. Summing
over all pivots does not introduce a factor depending on the dimension. -/
theorem bounds {G : QMat n} (hg : G.PosDef) (p : ℕ) (x : QV n) :
    let B := approx G p
    x ⬝ᵥ (G *ᵥ x) ≤ (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ∧
      (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ (1 + (1 / 2 : ℚ) ^ p) * (x ⬝ᵥ (G *ᵥ x)) := by
  induction n with
  | zero => simp [dotProduct]
  | succ n ih =>
    obtain ⟨hl, hu⟩ := upperRoot_bounds (show 0 < G 0 0 from hg.diag_pos) p
    obtain ⟨ht, ht'⟩ := ih (schur_pos hg) (vecTail x)
    dsimp only
    rw [split_form hg x, approx_mul, cons_dotProduct_cons, ← sq, mul_pow]
    constructor
    · exact add_le_add (mul_le_mul_of_nonneg_right hl (sq_nonneg _)) ht
    · rw [mul_add, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right hu (sq_nonneg _)) ht'

/-- The lower quadratic bound excludes any nonzero null vector. -/
theorem det_ne_zero {G : QMat n} (hg : G.PosDef) (p : ℕ) : (approx G p).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hl := (bounds hg p x).1
  rw [he, dotProduct_zero] at hl
  have hp := hg.dotProduct_mulVec_pos hx
  rw [star_trivial] at hp
  exact hp.not_ge hl

end DLog.SquareApprox
