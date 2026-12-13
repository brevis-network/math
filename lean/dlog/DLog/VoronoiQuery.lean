import DLog.VoronoiDescent

/-!
# Rational closest-vector queries using a supplied parity table

The query takes an integer basis, a rational target and the list of signed
representatives. Ties keep the first candidate encountered. All integer
coefficients are materialized before the next iteration.
-/

namespace DLog.VoronoiDescent

variable {n : ℕ} {B : Basis n} {L : List (Coeff n)} {x : Vec ℚ n}

/-- The supplied list contains every required signed representative.
Extra lattice vectors and repeated entries are harmless. -/
def Covers (B : Basis n) (L : List (Coeff n)) : Prop :=
  ∃ R : Representatives B, ∀ z ∈ R.entries, z ∈ L

theorem list_exists (hb : B.det ≠ 0) : ∃ L, Covers B L ∧ L.length ≤ 2 * 2 ^ n := by
  obtain ⟨R⟩ := representatives_exist hb
  exact ⟨R.entries.toList, ⟨R, fun _ h => Finset.mem_toList.mpr h⟩,
    (Finset.length_toList _).trans_le R.card_entries⟩

private theorem get_ofFn {α : Type*} (f : Fin n → α) : (Vector.ofFn f).get = f :=
  funext (Vector.get_ofFn f)

private theorem get_replicate :
    (Vector.replicate n (0 : ℤ)).get = 0 := funext (Vector.get_replicate n 0)

private def better (B : Basis n) (x : Vec ℚ n) (a : Vector ℤ n) (b : Coeff n) : Vector ℤ n :=
  if score B x a.get < score B x b then Vector.ofFn b else a

private theorem scan_bound (B : Basis n) (x : Vec ℚ n) (L : List (Coeff n)) (a : Vector ℤ n) :
    let b := L.foldl (better B x) a
    score B x a.get ≤ score B x b.get ∧ ∀ z ∈ L, score B x z ≤ score B x b.get := by
  induction L generalizing a with
  | nil => simp
  | cons z L ih =>
    have h : score B x a.get ≤ score B x (better B x a z).get ∧
        score B x z ≤ score B x (better B x a z).get := by
      unfold better
      split
      · rw [get_ofFn]; constructor <;> linarith
      · constructor <;> linarith
    obtain ⟨ha, ht⟩ := ih (better B x a z)
    refine ⟨h.1.trans ha, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact h.2.trans ha
    · exact ht w hw

/-- Start at the origin, assigned score zero. A strict improvement
replaces the current candidate, so no order on coefficient vectors
is required to break ties. -/
def pick (B : Basis n) (L : List (Coeff n)) (x : Vec ℚ n) : Vector ℤ n :=
  L.foldl (better B x) (Vector.replicate n 0)

theorem pick_cell (hb : B.det ≠ 0) (hl : Covers B L) (x : Vec ℚ n) :
    Cell B (score B x (pick B L x).get) x := by
  obtain ⟨R, hR⟩ := hl
  obtain ⟨h₀, h₁⟩ := scan_bound B x L (Vector.replicate n 0)
  rw [get_replicate] at h₀
  have h : score B x 0 = 0 := by simp [score]
  rw [h] at h₀
  exact R.cover hb h₀ fun z hz =>
    (score_le_iff hb ((R.mem_entries z).mp hz).1).mp (h₁ z (hR z hz))

/-- A zero increment freezes a point already in the unit cell. -/
def increment (B : Basis n) (L : List (Coeff n)) (x : Vec ℚ n) : Vector ℤ n :=
  let z := pick B L x
  if 1 < score B x z.get then z else Vector.replicate n 0

theorem increment_move (hb : B.det ≠ 0) (hl : Covers B L) (hx : ¬ Cell B 1 x) :
    Move B x (x - point ℚ B (increment B L x).get) := by
  have h := pick_cell hb hl x
  have hs : 1 < score B x (pick B L x).get := lt_of_not_ge (fun e => hx (h.mono e))
  have hn : (pick B L x).get ≠ 0 := by
    intro he
    norm_num [he, score] at hs
  unfold increment
  rw [if_pos hs]
  exact ⟨_, hn, hs, h, rfl⟩

theorem increment_zero (hb : B.det ≠ 0) (L : List (Coeff n)) (hx : Cell B 1 x) :
    (increment B L x).get = 0 := by
  have he : score B x (pick B L x).get ≤ 1 := by
    by_cases hz : (pick B L x).get = 0
    · simp [hz, score]
    · exact (score_le_iff hb hz).mpr (hx _)
  funext i
  simp [increment, he.not_gt]

/-- Coefficients removed after `k` applications of the finite scan. -/
def corrections (B : Basis n) (L : List (Coeff n)) (x : Vec ℚ n) : ℕ → Vector ℤ n
  | 0 => Vector.replicate n 0
  | k + 1 =>
    let a := corrections B L x k
    let y := Vector.ofFn (x - point ℚ B a.get)
    let w := increment B L y.get
    Vector.ofFn (a.get + w.get)

def residual (B : Basis n) (L : List (Coeff n)) (x : Vec ℚ n) (k : ℕ) : Vec ℚ n :=
  x - point ℚ B (corrections B L x k).get

@[simp] theorem residual_zero (B : Basis n) (L : List (Coeff n)) (x : Vec ℚ n) :
    residual B L x 0 = x := by
  rw [residual, corrections, get_replicate, point_zero, sub_zero]

theorem residual_step (B : Basis n) (L : List (Coeff n)) (x : Vec ℚ n) (k : ℕ) :
    residual B L x (k + 1) = residual B L x k -
      point ℚ B (increment B L (residual B L x k)).get := by
  simp only [residual, corrections, get_ofFn, point_add, sub_add_eq_sub_sub]

theorem residual_cell (hb : B.det ≠ 0) (hl : Covers B L) (hx : Cell B 2 x) :
    Cell B 1 (residual B L x (3 ^ n - 1)) := by
  have hstep (i : ℕ) (h : ¬ Cell B 1 (residual B L x i)) :
      Move B (residual B L x i) (residual B L x (i + 1)) := by
    rw [residual_step]
    exact increment_move hb hl h
  obtain ⟨i, hi, hc, _⟩ := reaches_closest hb (residual B L x)
    (by simpa using hx) (fun i _ => hstep i)
  have hstable (j : ℕ) (hj : i ≤ j) : Cell B 1 (residual B L x j) := by
    induction j, hj using Nat.le_induction with
    | base => exact hc
    | succ j _ ih =>
      rw [residual_step, increment_zero hb L ih, point_zero, sub_zero]
      exact ih
  exact hstable _ (by omega)

/-- An integral lattice has no nonzero vector of length below one.
Consequently the closed ball of radius one half lies in the unit cell. -/
theorem small_cell (hb : B.det ≠ 0) (hx : 4 * normSq x ≤ 1) : Cell B 1 x := by
  intro z
  by_cases hz : z = 0
  · simp [hz, normSq]
  have hp : 1 ≤ normSq (point ℚ B z) := by
    rw [← lengthSq_cast]
    exact_mod_cast Nat.succ_le_of_lt (lengthSq_pos hb hz)
  have h := normSq_nonneg (x + x - point ℚ B z)
  rw [normSq_sub, normSq_add, add_dotProduct] at h
  unfold normSq at *
  linarith

private theorem halve_bound {k : ℕ} (hx : 4 * normSq x ≤ 4 ^ (k + 1)) :
    4 * normSq ((2 : ℚ)⁻¹ • x) ≤ 4 ^ k := by
  rw [pow_succ] at hx
  rw [normSq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  unfold normSq at hx
  linarith

theorem doubled_cell {a : Coeff n} (h : Cell B 1 ((2 : ℚ)⁻¹ • x - point ℚ B a)) :
    Cell B 2 (x - point ℚ B ((2 : ℕ) • a)) := by
  have hd := h.scale (show (0 : ℚ) ≤ 2 by norm_num)
  rw [mul_one, smul_sub, smul_inv_smul₀ (by norm_num : (2 : ℚ) ≠ 0)] at hd
  rw [point_nsmul]
  simpa only [Nat.cast_ofNat] using hd

/-- Halve the target until the origin is closest. On the return trip
double the old coefficient vector and correct the doubled residual. -/
def scaledQuery (B : Basis n) (L : List (Coeff n)) : Vec ℚ n → ℕ → Vector ℤ n
  | _, 0 => Vector.replicate n 0
  | x, k + 1 =>
    let half := Vector.ofFn ((2 : ℚ)⁻¹ • x)
    let a := scaledQuery B L half.get k
    let b := Vector.ofFn ((2 : ℕ) • a.get)
    let target := Vector.ofFn (x - point ℚ B b.get)
    let c := corrections B L target.get (3 ^ n - 1)
    Vector.ofFn (b.get + c.get)

theorem scaledQuery_cell (hb : B.det ≠ 0) (hl : Covers B L) {k : ℕ}
    (hx : 4 * normSq x ≤ 4 ^ k) :
    Cell B 1 (x - point ℚ B (scaledQuery B L x k).get) := by
  induction k generalizing x with
  | zero =>
    rw [scaledQuery, get_replicate, point_zero, sub_zero]
    exact small_cell hb (by simpa using hx)
  | succ k ih =>
    have h := doubled_cell (ih (halve_bound hx))
    simp only [scaledQuery, get_ofFn, point_add, sub_add_eq_sub_sub]
    exact residual_cell hb hl h

/-- Number of halvings needed to put the target in the initial ball. -/
def levels (x : Vec ℚ n) : ℕ := Nat.clog 4 ⌈4 * normSq x⌉₊

theorem levels_bound (x : Vec ℚ n) : 4 * normSq x ≤ 4 ^ levels x := by
  refine (Nat.le_ceil _).trans ?_
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 4) ⌈4 * normSq x⌉₊

/-- Exact query after preprocessing. This uses `levels x` rounds of
at most `3^n - 1` corrections, with one list scan per correction. -/
def query (B : Basis n) (L : List (Coeff n)) (x : Vec ℚ n) : Vector ℤ n :=
  scaledQuery B L x (levels x)

theorem query_cell (hb : B.det ≠ 0) (hl : Covers B L) (x : Vec ℚ n) :
    Cell B 1 (x - point ℚ B (query B L x).get) :=
  scaledQuery_cell hb hl (levels_bound x)

theorem query_closest (hb : B.det ≠ 0) (hl : Covers B L) (x : Vec ℚ n) (w : Coeff n) :
    normSq (x - point ℚ B (query B L x).get) ≤ normSq (x - point ℚ B w) := by
  have h := cell_one_iff.mp (query_cell hb hl x) (w - (query B L x).get)
  rwa [point_sub, sub_sub_sub_cancel_right] at h


theorem levels_le {b : ℕ} (hx : normSq x ≤ 4 ^ b) : levels x ≤ b + 1 := by
  rw [levels, Nat.clog_le_iff_le_pow (by decide : 1 < 4), Nat.ceil_le]
  push_cast
  rw [pow_succ', mul_le_mul_iff_right₀ (by norm_num : (0 : ℚ) < 4)]
  exact hx

/-- A single table works for every target, including ties. This is an
existence statement about preprocessing, with no preprocessing time bound. -/
theorem universal_table (hb : B.det ≠ 0) :
    ∃ L : List (Coeff n), L.length ≤ 2 * 2 ^ n ∧
      ∀ (x : Vec ℚ n) (w : Coeff n),
        normSq (x - point ℚ B (query B L x).get) ≤ normSq (x - point ℚ B w) := by
  obtain ⟨L, hl, hlen⟩ := list_exists hb
  exact ⟨L, hlen, query_closest hb hl⟩

end DLog.VoronoiDescent
