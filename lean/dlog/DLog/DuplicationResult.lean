import DLog.DuplicationSchedule
import DLog.ClosestShell
import DLog.RationalGeometry

/-!
# Rational theta evaluation from complete closest-point sets

The input consists of an ordinary rational basis, a shift, a frequency
and the tied closest coefficient vectors for each of the two families of
half shifts. Squared distances and phase arguments are computed directly.
-/

namespace DLog.DuplicationTable

open Matrix
open DLog.RationalGeometry (QMat QV castMatrix castVec)
open DLog.Triangular (Z V point)
open DLog.Duplication (distSq halfShift)
open DLog.RationalInput (value)

variable {d : ℕ}

abbrev Ties (d : ℕ) := Site d → Finset (Z d)

/-- The lattice point at site `x` and integer coefficient vector `v`. -/
def rationalPoint (F : QMat d) (c : QV d) (x : Site d) (v : Z d) : QV d :=
  F *ᵥ (fun i => (v i : ℚ)) + ((if x.1 = 0 then 0 else c) +
    (1 / 2 : ℚ) • (F *ᵥ (fun i => (Duplication.lift x.2 i : ℚ))))

def energy (F : QMat d) (c : QV d) (x : Site d) (v : Z d) : ℚ :=
  let y := rationalPoint F c x v
  y ⬝ᵥ y

/-- The empty-set fallback is never taken on complete closest-point data. -/
def minimum (F : QMat d) (c : QV d) (x : Site d) (s : Finset (Z d)) : ℚ :=
  if h : s.Nonempty then s.inf' h (energy F c x) else 0

/-- Store each input site and its squared minimum once. This also keeps a
function computing the closest coefficients from being called per edge. -/
abbrev Sources (d : ℕ) := Vector (Vector (Finset (Z d) × ℚ) (2 ^ d)) 2

@[noinline] def prepare (F : QMat d) (c : QV d) (N : Ties d) : Sources d :=
  Vector.ofFn fun s => Vector.ofFn fun i =>
    let x := (s, labels d i)
    let ns := N x
    (ns, minimum F c x ns)

def lookup (A : Sources d) (x : Site d) : Finset (Z d) × ℚ :=
  (A.get x.1).get ((labels d).symm x.2)

@[simp] theorem lookup_prepare (F : QMat d) (c : QV d) (N : Ties d) (x : Site d) :
    lookup (prepare F c N) x = (N x, minimum F c x (N x)) := by
  simp [lookup, prepare]

def data (F : QMat d) (c ξ : QV d) (N : Ties d) : Data d :=
  let A := prepare F c N
  ⟨fun x => (lookup A x).2, fun x => (lookup A x).1,
    fun x v => ξ ⬝ᵥ rationalPoint F c x v⟩

/-- Executable rational computation with automatic depth and precision. -/
def fromNearest (F : QMat d) (c ξ : QV d) (N : Ties d) (t : ℕ) : Pair :=
  solve (data F c ξ N) (DuplicationTail.denominator F c) t

/-- A condition on integer coefficients alone, with no supplied minima,
Gaussian bounds, truncation estimates or rounding hypotheses. -/
def Closest (F : QMat d) (c : QV d) (N : Ties d) : Prop :=
  ∀ x z, z ∈ N x ↔ ∀ w,
    distSq (castMatrix F) (if x.1 = 0 then 0 else castVec c) x.2 z ≤
      distSq (castMatrix F) (if x.1 = 0 then 0 else castVec c) x.2 w

theorem cast_point (F : QMat d) (c : QV d) (x : Site d) (v : Z d) :
    castVec (rationalPoint F c x v) = point (castMatrix F) v +
      ((if x.1 = 0 then 0 else castVec c) + halfShift (castMatrix F) x.2) := by
  have hsmul (a : QV d) :
      castVec ((1 / 2 : ℚ) • a) = (1 / 2 : ℝ) • castVec a := by
    funext i
    simp [castVec]
  have hzero : castVec (0 : QV d) = 0 := by funext i; simp [castVec]
  simp only [rationalPoint, RationalGeometry.cast_add, hsmul, RationalGeometry.cast_mulVec,
    RationalGeometry.cast_int, halfShift, point, apply_ite castVec, hzero]

theorem energy_cast (F : QMat d) (c : QV d) (x : Site d) (v : Z d) :
    (energy F c x v : ℝ) =
      distSq (castMatrix F) (if x.1 = 0 then 0 else castVec c) x.2 v := by
  simp only [energy, RationalGeometry.cast_dot, cast_point, distSq]

variable {F : QMat d} {c : QV d} {N : Ties d}

theorem data_spec (hf : (castMatrix F).det ≠ 0) (hn : Closest F c N) (ξ : QV d) :
    ∃ δ : Duplication.Minima d,
      let E : Exact d := ⟨castMatrix F, castVec c, castVec ξ, δ⟩
      Matches (data F c ξ N) E ∧ Complete (data F c ξ N) E := by
  obtain ⟨δ, hδ⟩ := Duplication.exists_minima hf
  let E : Exact d := ⟨castMatrix F, castVec c, castVec ξ, δ⟩
  have he (x : Site d) (v : Z d) : v ∈ N x ↔
      distSq E.F (E.shift x.1) x.2 v = δ (E.shift x.1) x.2 := by
    rw [hn x v]
    have hm := hδ (E.shift x.1) x.2
    constructor
    · intro h
      obtain ⟨w, hw⟩ := hm.attained
      exact le_antisymm ((h w).trans_eq hw) (hm.lower v)
    · intro h w
      exact h.trans_le (hm.lower w)
  refine ⟨δ, ⟨hf, fun x => hδ _ _, ?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨z, hz⟩ := (hδ (E.shift x.1) x.2).attained
    have hs : (N x).Nonempty := ⟨z, (he x z).mpr hz⟩
    obtain ⟨v, hv, hm⟩ := Finset.exists_mem_eq_inf' hs (energy F c x)
    simp only [data, lookup_prepare, minimum, dif_pos hs, hm, energy_cast]
    exact (he x v).mp hv
  · intro x v _
    simp only [data, RationalGeometry.cast_dot, cast_point]
    rfl
  · intro x v
    simp only [data, lookup_prepare]
    exact he x v

/-- Absolute theta error strictly below one unit at the requested
precision, for every nonsingular rational input and complete tie sets. -/
theorem fromNearest_error (hf : (castMatrix F).det ≠ 0) (hn : Closest F c N)
    (ξ : QV d) (t : ℕ) :
    ‖Poisson.theta (castMatrix F) (castVec c) (castVec ξ) -
      value (fromNearest F c ξ N t)‖ < (1 / 2 : ℝ) ^ t := by
  obtain ⟨δ, hm, he⟩ := data_spec hf hn ξ
  exact solve_error hm he (DuplicationTail.cleared_denominator F c) t

section Voronoi

open DLog.VoronoiDescent (Coeff Covers lengthSq)
open DLog.ClosestShell (basis)
open DLog.DuplicationTail (denominator)

variable {L : List (Coeff d)}

/-- A rational theta query using the integer list of Voronoi representatives. -/
def theta (F : QMat d) (c ξ : QV d) (L : List (Coeff d)) (t : ℕ) : Pair :=
  fromNearest F c ξ (ClosestShell.table F c L) t

theorem theta_error (hf : F.det ≠ 0) (hl : Covers (basis F c) L) (ξ : QV d) (t : ℕ) :
    ‖Poisson.theta (castMatrix F) (castVec c) (castVec ξ) -
      value (theta F c ξ L t)‖ < (1 / 2 : ℝ) ^ t := by
  have hr : (castMatrix F).det ≠ 0 := by
    rw [← RationalGeometry.cast_det]
    exact Rat.cast_ne_zero.mpr hf
  exact fromNearest_error hr (ClosestShell.table_eq hr hl) ξ t

/-- Return signed integer numerators with common denominator `2^t`. -/
def numerators (F : QMat d) (c ξ : QV d) (L : List (Coeff d)) (t : ℕ) : ℤ × ℤ :=
  let y := theta F c ξ L t
  (round (y.1 * 2 ^ t), round (y.2 * 2 ^ t))

private theorem grid_num (p : ℕ) (a : ℚ) :
    round (grid p a * 2 ^ p) = round (a * 2 ^ p) := by
  rw [grid, div_mul_cancel₀ _ (by positivity), round_intCast]

private theorem decode_grid (p : ℕ) (z : Pair) :
    Precision.decode p (round ((roundPair p z).1 * 2 ^ p)) (round ((roundPair p z).2 * 2 ^ p)) =
    value (roundPair p z) := by
  simp only [roundPair, grid_num]
  apply Complex.ext <;>
    simp only [Precision.decode, Complex.add_re, Complex.add_im, Complex.mul_I_re,
      Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add,
      grid, value, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]

theorem numerators_eq (F : QMat d) (c ξ : QV d) (L : List (Coeff d)) (t : ℕ) :
    Precision.decode t (numerators F c ξ L t).1 (numerators F c ξ L t).2 =
      value (theta F c ξ L t) := by
  unfold numerators theta fromNearest solve evaluate
  exact decode_grid t _

theorem numerators_error (hf : F.det ≠ 0) (hl : Covers (basis F c) L) (ξ : QV d) (t : ℕ) :
    ‖Poisson.theta (castMatrix F) (castVec c) (castVec ξ) -
      Precision.decode t (numerators F c ξ L t).1 (numerators F c ξ L t).2‖ < (1 / 2 : ℝ) ^ t := by
  rw [numerators_eq]
  exact theta_error hf hl ξ t

private theorem basis_length (F : QMat d) (c : QV d) (z : Coeff d) :
    (lengthSq (basis F c) z : ℝ) = (denominator F c : ℝ) ^ 2 *
      (point (castMatrix F) z ⬝ᵥ point (castMatrix F) z) := by
  have he : VoronoiDescent.point ℝ (basis F c) z =
      (denominator F c : ℝ) • point (castMatrix F) z := by
    funext i
    simp only [VoronoiDescent.point, point, mulVec, dotProduct, Int.cast_sum, Int.cast_mul,
      ClosestShell.basis_cast, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [VoronoiDescent.lengthSq_cast, he, VoronoiDescent.normSq, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

private theorem compare_length (F : QMat d) (c : QV d) (z w : Coeff d) :
    lengthSq (basis F c) z ≤ lengthSq (basis F c) w ↔
    point (castMatrix F) z ⬝ᵥ point (castMatrix F) z ≤
      point (castMatrix F) w ⬝ᵥ point (castMatrix F) w := by
  have hp : 0 < (denominator F c : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (DuplicationTail.cleared_denominator F c).pos) _
  rw [← Nat.cast_le (α := ℝ), basis_length, basis_length, mul_le_mul_iff_right₀ hp]

/-- Changing the shift changes the common denominator, but rescales
all squared lengths by the same positive factor. The integer representatives
can therefore be reused for every shift. -/
theorem cover_shift (hl : Covers (basis F c) L) (c' : QV d) :
    Covers (basis F c') L := by
  obtain ⟨R, hR⟩ := hl
  have hs (z : Coeff d) :
      lengthSq (basis F c') (R.rep (VoronoiDescent.residue 2 z)) ≤ lengthSq (basis F c') z :=
    (compare_length F c' _ _).mpr ((compare_length F c _ _).mp (R.shortest z))
  exact ⟨⟨R.rep, R.class_eq, hs, R.zero⟩, fun z hz => hR z hz⟩

/-- One supplied list of at most `2 * 2^d` integer coefficient vectors
suffices simultaneously for all rational shifts, frequencies and precisions. -/
theorem exists_uniform_cover (hf : F.det ≠ 0) :
    ∃ L : List (Coeff d), L.length ≤ 2 * 2 ^ d ∧ (∀ c, Covers (basis F c) L) ∧
      ∀ (c ξ : QV d) (t : ℕ), ‖Poisson.theta (castMatrix F) (castVec c) (castVec ξ) -
        value (theta F c ξ L t)‖ < (1 / 2 : ℝ) ^ t := by
  obtain ⟨L, hl, hlen⟩ := ClosestShell.list_exists 0 hf
  exact ⟨L, hlen, cover_shift hl, fun c => theta_error hf (cover_shift hl c)⟩

end Voronoi

end DLog.DuplicationTable
