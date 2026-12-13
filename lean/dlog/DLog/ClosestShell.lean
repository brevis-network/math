import DLog.DuplicationTail
import DLog.VoronoiQuery
import DLog.RationalGeometry

/-!
# Exhaustive closest-point sets from a single Voronoi table

One query for each coefficient parity minimizes the translated squared
norm on that class. A class can contain at most one global minimizer, so
filtering the candidates by their common minimum preserves every tie.
The same integer basis and preprocessing list serve all half-shifts.
-/

namespace DLog.ClosestShell

open Matrix
open VoronoiDescent (Basis Coeff Class Covers)
open RationalGeometry (QMat QV castMatrix castVec)
open Duplication (Tags distSq IsMinimum Minima)
open DuplicationTail (denominator nearest)

variable {d : ℕ} {B : Basis d} {L : List (Coeff d)} {v z : Coeff d}

section Integral

/-- The objective is expressed in the integer coordinates of the cleared lattice. -/
def energy (B : Basis d) (v z : Coeff d) : ℤ :=
  ShiftShell.normSq (ShiftShell.point B v z)

def rep (r : Class d 2) : Coeff d := fun i => (r i).val

@[simp] theorem rep_parity (r : Class d 2) : ShiftShell.parity (rep r) = r := by
  funext i
  simp [ShiftShell.parity, rep]

/-- Dividing by two puts the parity-class query back on the original basis. -/
def target (B : Basis d) (v : Coeff d) (r : Class d 2) : QV d :=
  fun i => -(ShiftShell.point B v (rep r) i : ℚ) / 2

theorem energy_eq (B : Basis d) (v : Coeff d) (r : Class d 2) (y : Coeff d) :
    (energy B v (rep r + (2 : ℕ) • y) : ℚ) =
      4 * VoronoiDescent.normSq (target B v r - VoronoiDescent.point ℚ B y) := by
  simp only [energy, ShiftShell.normSq, target, ShiftShell.point, VoronoiDescent.normSq,
    VoronoiDescent.point, dotProduct, two_smul, mulVec_add, Pi.add_apply, Pi.sub_apply,
    Int.cast_sum, Int.cast_pow, Int.cast_add,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Store each query result in a vector before scanning for ties. -/
def candidate (B : Basis d) (L : List (Coeff d)) (v : Coeff d) (r : Class d 2) : Vector ℤ d :=
  let y := VoronoiDescent.query B L (target B v r)
  Vector.ofFn (rep r + (2 : ℕ) • y.get)

theorem candidate_eq (B : Basis d) (L : List (Coeff d)) (v : Coeff d) (r : Class d 2) :
    (candidate B L v r).get =
      rep r + (2 : ℕ) • (VoronoiDescent.query B L (target B v r)).get :=
  funext (Vector.get_ofFn _)

@[simp] theorem candidate_parity (B : Basis d) (L : List (Coeff d)) (v : Coeff d)
    (r : Class d 2) : ShiftShell.parity (candidate B L v r).get = r := by
  rw [candidate_eq]
  funext i
  simp [ShiftShell.parity, rep, nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]

theorem candidate_le (hB : B.det ≠ 0) (hL : Covers B L) (v z : Coeff d) :
    energy B v (candidate B L v (ShiftShell.parity z)).get ≤ energy B v z := by
  let r := ShiftShell.parity z
  have hp : VoronoiDescent.residue 2 z = VoronoiDescent.residue 2 (rep r) :=
    (rep_parity r).symm
  obtain ⟨y, hy⟩ := VoronoiDescent.residue_difference hp
  have hm := mul_le_mul_of_nonneg_left
    (VoronoiDescent.query_closest hB hL (target B v r) y) (by norm_num : (0 : ℚ) ≤ 4)
  rw [← energy_eq, ← energy_eq, ← candidate_eq, ← hy] at hm
  exact_mod_cast hm

private def getEmbedding (d : ℕ) : Vector ℤ d ↪ Coeff d where
  toFun z := z.get
  inj' := by
    intro p q h
    ext i
    exact congrFun h _

/-- There is no deduplication pass. Parity witnesses injectivity of the map. -/
def candidates (B : Basis d) (L : List (Coeff d)) (v : Coeff d) : Finset (Coeff d) :=
  let e : Class d 2 ↪ Vector ℤ d :=
    ⟨candidate B L v, Function.LeftInverse.injective
      (g := fun z : Vector ℤ d => ShiftShell.parity z.get) (candidate_parity B L v)⟩
  (Finset.univ.map e).map (getEmbedding d)

theorem candidate_mem (B : Basis d) (L : List (Coeff d)) (v : Coeff d) (r : Class d 2) :
    (candidate B L v r).get ∈ candidates B L v :=
  Finset.mem_map.mpr ⟨candidate B L v r,
    Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩, rfl⟩

theorem candidates_card (B : Basis d) (L : List (Coeff d)) (v : Coeff d) :
    (candidates B L v).card = 2 ^ d := by
  simp only [candidates, Finset.card_map, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

theorem candidates_nonempty (B : Basis d) (L : List (Coeff d)) (v : Coeff d) :
    (candidates B L v).Nonempty := ⟨_, candidate_mem B L v 0⟩

/-- Compute the minimum and retain all ties using the same materialized candidates. -/
def solve (B : Basis d) (L : List (Coeff d)) (v : Coeff d) : ℤ × Finset (Coeff d) :=
  let C := candidates B L v
  let m := C.inf' (candidates_nonempty B L v) (energy B v)
  (m, C.filter fun z => energy B v z = m)

def minimum (B : Basis d) (L : List (Coeff d)) (v : Coeff d) : ℤ := (solve B L v).1

def ties (B : Basis d) (L : List (Coeff d)) (v : Coeff d) : Finset (Coeff d) :=
  (solve B L v).2

theorem mem_ties : z ∈ ties B L v ↔ z ∈ candidates B L v ∧ energy B v z = minimum B L v :=
  Finset.mem_filter

theorem ties_card_le (B : Basis d) (L : List (Coeff d)) (v : Coeff d) :
    (ties B L v).card ≤ 2 ^ d :=
  (Finset.card_filter_le ..).trans_eq (candidates_card B L v)

theorem ties_nonempty (B : Basis d) (L : List (Coeff d)) (v : Coeff d) :
    (ties B L v).Nonempty := by
  obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_inf' (candidates_nonempty B L v) (energy B v)
  exact ⟨z, mem_ties.mpr ⟨hz, he.symm⟩⟩

theorem minimum_le (hB : B.det ≠ 0) (hL : Covers B L) (v z : Coeff d) :
    minimum B L v ≤ energy B v z :=
  (Finset.inf'_le (energy B v) (candidate_mem B L v (ShiftShell.parity z))).trans
    (candidate_le hB hL v z)

theorem minimum_attained (B : Basis d) (L : List (Coeff d)) (v : Coeff d) :
    ∃ z, energy B v z = minimum B L v := by
  obtain ⟨z, hz⟩ := ties_nonempty B L v
  exact ⟨z, (mem_ties.mp hz).2⟩

/-- The selected candidate in the parity class of any global minimizer
must be that very minimizer, regardless of how individual queries break ties. -/
theorem ties_eq_shell (hB : B.det ≠ 0) (hL : Covers B L) (v : Coeff d) :
    (ties B L v : Set (Coeff d)) = ShiftShell.shell B v (minimum B L v) 0 := by
  have hs (z : Coeff d) : z ∈ ShiftShell.shell B v (minimum B L v) 0 ↔
      energy B v z = minimum B L v := by simp [ShiftShell.shell, energy]
  ext z
  rw [Finset.mem_coe, mem_ties, hs, and_iff_right_of_imp]
  intro hz
  let y := (candidate B L v (ShiftShell.parity z)).get
  have hy : energy B v y = minimum B L v :=
    le_antisymm ((candidate_le hB hL v z).trans_eq hz) (minimum_le hB hL v y)
  have hu := ShiftShell.nearest_parity_subsingleton (ShiftShell.point_injective hB v)
    (minimum_le hB hL v) (ShiftShell.parity z)
  have he : z = y := hu ⟨(hs z).mpr hz, rfl⟩ ⟨(hs y).mpr hy, candidate_parity ..⟩
  exact he.symm ▸ (show y ∈ candidates B L v from candidate_mem ..)

theorem mem_ties_iff (hB : B.det ≠ 0) (hL : Covers B L) (v z : Coeff d) :
    z ∈ ties B L v ↔ ∀ w, energy B v z ≤ energy B v w := by
  constructor
  · intro hz w
    exact (mem_ties.mp hz).2.trans_le (minimum_le hB hL v w)
  · intro h
    obtain ⟨w, hw⟩ := minimum_attained B L v
    rw [← Finset.mem_coe, ties_eq_shell hB hL v]
    have he := le_antisymm ((h w).trans_eq hw) (minimum_le hB hL v z)
    simpa [ShiftShell.shell, energy] using he

end Integral

section Rational

variable {F : QMat d} {c : QV d}

/-- The floors below are exact because the common denominator clears the
half-basis and the base shift. Both shifts use the same denominator. -/
def halfBasis (F : QMat d) (c : QV d) : Basis d :=
  let Q := denominator F c
  Matrix.of fun i j => ⌊(Q : ℚ) * F i j / 2⌋

def basis (F : QMat d) (c : QV d) : Basis d :=
  Matrix.of fun i j => 2 * halfBasis F c i j

def shift (F : QMat d) (c : QV d) (e : Fin 2) : Coeff d :=
  let Q := denominator F c
  if e = 0 then 0 else fun i => ⌊(Q : ℚ) * c i⌋

def offset (F : QMat d) (c : QV d) (x : Fin 2 × Tags d) : Coeff d :=
  shift F c x.1 + halfBasis F c *ᵥ Duplication.lift x.2

private theorem floor_exact (q : ℚ) (hq : ∃ n : ℤ, (n : ℝ) = q) :
    (⌊q⌋ : ℝ) = (q : ℝ) := by
  obtain ⟨n, hn⟩ := hq
  rw [← Rat.floor_cast (α := ℝ), ← hn, Int.floor_intCast]

theorem halfBasis_cast (F : QMat d) (c : QV d) (i j : Fin d) :
    (halfBasis F c i j : ℝ) = denominator F c * castMatrix F i j / 2 := by
  have h := (DuplicationTail.cleared_denominator F c).basis i j
  simp only [halfBasis, of_apply]
  rw [floor_exact]
  · simp [castMatrix]
  · simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Matrix.map_apply]
      using h

theorem basis_cast (F : QMat d) (c : QV d) (i j : Fin d) :
    (basis F c i j : ℝ) = denominator F c * castMatrix F i j := by
  simp only [basis, of_apply, Int.cast_mul, Int.cast_ofNat, halfBasis_cast]
  ring

theorem shift_cast (F : QMat d) (c : QV d) (e : Fin 2) (i : Fin d) :
    (shift F c e i : ℝ) = denominator F c * (if e = 0 then 0 else castVec c) i := by
  unfold shift
  by_cases h : e = 0
  · simp [h]
  simp only [if_neg h]
  rw [floor_exact]
  · simp [castVec]
  · simpa only [Rat.cast_mul, Rat.cast_natCast] using
      (DuplicationTail.cleared_denominator F c).shift i

theorem basis_nonsingular (c : QV d) (hF : (castMatrix F).det ≠ 0) :
    (basis F c).det ≠ 0 := by
  have he : (Int.castRingHom ℝ).mapMatrix (basis F c) = (denominator F c : ℝ) • castMatrix F := by
    ext i j
    exact basis_cast F c i j
  have hq := (DuplicationTail.cleared_denominator F c).pos
  have hn : (Int.castRingHom ℝ) (basis F c).det ≠ 0 := by
    rw [RingHom.map_det, he, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')) hF
  exact fun h => hn (by rw [h, map_zero])

theorem list_exists (c : QV d) (hF : F.det ≠ 0) :
    ∃ L, Covers (basis F c) L ∧ L.length ≤ 2 * 2 ^ d := by
  apply VoronoiDescent.list_exists
  apply basis_nonsingular
  rw [← RationalGeometry.cast_det]
  exact Rat.cast_ne_zero.mpr hF

/-- The integer objective is the squared distance multiplied by the
square of the common denominator, for every coefficient vector. -/
theorem energy_cast (F : QMat d) (c : QV d) (x : Fin 2 × Tags d) (z : Coeff d) :
    (energy (basis F c) (offset F c x) z : ℝ) =
      (denominator F c : ℝ) ^ 2 *
        distSq (castMatrix F) (if x.1 = 0 then 0 else castVec c) x.2 z := by
  have hx (i : Fin d) : (ShiftShell.point (basis F c) (offset F c x) z i : ℝ) =
      (denominator F c : ℝ) * (Triangular.point (castMatrix F) z +
        ((if x.1 = 0 then 0 else castVec c) + Duplication.halfShift (castMatrix F) x.2)) i := by
    simp only [ShiftShell.point, offset, Pi.add_apply, Matrix.mulVec, dotProduct,
      Int.cast_add, Int.cast_sum, Int.cast_mul, shift_cast, halfBasis_cast, basis_cast,
      Triangular.point, Duplication.halfShift, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    ring_nf
  simp only [energy, ShiftShell.normSq, Int.cast_sum, Int.cast_pow, hx, distSq, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Materialize the integer basis and offset once per site, before running
the parity queries. Return the minimum in the original rational units. -/
def solveRational (F : QMat d) (c : QV d) (L : List (Coeff d)) (x : Fin 2 × Tags d) :
    ℚ × Finset (Triangular.Z d) :=
  let A := Vector.ofFn (fun i => Vector.ofFn (basis F c i))
  let v := Vector.ofFn (offset F c x)
  let p := solve (Matrix.of fun i j => (A.get i).get j) L v.get
  ((p.1 : ℚ) / (denominator F c : ℚ) ^ 2, p.2)

def table (F : QMat d) (c : QV d) (L : List (Coeff d)) (x : Fin 2 × Tags d) :
    Finset (Triangular.Z d) := (solveRational F c L x).2

def delta (F : QMat d) (c : QV d) (L : List (Coeff d)) (x : Fin 2 × Tags d) : ℚ :=
  (solveRational F c L x).1

theorem solveRational_eq (F : QMat d) (c : QV d) (L : List (Coeff d)) (x : Fin 2 × Tags d) :
    solveRational F c L x =
      ((minimum (basis F c) L (offset F c x) : ℚ) / (denominator F c : ℚ) ^ 2,
        ties (basis F c) L (offset F c x)) := by
  have hv (f : Coeff d) : (Vector.ofFn f).get = f := funext (Vector.get_ofFn _)
  have hA : (Matrix.of fun i j =>
      ((Vector.ofFn (fun i => Vector.ofFn (basis F c i))).get i).get j) = basis F c := by
    ext i j
    simp only [Matrix.of_apply, Vector.get_ofFn]
  simp only [solveRational, hA, hv]
  rfl

theorem table_ties (F : QMat d) (c : QV d) (L : List (Coeff d)) (x : Fin 2 × Tags d) :
    table F c L x = ties (basis F c) L (offset F c x) := by rw [table, solveRational_eq]

theorem table_nonempty (F : QMat d) (c : QV d) (L : List (Coeff d)) (x : Fin 2 × Tags d) :
    (table F c L x).Nonempty := by rw [table_ties]; exact ties_nonempty ..

theorem table_card_le (F : QMat d) (c : QV d) (L : List (Coeff d)) (x : Fin 2 × Tags d) :
    (table F c L x).card ≤ 2 ^ d := by rw [table_ties]; exact ties_card_le ..

theorem table_eq (hF : (castMatrix F).det ≠ 0) (hL : Covers (basis F c) L)
    (x : Fin 2 × Tags d) (z : Triangular.Z d) :
    z ∈ table F c L x ↔ ∀ w,
      distSq (castMatrix F) (if x.1 = 0 then 0 else castVec c) x.2 z ≤
      distSq (castMatrix F) (if x.1 = 0 then 0 else castVec c) x.2 w := by
  rw [table_ties, mem_ties_iff (basis_nonsingular c hF) hL]
  apply forall_congr'
  intro w
  have hq : 0 < (denominator F c : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (DuplicationTail.cleared_denominator F c).pos) _
  rw [← Int.cast_le (R := ℝ), energy_cast, energy_cast, mul_le_mul_iff_right₀ hq]

theorem delta_isMinimum (hF : (castMatrix F).det ≠ 0) (hL : Covers (basis F c) L)
    (x : Fin 2 × Tags d) :
    IsMinimum (castMatrix F) (if x.1 = 0 then 0 else castVec c) x.2 (delta F c L x : ℝ) := by
  have hq : 0 < (denominator F c : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (DuplicationTail.cleared_denominator F c).pos) _
  simp only [delta, solveRational_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
    Rat.cast_natCast]
  constructor
  · intro z
    rw [div_le_iff₀ hq, mul_comm, ← energy_cast]
    exact_mod_cast minimum_le (basis_nonsingular c hF) hL (offset F c x) z
  · obtain ⟨z, hz⟩ := minimum_attained (basis F c) L (offset F c x)
    refine ⟨z, ?_⟩
    rw [eq_div_iff hq.ne', mul_comm, ← energy_cast, hz]

/-- Agreement with the finite set used in the analytic initial table. -/
theorem table_eq_nearest (hF : (castMatrix F).det ≠ 0) (hL : Covers (basis F c) L)
    (x : Fin 2 × Tags d) {δ : Minima d}
    (hd : IsMinimum (castMatrix F) (if x.1 = 0 then 0 else castVec c) x.2
      (δ (if x.1 = 0 then 0 else castVec c) x.2)) :
    table F c L x = nearest hF δ (if x.1 = 0 then 0 else castVec c) x.2 := by
  ext z
  rw [table_eq hF hL, DuplicationTail.mem_nearest]
  exact ⟨fun h => IsMinimum.unique ⟨h, z, rfl⟩ hd, fun h w => h.trans_le (hd.lower w)⟩

end Rational

end DLog.ClosestShell
