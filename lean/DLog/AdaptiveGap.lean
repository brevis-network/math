import DLog.DuplicationResult
import DLog.PairReference
import DLog.AdaptiveMass

/-!
# Adaptive separation of the nearest shell

One closest-vector query per coefficient parity class at each site yields
both the complete set of ties and the positive gaps among the candidates.
For all other points the midpoint inequality gives a lower bound in terms
of a nonzero vector of the unshifted lattice. Its separation follows from
the rational left inverse. All data used to select a scale are exact.
-/

namespace DLog.AdaptiveGap

open Matrix
open DLog.Duplication (IsMinimum distSq)
open DLog.DuplicationTable (Site Sources labels)
open DLog.ClosestShell (basis offset candidates candidate candidate_mem)
open DLog.DuplicationTail (denominator)
open DLog.RationalGeometry (QMat QV castMatrix castVec)
open DLog.Triangular (Z point)
open DLog.VoronoiDescent (Basis Coeff Covers)

variable {d : ℕ}

/-- A positive candidate gap `q` requires an inverse square at most `q`.
Ties impose no restriction. -/
def radius (q : ℚ) : ℕ := if 0 < q then Nat.sqrt ⌈1 / q⌉₊ + 1 else 0

private theorem radius_bound {q : ℚ} {N : ℕ} (hq : 0 < q) (h : radius q ≤ N) :
    1 / (N : ℚ) ^ 2 ≤ q := by
  rw [radius, if_pos hq] at h
  have hn : 0 < N := (Nat.succ_pos _).trans_le h
  refine (one_div_le (by positivity) hq).mpr ((Nat.le_ceil _).trans ?_)
  exact_mod_cast (Nat.lt_succ_sqrt' _).le.trans (Nat.pow_le_pow_left h 2)

/-- Keep the integer scores next to the materialized query results. -/
private def score (B : Basis d) (v : Coeff d) : Coeff d ↪ Coeff d × ℤ :=
  ⟨fun z => (z, ClosestShell.energy B v z), fun _ _ he => congrArg Prod.fst he⟩

/-- The projection is injective on a single level, even for tied minima. -/
private def level (S : Finset (Coeff d × ℤ)) (m : ℤ) : Finset (Coeff d) :=
  let T := S.filter fun p => p.2 = m
  T.attach.map ⟨fun p => p.val.1, by
    intro p q h
    apply Subtype.ext
    exact Prod.ext h ((Finset.mem_filter.mp p.2).2.trans (Finset.mem_filter.mp q.2).2.symm)⟩

private theorem mem_level {S : Finset (Coeff d × ℤ)} {m : ℤ} {z : Coeff d} :
    z ∈ level S m ↔ (z, m) ∈ S := by
  rw [level, Finset.mem_map]
  constructor
  · rintro ⟨p, _, rfl⟩
    obtain ⟨hp, hm⟩ := Finset.mem_filter.mp p.property
    change (p.val.1, m) ∈ S
    have he : (p.val.1, m) = p.val := Prod.ext rfl hm.symm
    rwa [he]
  · intro hz
    exact ⟨⟨(z, m), Finset.mem_filter.mpr ⟨hz, rfl⟩⟩, Finset.mem_attach .., rfl⟩

private theorem level_min (B : Basis d) (L : List (Coeff d)) (v : Coeff d) :
    level ((candidates B L v).map (score B v)) (ClosestShell.minimum B L v) =
      ClosestShell.ties B L v := by
  ext z
  rw [mem_level, Finset.mem_map, ClosestShell.mem_ties]
  constructor
  · rintro ⟨y, hy, he⟩
    have h : y = z := congrArg Prod.fst he
    subst y
    exact ⟨hy, congrArg Prod.snd he⟩
  · rintro ⟨hz, he⟩
    exact ⟨z, hz, Prod.ext rfl he⟩

private abbrev Row (d : ℕ) := ℕ × Finset (Z d) × ℚ

/-- All three results use the same list of candidate vectors and scores.
The gap is formed by integer subtraction before division by `Q²`. -/
private def site (B : Basis d) (L : List (Coeff d)) (v : Coeff d) (Q : ℕ) : Row d :=
  let S := (candidates B L v).map (score B v)
  let m := S.inf' (ClosestShell.candidates_nonempty B L v).map Prod.snd
  let q := (Q : ℚ) ^ 2
  (S.sup (fun p => radius ((↑(p.2 - m) : ℚ) / q)), level S m, (m : ℚ) / q)

private theorem site_eq (B : Basis d) (L : List (Coeff d)) (v : Coeff d) (Q : ℕ) :
    site B L v Q =
      ((candidates B L v).sup fun z =>
        radius ((↑(ClosestShell.energy B v z - ClosestShell.minimum B L v) : ℚ) / (Q : ℚ)^2),
        ClosestShell.ties B L v, (ClosestShell.minimum B L v : ℚ) / (Q : ℚ)^2) := by
  simp only [site, Finset.inf'_map, Finset.sup_map]
  rw [← level_min]
  rfl

private abbrev Rows (d : ℕ) := Vector (Vector (Row d) (2 ^ d)) 2

/-- Materialize the common basis once and the offset once per site. -/
@[noinline] private def rows (F : QMat d) (c : QV d) (L : List (Coeff d)) : Rows d :=
  let A := Vector.ofFn (fun i => Vector.ofFn (basis F c i))
  let B := Matrix.of fun i j => (A.get i).get j
  let Q := denominator F c
  Vector.ofFn fun s => Vector.ofFn fun i =>
    let v := Vector.ofFn (offset F c (s, labels d i))
    site B L v.get Q

private theorem rows_get (F : QMat d) (c : QV d) (L : List (Coeff d))
    (s : Fin 2) (i : Fin (2 ^ d)) :
    ((rows F c L).get s).get i =
      site (basis F c) L (offset F c (s, labels d i)) (denominator F c) := by
  have hv (f : Coeff d) : (Vector.ofFn f).get = f := funext (Vector.get_ofFn _)
  simp only [rows, Vector.get_ofFn, hv]
  rfl

/-- The same traversal prepares the source table and the separation certificate. -/
structure Prepared (d : ℕ) where
  scale : ℕ
  sources : Sources d

@[noinline] def prepare (F : QMat d) (c : QV d) (L : List (Coeff d)) : Prepared d :=
  let A := rows F c L
  let r := Finset.univ.sup fun s : Fin 2 =>
    Finset.univ.sup fun i : Fin (2 ^ d) => ((A.get s).get i).1
  ⟨max (PairReference.plan F 0).width r,
    Vector.ofFn fun s => Vector.ofFn fun i => ((A.get s).get i).2⟩

def scale (F : QMat d) (c : QV d) (L : List (Coeff d)) : ℕ := (prepare F c L).scale

theorem width_le (F : QMat d) (c : QV d) (L : List (Coeff d)) :
    (PairReference.plan F 0).width ≤ scale F c L := le_max_left _ _

theorem scale_pos (F : QMat d) (c : QV d) (L : List (Coeff d)) :
    0 < scale F c L := (PairReference.width_pos F 0).trans_le (width_le F c L)

/-- Scores from the integer search in the units of the rational input. -/
theorem energy_ratio (F : QMat d) (c : QV d) (x : Site d) (z : Z d) :
    (ClosestShell.energy (basis F c) (offset F c x) z : ℚ) / (denominator F c : ℚ)^2 =
      DuplicationTable.energy F c x z := by
  apply Rat.cast_injective (α := ℝ)
  have hp : 0 < (denominator F c : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (DuplicationTail.cleared_denominator F c).pos) _
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_natCast, ClosestShell.energy_cast,
    DuplicationTable.energy_cast, mul_comm, mul_div_cancel_right₀ _ hp.ne']

/-- Even without a completeness hypothesis, all returned ties have the
same score and at least one is returned. -/
theorem minimum_table (F : QMat d) (c : QV d) (L : List (Coeff d)) (x : Site d) :
    DuplicationTable.minimum F c x (ClosestShell.table F c L x) = ClosestShell.delta F c L x := by
  have hn := ClosestShell.table_nonempty F c L x
  obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_inf' hn (DuplicationTable.energy F c x)
  rw [DuplicationTable.minimum, dif_pos hn, he, ← energy_ratio]
  rw [ClosestShell.table_ties] at hz
  rw [(ClosestShell.mem_ties.mp hz).2, ClosestShell.delta, ClosestShell.solveRational_eq]

/-- Agreement of the shared preparation with the original source table,
independent of precision or correctness of the input list. -/
theorem sources_eq (F : QMat d) (c : QV d) (L : List (Coeff d)) :
    (prepare F c L).sources = DuplicationTable.prepare F c (ClosestShell.table F c L) := by
  apply Vector.ext
  intro s hs
  apply Vector.ext
  intro i hi
  simp only [prepare, DuplicationTable.prepare, Vector.getElem_ofFn, rows_get, site_eq,
    minimum_table]
  simp only [ClosestShell.table_ties, ClosestShell.delta, ClosestShell.solveRational_eq]

/-- The global scale dominates each candidate's positive-gap requirement. -/
theorem candidate_radius (F : QMat d) (c : QV d) (L : List (Coeff d)) (x : Site d)
    {z : Z d} (hz : z ∈ candidates (basis F c) L (offset F c x)) :
    radius (DuplicationTable.energy F c x z - ClosestShell.delta F c L x) ≤ scale F c L := by
  have h : (((rows F c L).get x.1).get ((labels d).symm x.2)).1 ≤ scale F c L := by
    simp only [scale, prepare]
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup_of_le (Finset.mem_univ x.1)
      (Finset.le_sup (f := fun i => (((rows F c L).get x.1).get i).1) (Finset.mem_univ ((labels d).symm x.2)))
  rw [rows_get, Equiv.apply_symm_apply, Prod.mk.eta, site_eq] at h
  refine le_trans (Finset.le_sup_of_le hz ?_) h
  simp only [Int.cast_sub, sub_div, energy_ratio, ClosestShell.delta,
    ClosestShell.solveRational_eq, le_refl]

variable {F : QMat d} {c : QV d} {L : List (Coeff d)}

private theorem cast_regular (hf : F.det ≠ 0) : (castMatrix F).det ≠ 0 := by
  rw [← RationalGeometry.cast_det]
  exact Rat.cast_ne_zero.mpr hf

private theorem one_le_distance (F : QMat d) {w : Z d} (hw : w ≠ 0) :
    1 ≤ PairReference.distance (PairReference.plan F 0).center w := by
  have hc : (PairReference.plan F 0).center = 0 := by simp [PairReference.plan]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  change w i ≠ 0 at hi
  have hi' : (1 : ℚ) ≤ (w i : ℚ) ^ 2 := by
    have hs : (1 : ℤ) ^ 2 ≤ (w i) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_one]; exact Int.one_le_abs hi)
    rw [one_pow] at hs
    exact_mod_cast hs
  simp only [hc, PairReference.distance, Pi.zero_apply, sub_zero]
  exact hi'.trans (Finset.single_le_sum (f := fun j => (w j : ℚ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- The width alone already controls all nonzero unshifted lattice vectors. -/
theorem width_gap (hf : F.det ≠ 0) {w : Z d} (hw : w ≠ 0) :
    1 / ((PairReference.plan F 0).width : ℝ) ^ 2 ≤
      point (castMatrix F) w ⬝ᵥ point (castMatrix F) w := by
  have hp := PairReference.width_pos F 0
  have hd := PairReference.distance_le (mulVec_injective_of_det_ne_zero hf) 0 w
  have he : 1 / ((PairReference.plan F 0).width : ℚ) ^ 2 ≤ PairReference.energy F 0 w := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact le_trans (by linarith only [one_le_distance F hw]) hd
  have h := (Rat.cast_le (K := ℝ)).mpr he
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast, PairReference.energy,
    PairReference.position, add_zero, RationalGeometry.cast_dot, RationalGeometry.cast_mulVec,
    RationalGeometry.cast_int] at h
  exact h

private theorem candidate_gap (x : Site d) {z : Z d}
    (hm : z ∈ candidates (basis F c) L (offset F c x))
    (hz : ClosestShell.delta F c L x < DuplicationTable.energy F c x z) :
    1 / (scale F c L : ℚ) ^ 2 ≤ DuplicationTable.energy F c x z - ClosestShell.delta F c L x :=
  radius_bound (sub_pos.mpr hz) (candidate_radius F c L x hm)

/-- Every positive gap at every site is at least the same inverse square.
The minimum can be supplied in real units by any exact analytic model. -/
theorem gap (hf : F.det ≠ 0) (hl : Covers (basis F c) L) (x : Site d) {r : ℝ}
    (hr : IsMinimum (castMatrix F) (if x.1 = 0 then 0 else castVec c) x.2 r) (z : Z d)
    (hz : r < distSq (castMatrix F) (if x.1 = 0 then 0 else castVec c) x.2 z) :
    1 / (scale F c L : ℝ)^2 ≤
      distSq (castMatrix F) (if x.1 = 0 then 0 else castVec c) x.2 z - r := by
  let y := (candidate (basis F c) L (offset F c x) (ShiftShell.parity z)).get
  have hp : VoronoiDescent.residue 2 z = VoronoiDescent.residue 2 y :=
    (ClosestShell.candidate_parity (basis F c) L (offset F c x) (ShiftShell.parity z)).symm
  obtain ⟨w, hw⟩ := VoronoiDescent.residue_difference hp
  by_cases hw0 : w = 0
  · have hzy : z = y := by simpa only [hw0, smul_zero, add_zero] using hw
    have hm : z ∈ candidates (basis F c) L (offset F c x) := by
      rw [hzy]
      exact candidate_mem ..
    have he := hr.unique (ClosestShell.delta_isMinimum (cast_regular hf) hl x)
    rw [he, ← DuplicationTable.energy_cast F c x z] at hz ⊢
    have h := (Rat.cast_le (K := ℝ)).mpr (candidate_gap x hm ((Rat.cast_lt (K := ℝ)).mp hz))
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sub] using h
  · have hy : distSq (castMatrix F) (if x.1 = 0 then 0 else castVec c) x.2 y ≤
        distSq (castMatrix F) (if x.1 = 0 then 0 else castVec c) x.2 z := by
      have hq : 0 < (denominator F c : ℝ) ^ 2 :=
        pow_pos (Nat.cast_pos.mpr (DuplicationTail.cleared_denominator F c).pos) _
      have h := ClosestShell.candidate_le (ClosestShell.basis_nonsingular c (cast_regular hf))
        hl (offset F c x) z
      rw [← Int.cast_le (R := ℝ), ClosestShell.energy_cast, ClosestShell.energy_cast,
        mul_le_mul_iff_right₀ hq] at h
      exact h
    refine le_trans ?_ ((width_gap hf hw0).trans (AdaptiveMass.gap_of_parity hr hw hy))
    have hpw := PairReference.width_pos F 0
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (width_le F c L)) _)

/-- Rational version for the squared lengths and minimum computed by the table. -/
theorem gap_rat (hf : F.det ≠ 0) (hl : Covers (basis F c) L) (x : Site d) (z : Z d)
    (hz : ClosestShell.delta F c L x < DuplicationTable.energy F c x z) :
    1 / (scale F c L : ℚ)^2 ≤ DuplicationTable.energy F c x z - ClosestShell.delta F c L x := by
  have ht := (Rat.cast_lt (K := ℝ)).mpr hz
  rw [DuplicationTable.energy_cast] at ht
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sub,
    DuplicationTable.energy_cast]
  exact gap hf hl x (ClosestShell.delta_isMinimum (cast_regular hf) hl x) z ht

end DLog.AdaptiveGap
