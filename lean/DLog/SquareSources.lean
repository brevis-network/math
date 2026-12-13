import DLog.SquareStorage
import DLog.ParityCost

/-!
# Heights of the closest vectors and their phases

Each candidate returned in a parity class has no larger squared length
than the binary representative in that class. This gives a bit bound on
the integer objective, on every minimizing coefficient, and on the exact
rational inputs to the phase and Gaussian evaluations.
-/

namespace DLog.SquareSources

open Matrix Finset
open RationalGeometry (QMat QV castMatrix)
open PairRows (Height Entries Coordinates)
open VoronoiDescent (Coeff Class Covers)
open ClosestShell (basis offset rep candidate candidates energy)
open DuplicationTail (denominator)
open DuplicationTable (Site rationalPoint)
open ParityCost (denBits gridBits)
open SquareBits (Query query)
open SquareStorage (source)

variable {d b : ℕ} {F : QMat d} {c ξ : QV d} {L : List (Coeff d)}

def repBits (d b : ℕ) := d + 1 + gridBits d b

def scoreBits (d b : ℕ) := d + 2 * repBits d b

def pointBits (d b : ℕ) := scoreBits d b + denBits d b

def coefficientBits (d b : ℕ) :=
  d * (4 * PairRows.detBits d b + (pointBits d b + pointBits d b + 1) + 1)

def angleBits (d b : ℕ) := d * (b + pointBits d b + 1)

def minimumBits (d b : ℕ) := scoreBits d b + 2 * denBits d b

/-- The integral squared score of the binary representative. -/
theorem rep_score (hF : Entries F b) (hc : Coordinates c b) (y : Site d) (r : Class d 2) :
    energy (basis F c) (offset F c y) (rep r) ≤ (2 : ℤ)^scoreBits d b := by
  let w := ShiftShell.point (basis F c) (offset F c y) (rep r)
  have hw (i : Fin d) : w i ^ 2 ≤ ((2 : ℤ)^repBits d b)^2 := by
    rw [sq_le_sq, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2^repBits d b), ← Int.natCast_natAbs]
    exact_mod_cast ParityCost.coordinate hF hc y r i
  have hs := sum_le_card_nsmul univ (fun i => w i ^ 2) _ (fun i _ => hw i)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  refine hs.trans ?_
  rw [scoreBits, pow_add, Nat.mul_comm 2, pow_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le) (sq_nonneg _)

private theorem nonsingular (hf : F.det ≠ 0) (c : QV d) : (basis F c).det ≠ 0 :=
  ClosestShell.basis_nonsingular c
    (by rw [← RationalGeometry.cast_det]; exact Rat.cast_ne_zero.mpr hf)

/-- The estimate covers all parity candidates, including those discarded
when selecting the minimum. -/
theorem candidate_score (hf : F.det ≠ 0) (hl : Covers (basis F c) L)
    (hF : Entries F b) (hc : Coordinates c b) (y : Site d) {z : Coeff d}
    (hz : z ∈ candidates (basis F c) L (offset F c y)) :
    energy (basis F c) (offset F c y) z ≤ (2 : ℤ)^scoreBits d b := by
  rw [candidates, Finset.mem_map] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hv
  have he := ClosestShell.candidate_le (nonsingular hf c) hl (offset F c y) (rep r)
  rw [ClosestShell.rep_parity] at he
  exact he.trans (rep_score hF hc y r)

private theorem score_abs {w : Coeff d} {k : ℕ} (h : ShiftShell.normSq w ≤ (2 : ℤ)^k) :
    (ShiftShell.normSq w).natAbs ≤ 2^k := by
  have hp := ShiftShell.normSq_nonneg w
  have ht : ((ShiftShell.normSq w).natAbs : ℤ) ≤ (2 : ℤ)^k := by
    rw [Int.natAbs_of_nonneg hp]
    exact h
  exact_mod_cast ht

private theorem coord_abs {w : Coeff d} {k : ℕ} (h : ShiftShell.normSq w ≤ (2 : ℤ)^k)
    (i : Fin d) : (w i).natAbs ≤ 2^k := by
  have he : w i ^ 2 ≤ (2 : ℤ)^k :=
    (single_le_sum (f := fun j => w j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  have hh : (w i).natAbs ^ 2 ≤ 2 ^ k := by
    have hx : ((w i).natAbs : ℤ)^2 ≤ (2 : ℤ)^k := by rwa [Int.natCast_natAbs, sq_abs]
    exact_mod_cast hx
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hh

theorem scaled_point (F : QMat d) (c : QV d) (y : Site d) (z : Coeff d) (i : Fin d) :
    rationalPoint F c y z i =
      (ShiftShell.point (basis F c) (offset F c y) z i : ℚ) / (denominator F c : ℚ) := by
  have hq : (denominator F c : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (DuplicationTail.cleared_denominator F c).pos.ne'
  rw [eq_div_iff hq]
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast]
  change RationalGeometry.castVec (rationalPoint F c y z) i * _ = _
  rw [mul_comm, DuplicationTable.cast_point]
  simp only [ShiftShell.point, offset, Pi.add_apply, Matrix.mulVec, dotProduct,
    Int.cast_add, Int.cast_sum, Int.cast_mul, ClosestShell.shift_cast, ClosestShell.halfBasis_cast,
    ClosestShell.basis_cast, Triangular.point, Duplication.halfShift, Pi.smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum]
  ring_nf

private theorem den_height (hF : Entries F b) (hc : Coordinates c b) :
    Height (denominator F c : ℚ) (denBits d b) := by
  simp only [Height, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
  exact ⟨ParityCost.denominator_bound hF hc, Nat.one_le_two_pow⟩

theorem point_height (hF : Entries F b) (hc : Coordinates c b) (y : Site d) {z : Coeff d}
    (hz : energy (basis F c) (offset F c y) z ≤ (2 : ℤ)^scoreBits d b) :
    Coordinates (rationalPoint F c y z) (pointBits d b) := by
  intro i
  rw [scaled_point]
  exact (Height.int (coord_abs hz i)).div (den_height hF hc)

theorem zero_score (hF : Entries F b) (hc : Coordinates c b) (y : Site d) :
    energy (basis F c) (offset F c y) 0 ≤ (2 : ℤ)^scoreBits d b := by
  have h : rep (0 : Class d 2) = 0 := by
    funext i
    simp [rep]
  rw [← h]
  exact rep_score hF hc _ _

/-- The coefficient bound holds in the original basis after transfer from the
auxiliary reduced basis used to generate the parity list. -/
theorem coefficients (hf : F.det ≠ 0) (hF : Entries F b) (hc : Coordinates c b)
    (y : Site d) {z : Coeff d}
    (hz : energy (basis F c) (offset F c y) z ≤ (2 : ℤ)^scoreBits d b) :
    ∀ i, (z i).natAbs ≤ 2 ^ coefficientBits d b := by
  have hi : Entries F⁻¹ (4 * PairRows.detBits d b) := PairRows.inverse hF
  have he : F⁻¹ *ᵥ (rationalPoint F c y z - rationalPoint F c y 0) =
      fun i => (z i : ℚ) := by
    have h0 : (fun i => ((0 : Coeff d) i : ℚ)) = 0 := by funext i; simp
    rw [rationalPoint, rationalPoint, h0, mulVec_zero, zero_add, add_sub_cancel_right,
      mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hf), one_mulVec]
  have hu := point_height hF hc y hz
  have hv := point_height hF hc y (zero_score hF hc y)
  have hm : Coordinates (rationalPoint F c y z - rationalPoint F c y 0)
      (pointBits d b + pointBits d b + 1) := fun i => (hu i).sub (hv i)
  have hr := hi.mulVec hm
  rw [he, Fintype.card_fin] at hr
  intro i
  have h := (hr i).1
  rwa [Rat.num_intCast] at h

/-- The full set of candidates and its selected ties use the same bounds. -/
theorem candidate_bounds (hf : F.det ≠ 0) (hl : Covers (basis F c) L)
    (hF : Entries F b) (hc : Coordinates c b) (hξ : Coordinates ξ b)
    (y : Site d) {z : Coeff d} (hz : z ∈ candidates (basis F c) L (offset F c y)) :
    (∀ i, (z i).natAbs ≤ 2 ^ coefficientBits d b) ∧
    Coordinates (rationalPoint F c y z) (pointBits d b) ∧
    Height (ξ ⬝ᵥ rationalPoint F c y z) (angleBits d b) := by
  have he := candidate_score hf hl hF hc y hz
  have hp := point_height hF hc y he
  exact ⟨coefficients hf hF hc y he, hp, PairRows.height_dot hξ hp⟩

theorem minimum_height (hf : F.det ≠ 0) (hl : Covers (basis F c) L)
    (hF : Entries F b) (hc : Coordinates c b) (y : Site d) :
    Height (ClosestShell.delta F c L y) (minimumBits d b) := by
  obtain ⟨z, hz⟩ := ClosestShell.ties_nonempty (basis F c) L (offset F c y)
  obtain ⟨hm, he⟩ := ClosestShell.mem_ties.mp hz
  have hs := candidate_score hf hl hF hc y hm
  rw [ClosestShell.delta, ClosestShell.solveRational_eq, ← he]
  exact (Height.int (score_abs hs)).div (den_height hF hc).square

theorem score_radius {r : ℤ} {Q : ℕ} (hq : 0 < Q) :
    AdaptiveGap.radius ((r : ℚ) / (Q : ℚ)^2) ≤ Q + 1 := by
  unfold AdaptiveGap.radius
  split
  · rename_i h
    have hp : 0 < (Q : ℚ)^2 := by positivity
    have hq' : 0 < (r : ℚ) := (div_pos_iff_of_pos_right hp).mp h
    have hr : (1 : ℚ) ≤ r := by
      have hr' : 0 < r := by exact_mod_cast hq'
      exact_mod_cast (show (1 : ℤ) ≤ r by omega)
    apply Nat.add_le_add_right
    apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt'.mpr
    refine lt_of_le_of_lt (b := Q^2) (Nat.ceil_le.mpr ?_)
      (Nat.pow_lt_pow_left (Nat.lt_succ_self Q) (by decide))
    rw [Nat.cast_pow, div_le_iff₀ h, mul_div_cancel₀ _ hp.ne']
    exact hr
  · exact Nat.zero_le _

/-- This also bounds the untruncated gap estimate of each site. -/
theorem positive_radius (F : QMat d) (c : QV d) (L : List (Coeff d)) (y : Site d)
    (z : Coeff d) :
    AdaptiveGap.radius (DuplicationTable.energy F c y z - ClosestShell.delta F c L y) ≤
      denominator F c + 1 := by
  rw [← AdaptiveGap.energy_ratio, ClosestShell.delta, ClosestShell.solveRational_eq,
    ← sub_div, ← Int.cast_sub]
  exact score_radius (DuplicationTail.cleared_denominator F c).pos

theorem data_height {q : Query d} (hf : q.B.det ≠ 0) (hF : Entries q.B b)
    (hc : Coordinates q.c b) (y : Site d) :
    Height ((source q).delta y) (minimumBits d b) := by
  simp only [source, DuplicationTable.data, DuplicationTable.lookup_prepare, AdaptiveGap.minimum_table]
  exact minimum_height hf (ParityTable.prepare_correct hf q.c) hF hc y

theorem tie_bounds {q : Query d} (hf : q.B.det ≠ 0) (hF : Entries q.B b)
    (hc : Coordinates q.c b) (hν : Coordinates q.ν b)
    (y : Site d) {z : Coeff d} (hz : z ∈ (source q).ties y) :
    (∀ i, (z i).natAbs ≤ 2 ^ coefficientBits d b) ∧
    Coordinates (rationalPoint q.B q.c y z) (pointBits d b) ∧
    Height ((source q).angle y z) (angleBits d b) := by
  simp only [source, DuplicationTable.data, DuplicationTable.lookup_prepare,
    ClosestShell.table_ties] at hz
  exact candidate_bounds hf (ParityTable.prepare_correct hf q.c) hF hc hν y
    (ClosestShell.mem_ties.mp hz).1

theorem gap_height {q : Query d} (hf : q.B.det ≠ 0) (hF : Entries q.B b)
    (hc : Coordinates q.c b) (y : Site d) (j : ℕ) (i : Fin (2^d)) :
    Height (DuplicationTable.gap (source q) j y i) (j + 3 * minimumBits d b + 3) := by
  have he := data_height hf hF hc
  have hp : Height ((2 : ℚ)^j) j := by
    have hn : Height ((2 ^ j : ℕ) : ℚ) j := by simp [Height, Nat.one_le_two_pow]
    simpa using hn
  rw [DuplicationTable.gap]
  exact ((PairRows.height_two.mul hp).mul
    (((he _).add (he _)).sub (he _))).mono (by omega)

private theorem vector_bound {n C : ℕ} {α : Type}
    (f : Fin 2 → Fin (2 ^ n) → ℕ × α) (h : ∀ s i, (f s i).1 ≤ C) :
    (univ.sup fun s : Fin 2 => univ.sup fun i : Fin (2^n) =>
      (((Vector.ofFn (fun x => Vector.ofFn (f x))).get s).get i).1) ≤ C := by
  refine Finset.sup_le fun s _ => Finset.sup_le fun i _ => ?_
  rw [Vector.get_ofFn, Vector.get_ofFn]
  exact h s i

/-- This bound is on the raw internal scale, before taking the minimum
with the clearing denominator. -/
theorem scale_le (F : QMat d) (c : QV d) (L : List (Coeff d)) :
    AdaptiveGap.scale F c L ≤ max (PairReference.plan F 0).width (denominator F c + 1) := by
  rw [AdaptiveGap.scale, AdaptiveGap.prepare]
  dsimp only
  refine max_le_max le_rfl ?_
  apply vector_bound
  intro s i
  apply Finset.sup_le
  intro y _
  exact score_radius (DuplicationTail.cleared_denominator F c).pos

section Powers

variable {x a u i j : ℕ}

private theorem plus (hx : 9 ≤ x) (ha : a ≤ x^i) (hu : u ≤ x^j) : a + u ≤ x^(max i j + 1) := by
  have hp : 0 < x := by omega
  rw [pow_succ]
  have h₁ := ha.trans (Nat.pow_le_pow_right hp (le_max_left i j))
  have h₂ := hu.trans (Nat.pow_le_pow_right hp (le_max_right i j))
  exact (Nat.add_le_add h₁ h₂).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega))

private theorem times (ha : a ≤ x^i) (hu : u ≤ x^j) : a * u ≤ x^(i + j) :=
  (Nat.mul_le_mul ha hu).trans_eq (pow_add _ _ _).symm

private theorem sizes (hx : 9 ≤ x) (hd : d ≤ x) :
    scoreBits d (x^32) ≤ x^40 ∧ pointBits d (x^32) ≤ x^41 ∧
    coefficientBits d (x^32) ≤ x^46 ∧ angleBits d (x^32) ≤ x^44 ∧
    minimumBits d (x^32) ≤ x^41 ∧ PairRows.widthBits d d (x^32) ≤ x^47 := by
  have hn : d ≤ x^1 := by rwa [pow_one]
  have hb : x^32 ≤ x^32 := le_rfl
  have h₁ : 1 ≤ x^0 := by rw [pow_zero]
  have h₂ : 2 ≤ x^1 := by rw [pow_one]; omega
  have h₄ : 4 ≤ x^1 := by rw [pow_one]; omega
  have hq : denBits d (x^32) ≤ x^36 :=
    plus hx (times (times (plus hx hb h₁) hn) hn) (times hb hn)
  have hg : gridBits d (x^32) ≤ x^37 := plus hx hq hb
  have hr : repBits d (x^32) ≤ x^38 := plus hx (plus hx hn h₁) hg
  have hs : scoreBits d (x^32) ≤ x^40 := plus hx hn (times h₂ hr)
  have hp : pointBits d (x^32) ≤ x^41 := plus hx hs hq
  have hdet : PairRows.detBits d (x^32) ≤ x^37 :=
    times (plus hx (plus hx hn (times (times hb hn) hn)) hb) hn
  have hG := times hn (plus hx (plus hx hb hb) h₁)
  have hI := times (plus hx (plus hx hn (times (times hG hn) hn)) hG) hn
  have hL := times hn (plus hx (plus hx (times h₄ hI) hb) h₁)
  exact ⟨hs, hp, times hn (plus hx (plus hx (times h₄ hdet) (plus hx (plus hx hp hp) h₁)) h₁),
    times hn (plus hx (plus hx hb hp) h₁), plus hx hs (times h₂ hq),
    plus hx (plus hx (plus hx h₁ (plus hx hn hn)) (times h₂ hL)) h₂⟩

/-- Source data and all Gaussian gap arguments of the duplication table. -/
structure SourceBounds (q : Query d) (x : ℕ) : Prop where
  scale : AdaptiveGap.scale q.B q.c (ParityTable.prepare q.B) ≤ 2^(x^47)
  minimum : ∀ y, Height ((source q).delta y) (x^41)
  gap : ∀ y j, j ≤ (AdaptiveBits.actual q).J → ∀ i,
    Height (DuplicationTable.gap (source q) j y i) (x^49)
  tied : ∀ y z, z ∈ (source q).ties y →
    (∀ i, (z i).natAbs ≤ 2^(x^46)) ∧
    Coordinates (rationalPoint q.B q.c y z) (x^41) ∧
    Height ((source q).angle y z) (x^44)

theorem uniform {ι : Type} [Fintype ι] {F : Matrix ι (Fin d) ℚ} {a ξ : ι → ℚ} {t : ℕ}
    (h : SquarePower.Uniform F a ξ t x) (hx : 9 ≤ x) (hd : d ≤ x) :
    SourceBounds (query F a ξ t) x := by
  obtain ⟨_, hp, hc, ha, hm, hw⟩ := sizes hx hd
  refine ⟨?_, fun y => (data_height h.det h.basis h.shift y).mono hm, ?_, ?_⟩
  · refine (scale_le _ _ _).trans (max_le ?_ ?_)
    · have he := PairRows.width_le h.basis 0
      rw [Fintype.card_fin] at he
      exact (Nat.le_add_left _ 1).trans
        (he.trans (Nat.pow_le_pow_right (by decide) hw))
    · have he : denominator (query F a ξ t).B (query F a ξ t).c ≤ 2^(x^27) := h.denominator
      have hu : x^27 + 1 ≤ x^47 :=
        (plus hx (le_refl (x^27)) (by simp : 1 ≤ x^0)).trans
          (Nat.pow_le_pow_right (by omega) (by decide))
      refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := x^27)
      omega
  · intro y j hj i
    have h₃ : 3 ≤ x^1 := by rw [pow_one]; omega
    exact (gap_height h.det h.basis h.shift y j i).mono
      (plus hx (plus hx (hj.trans h.depth) (times h₃ hm)) h₃)
  · intro y z hz
    obtain ⟨he, hr, ht⟩ := tie_bounds h.det h.basis h.shift h.frequency y hz
    exact ⟨fun i => (he i).trans (Nat.pow_le_pow_right (by decide) hc),
      fun i => (hr i).mono hp, ht.mono ha⟩

end Powers

end DLog.SquareSources
