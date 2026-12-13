import DLog.LLLRun
import DLog.ParityStep
import DLog.ParityTransfer
import DLog.ParityBasis

/-!
# A coefficient bound for shortest parity representatives

The terminal LLL sweep controls the sum of squared Gram–Schmidt lengths
in every prefix. Back substitution with step two gives a representative
of each prefix parity class within this squared length. The last row
of the prefix then bounds its last coefficient, even when the minimum
is attained more than once.
-/

namespace DLog.ParityBound

open Matrix
open DLog.Triangular (Mat Positive point triangularize)
open DLog.RationalGeometry (QMat castMatrix)
open DLog.GramMatrix (Valid change)
open DLog.RationalLLL
open DLog.VoronoiDescent (Basis Coeff lengthSq lengthSq_int lengthSq_cast residue)
open DLog.SplitGeometry (squared)

variable {n : ℕ}

/-- Sum of squared diagonal entries through column `i`, starting at zero. -/
def energy (R : Mat n) (i : Fin n) : ℝ :=
  ∑ k, if k ≤ i then (R k k) ^ 2 else 0

private theorem energy_zero (R : Mat (n + 1)) : energy R 0 = (R 0 0) ^ 2 := by
  simp [energy]

private theorem energy_succ (R : Mat (n + 1)) (i : Fin n) :
    energy R i.succ = (R 0 0) ^ 2 + energy (HKZ.tailBlock R) i := by
  simp [energy, Fin.sum_univ_succ, HKZ.tailBlock]

/-- The adjacent Lovász bound iterates to a geometric series in each prefix. -/
private theorem terminal_energy {G : QMat (n + 1)} {R : Mat (n + 1)}
    (hg : Valid G) (hr : Positive R) (hR : castMatrix G = Rᵀ * R)
    (ht : (sweep (3/4) G).violation = none) (i : Fin (n + 1)) :
    (R 0 0) ^ 2 ≤ 2 ^ i.val * (R i i) ^ 2 ∧
      energy R i ≤ (2 ^ (i.val + 1) - 1) * (R i i) ^ 2 := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by omega)
    norm_num [hi, energy_zero]
  | succ n ih =>
    cases i using Fin.cases with
    | zero => norm_num [energy_zero]
    | succ i =>
      obtain ⟨hp, ht'⟩ := terminal_pair hg ht
      have hproj := projected_gram hr hR
      have hr' := HKZ.tailBlock_positive hr
      have head : (R 0 0) ^ 2 ≤ 2 * (R (Fin.succ 0) (Fin.succ 0)) ^ 2 := by
        rw [← Rat.cast_le (K := ℝ), Rat.cast_mul, Rat.cast_ofNat,
          gram_first hr hR, gram_first hr' hproj] at hp
        rw [sq, sq]
        exact hp
      have hg' := (projection_le hg 0).1
      obtain ⟨h₁, h₂⟩ := ih hg' hr' hproj ht' i
      change (R (Fin.succ 0) (Fin.succ 0)) ^ 2 ≤ 2 ^ i.val * (R i.succ i.succ) ^ 2 at h₁
      change energy (HKZ.tailBlock R) i ≤ (2 ^ (i.val + 1) - 1) * (R i.succ i.succ) ^ 2 at h₂
      rw [energy_succ]
      simp only [Fin.val_succ, pow_succ] at h₂ ⊢
      constructor
      · linarith only [head, h₁]
      · linarith only [head, h₁, h₂]

/-- Positive factor of the actual reduced Gram matrix. The final integral
size reduction preserves all diagonal entries of the triangular factor. -/
theorem lll_energy {G : QMat n} (hg : Valid G) :
    ∃ R : Mat n, Positive R ∧ castMatrix (change G (lll G)) = Rᵀ * R ∧
      ∀ i, energy R i ≤ (2 ^ (i.val + 1) - 1) * (R i i) ^ 2 := by
  obtain ⟨N, hu, ht, hout, _⟩ := lll_terminal hg
  have hg' := hg.change hu
  obtain ⟨F, hf, hF⟩ := hg'
  obtain ⟨U, hU, hr⟩ := triangularize hf
  have hrG : castMatrix (change G N) = (U * F)ᵀ * (U * F) := by
    rw [hF, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  obtain ⟨hp, hd, _, _⟩ := sizeReduce_spec hr hrG
  have hout' : lll G = N * sizeReduce (change G N) := by
    simpa only [sizeReduce, FastMatrix.tabulate_eq] using hout
  refine ⟨_, hp, ?_, ?_⟩
  · rw [hout', ReductionSpec.change_mul, GramMatrix.cast_change, hrG, transpose_mul]
    simp only [transpose_mul, Matrix.mul_assoc]
  · intro i
    simp only [energy, hd]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => exact (terminal_energy ⟨F, hf, hF⟩ hr hrG ht i).2

/-- Round to the nearest integer of a prescribed parity in a shifted row. -/
private theorem round_row {a : ℝ} (ha : 0 < a) (s : ℝ) (z : ℤ) :
    ∃ w : ℤ, (w : ZMod 2) = z ∧ (a * (w : ℝ) + s) ^ 2 ≤ a ^ 2 := by
  let q : ℝ := ((z : ℝ) + s / a) / 2
  refine ⟨z - 2 * round q, ?_, ?_⟩
  · have ht : (2 : ZMod 2) = 0 := by decide
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ht, zero_mul, sub_zero]
  · have he : a * ((z - 2 * round q : ℤ) : ℝ) + s = 2 * a * (q - round q) := by
      push_cast
      unfold q
      field_simp
      ring
    rw [he, sq_le_sq, abs_mul, abs_of_pos (show 0 < 2 * a by positivity), abs_of_pos ha]
    calc
      _ ≤ 2 * a * (1 / 2) := mul_le_mul_of_nonneg_left (abs_sub_round q) (by positivity)
      _ = a := by ring

/-- Back substitution in the parity class of a vector supported before `m`.
Coordinates beyond the prefix remain zero. -/
theorem parity_round {R : Mat n} (hr : Positive R) (m : ℕ) (z : Coeff n)
    (hz : ∀ j : Fin n, m ≤ j.val → z j = 0) :
    ∃ w : Coeff n, residue 2 w = residue 2 z ∧
      (∀ j : Fin n, m ≤ j.val → w j = 0) ∧
      ∀ j : Fin n, (point R w j) ^ 2 ≤ if j.val < m then (R j j) ^ 2 else 0 := by
  induction n generalizing m with
  | zero => exact ⟨z, rfl, hz, fun j => Fin.elim0 j⟩
  | succ n ih =>
    cases m with
    | zero =>
      have he : z = 0 := funext fun j => hz j (Nat.zero_le _)
      refine ⟨z, rfl, hz, ?_⟩
      simp [he, point, mulVec, dotProduct]
    | succ m =>
      obtain ⟨v, hv, hv0, hvrow⟩ := ih (HKZ.tailBlock_positive hr) m (z ∘ Fin.succ)
        (fun j hj => hz j.succ (Nat.succ_le_succ hj))
      obtain ⟨w, hw, hwrow⟩ :=
        round_row (hr.diag 0) (∑ j : Fin n, R 0 j.succ * (v j : ℝ)) (z 0)
      refine ⟨Fin.cons (α := fun _ => ℤ) w v, ?_, ?_, ?_⟩
      · funext j
        cases j using Fin.cases with
        | zero => exact hw
        | succ j =>
          simp only [residue, Fin.cons_succ]
          exact congrFun hv j
      · intro j
        cases j using Fin.cases with
        | zero => exact fun h => False.elim (Nat.not_succ_le_zero _ h)
        | succ j =>
          simp only [Fin.val_succ, Nat.succ_le_succ_iff, Fin.cons_succ]
          exact hv0 j
      · intro j
        cases j using Fin.cases with
        | zero =>
          simp only [point, mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            Fin.val_zero, Nat.zero_lt_succ, if_true]
          exact hwrow
        | succ j =>
          have h0 : R j.succ 0 = 0 := hr.upper (Fin.succ_pos j)
          simp only [point, mulVec, dotProduct, Fin.sum_univ_succ, h0, zero_mul, zero_add,
            Fin.cons_succ, Fin.val_succ, Nat.succ_lt_succ_iff]
          exact hvrow j

open DLog.ParityBasis (stage den)

/-- The prefix scales uniformly and remains perpendicular to the padded tail. -/
private theorem stage_length {B : Basis n} (hb : B.det ≠ 0) (m : ℕ)
    (x y : Coeff n) (hx : ∀ j : Fin n, m ≤ j.val → x j = 0)
    (hy : ∀ j : Fin n, j.val < m → y j = 0) :
    lengthSq (stage B m) (x + y) =
      (den B) ^ 2 * lengthSq B x + lengthSq (stage B m) y := by
  let D := stage B m
  have hscale : D *ᵥ x = (den B : ℤ) • (B *ᵥ x) := by
    funext i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < m
    · have he : D i j = (den B : ℤ) * B i j := congrFun (ParityBasis.prefix B hj) i
      rw [he, mul_assoc]
    · simp [hx j (le_of_not_gt hj)]
  have hcross : (D *ᵥ y) ⬝ᵥ (D *ᵥ x) = 0 := by
    have he : (D *ᵥ y) ⬝ᵥ (D *ᵥ x) = y ⬝ᵥ ((Dᵀ * D) *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec y Dᵀ, vecMul_transpose]
    rw [he]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hj : m ≤ j.val
    · by_cases hk : m ≤ k.val
      · simp [hx k hk]
      · have hne : j ≠ k := by intro h; subst k; contradiction
        have ho : (Dᵀ * D) j k = 0 := ParityBasis.orthogonal hb hj hne
        rw [ho, zero_mul, mul_zero]
    · simp [hy j (lt_of_not_ge hj)]
  have hcross' : (D *ᵥ x) ⬝ᵥ (D *ᵥ y) = 0 := by rw [dotProduct_comm, hcross]
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, lengthSq_int, lengthSq_int, lengthSq_int,
    mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross, hcross', hscale,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- A shortest parity representative stays shortest on the prefix when only
its prefix coefficients are varied. The suffix need not itself be small. -/
private theorem prefix_min {B : Basis n} (hb : B.det ≠ 0) (m : ℕ) (z : Coeff n)
    (hmin : ∀ w, residue 2 w = residue 2 z →
      lengthSq (stage B m) z ≤ lengthSq (stage B m) w) :
    let x : Coeff n := fun j => if j.val < m then z j else 0
    ∀ w : Coeff n, residue 2 w = residue 2 x →
      (∀ j : Fin n, m ≤ j.val → w j = 0) → lengthSq B x ≤ lengthSq B w := by
  intro x w hw hw0
  let y : Coeff n := z - x
  have he : x + y = z := add_sub_cancel _ _
  have hx (j : Fin n) (h : m ≤ j.val) : x j = 0 := if_neg (not_lt.mpr h)
  have hy (j : Fin n) (h : j.val < m) : y j = 0 := by simp [y, x, h]
  have hz : residue 2 (w + y) = residue 2 z := by
    rw [← he]
    funext j
    simp only [residue, Pi.add_apply, Int.cast_add]
    exact congrArg (· + (y j : ZMod 2)) (congrFun hw j)
  have h := hmin _ hz
  rw [← he, stage_length hb m x y hx hy, stage_length hb m w y hw0 hy] at h
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right h)
    (Nat.pow_pos (ParityBasis.den_pos B))

open DLog.ParityTransfer (gram reduce)

/-- The triangular factor computes the exact integer squared length. -/
private theorem length_factor {B : Basis n} {R : Mat n}
    (hG : castMatrix (gram B) = Rᵀ * R) (z : Coeff n) :
    (lengthSq B z : ℝ) = squared (point R z) := by
  have hp : VoronoiDescent.point ℝ B z = point (Realization.castMat B) z := by
    funext j
    exact (Int.castRingHom ℝ).map_mulVec B z j
  rw [lengthSq_cast, hp, ← GramShortest.normSq_cast hG,
    GramShortest.normSq_cast (ParityTransfer.gram_cast B)]
  rfl

private theorem last_row {R : Mat n} (hr : Positive R) (i : Fin n) (z : Coeff n)
    (hz : ∀ j : Fin n, i.val + 1 ≤ j.val → z j = 0) :
    (R i i) ^ 2 * (z i : ℝ) ^ 2 ≤ squared (point R z) := by
  have he : point R z i = R i i * (z i : ℝ) := by
    simp only [point, mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with h | h
      · rw [hr.upper h, zero_mul]
      · rw [hz j h, Int.cast_zero, mul_zero]
    · simp
  rw [← mul_pow, ← he, sq, squared, dotProduct]
  exact Finset.single_le_sum (f := fun j => point R z j * point R z j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- The squared coefficient plus one is bounded by the size of the prefix's
parity space. No uniqueness hypothesis is needed for the minimizer. -/
theorem bound_sq (B : Basis n) (hb : B.det ≠ 0) (i : Fin n) (z : Coeff n)
    (hmin : ∀ w, residue 2 w = residue 2 z →
      lengthSq (stage (B * reduce B) (i.val + 1)) z ≤
        lengthSq (stage (B * reduce B) (i.val + 1)) w) :
    (z i).natAbs ^ 2 + 1 ≤ 2 ^ (i.val + 1) := by
  obtain ⟨R, hr, hR, he⟩ := lll_energy (ParityTransfer.gram_valid hb)
  have hG : castMatrix (gram (B * reduce B)) = Rᵀ * R := by
    rw [ParityTransfer.gram_change]
    exact hR
  let x : Coeff n := fun j => if j.val < i.val + 1 then z j else 0
  have hx (j : Fin n) (h : i.val + 1 ≤ j.val) : x j = 0 := if_neg (not_lt.mpr h)
  have hxi : x i = z i := if_pos (Nat.lt_succ_self _)
  obtain ⟨w, hw, hw0, hwrow⟩ := parity_round hr (i.val + 1) x hx
  have hl : squared (point R x) ≤ squared (point R w) := by
    rw [← length_factor hG, ← length_factor hG, Nat.cast_le]
    exact prefix_min (ParityTransfer.reduce_det_ne_zero hb) _ z hmin w hw hw0
  have hu : squared (point R w) ≤ energy R i := by
    rw [squared, dotProduct, energy]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sq]
    simpa only [Nat.lt_succ_iff, Fin.le_def] using hwrow j
  have hs := (last_row hr i x hx).trans (hl.trans (hu.trans (he i)))
  rw [hxi, mul_comm] at hs
  have ht := le_of_mul_le_mul_right hs (sq_pos_of_pos (hr.diag i))
  have hn : ((z i).natAbs : ℝ) ^ 2 + 1 ≤ (2 : ℝ) ^ (i.val + 1) := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    exact le_sub_iff_add_le.mp ht
  exact_mod_cast hn

/-- The coefficient cutoff used by the parity table builder is sufficient. -/
theorem bound (B : Basis n) (hb : B.det ≠ 0) :
    ParityBuild.Bound (stage (B * reduce B)) := by
  intro i z hmin
  apply Nat.le_sqrt.mpr
  have hs := (bound_sq B hb i z hmin).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt)
  rw [← pow_two]
  omega

end DLog.ParityBound
