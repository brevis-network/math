import DLog.ParityTable
import DLog.SquareSeries
import DLog.AdaptiveMass
import DLog.AdaptiveSchedule
import DLog.AdaptiveGap

/-!
# Using geometric bounds for the duplication schedule

A common denominator can badly overestimate the reciprocal gap between
squared lengths. Use the actual candidates at each parity, and the width
of the inverse image for the rest. The remaining bound on the mass of
the untranslated lattice uses the same rational left inverse as before.
-/

namespace DLog.AdaptiveTheta

open Matrix Real
open RationalGeometry (QMat QV castMatrix castVec)
open Triangular (Z point)
open DuplicationTable (Data Exact Matches Site)
open VoronoiDescent (Coeff Covers)
open SquareSeries (height)

variable {d : ℕ} {F : QMat d} {c : QV d} {L : List (Coeff d)}

def bits (F : QMat d) : ℕ := d + height F 0

theorem unshifted (hf : F.det ≠ 0) :
    (∑' z : Z d, exp (-π * (point (castMatrix F) z ⬝ᵥ point (castMatrix F) z))) ≤
      (2 : ℝ) ^ height F 0 := by
  have hi := mulVec_injective_of_det_ne_zero hf
  have hm := SquareSeries.mass hi 0
  have he (z : Z d) : (PairReference.energy F 0 z : ℝ) =
      point (castMatrix F) z ⬝ᵥ point (castMatrix F) z := by
    simp only [PairReference.energy, PairReference.position, add_zero,
      RationalGeometry.cast_dot, RationalGeometry.cast_mulVec, RationalGeometry.cast_int, point]
  have hw (z : Z d) : exp (-π * (point (castMatrix F) z ⬝ᵥ point (castMatrix F) z)) ≤
      PairReference.majorant F 0 z := by
    rw [← he z, PairReference.majorant, Real.exp_le_exp]
    have hz : 0 ≤ (PairReference.energy F 0 z : ℝ) :=
      Rat.cast_nonneg.mpr (PairReference.energy_nonneg ..)
    linarith only [mul_nonneg pi_pos.le hz]
  have hs := hm.1.of_nonneg_of_le (fun _ => (exp_pos _).le) hw
  exact (hs.tsum_le_tsum hw hm.1).trans hm.2

open DLog.DuplicationTail (denominator Cleared)
open DLog.DuplicationTable (massBits lookup Sources)
open DLog.Duplication (Minima distSq IsMinimum)

/-- Take the better of the uniform denominator bound and the geometric one. -/
def mass (F : QMat d) (c : QV d) := min (bits F) (massBits d (denominator F c))

def fromSources (F : QMat d) (c ξ : QV d) (S : Sources d) : Data d :=
  ⟨fun x => (lookup S x).2, fun x => (lookup S x).1,
    fun x v => ξ ⬝ᵥ DuplicationTable.rationalPoint F c x v⟩

noncomputable def frame (F : QMat d) (c ξ : QV d) (δ : Minima d) : Exact d :=
  ⟨castMatrix F, castVec c, castVec ξ, δ⟩

variable {ξ : QV d} {δ : Minima d} {I : Data d}

theorem cleared (F : QMat d) (c ξ : QV d) (δ : Minima d) (x : Site d) :
    Cleared (castMatrix F) ((frame F c ξ δ).shift x.1) (denominator F c) := by
  have hc := DuplicationTail.cleared_denominator F c
  rcases x with ⟨s,a⟩
  fin_cases s
  · exact hc.zero
  · exact hc

theorem uniform (hf : F.det ≠ 0) (h : Matches I (frame F c ξ δ)) (j : ℕ) (x : Site d) :
    (frame F c ξ δ).mass j x ≤ 2 ^ mass F c := by
  have ht : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  unfold mass
  rcases le_total (bits F) (massBits d (denominator F c)) with hle|hle
  · rw [min_eq_left hle, bits, pow_add]
    exact (AdaptiveMass.mass_le (δ := δ) h.nonsingular (h.minimum x) ht).trans
      (mul_le_mul_of_nonneg_left (unshifted hf) (by positivity))
  · rw [min_eq_right hle]
    exact (DuplicationTail.M_le (δ := δ) h.nonsingular
      (cleared F c ξ δ x) (h.minimum x) ht).trans (DuplicationTable.massBits_bound d _).le

def radius (F : QMat d) (c : QV d) (L : List (Coeff d)) :=
  min (AdaptiveGap.scale F c L) (denominator F c)

theorem radius_pos (F : QMat d) (c : QV d) (L : List (Coeff d)) : 0 < radius F c L :=
  lt_min (AdaptiveGap.scale_pos ..) (DuplicationTail.cleared_denominator F c).pos

/-- The updated schedule never requires more duplications or guard bits. -/
theorem comparison (F : QMat d) (c : QV d) (L : List (Coeff d)) (t : ℕ) :
    let Q := denominator F c
    let j := DuplicationTable.depth d (radius F c L) (mass F c) t
    let j₀ := DuplicationTable.depth d Q (massBits d Q) t
    j ≤ j₀ ∧ DuplicationTable.bits d (mass F c) j t ≤
      DuplicationTable.bits d (massBits d Q) j₀ t :=
  ⟨DuplicationTable.depth_mono (min_le_right _ _) (min_le_right _ _) d t,
    DuplicationTable.scheduled_bits_mono (min_le_right _ _) (min_le_right _ _) d t⟩

/-- Generate the moments and the tie lists from a single pass of nearest-point queries. -/
def evaluate (F : QMat d) (c ξ : QV d) (L : List (Coeff d)) (t : ℕ) : ℚ × ℚ :=
  let P := AdaptiveGap.prepare F c L
  DuplicationTable.adaptiveSolve (fromSources F c ξ P.sources)
    (min P.scale (denominator F c)) (mass F c) t

theorem evaluate_eq (F : QMat d) (c ξ : QV d) (L : List (Coeff d)) (t : ℕ) :
    evaluate F c ξ L t =
      DuplicationTable.adaptiveSolve (DuplicationTable.data F c ξ (ClosestShell.table F c L))
        (radius F c L) (mass F c) t := by
  simp only [evaluate, AdaptiveGap.sources_eq]
  rfl

theorem separation (hf : F.det ≠ 0) (hl : Covers (ClosestShell.basis F c) L)
    (h : Matches I (frame F c ξ δ)) (x : Site d) (z : Z d)
    (hz : δ ((frame F c ξ δ).shift x.1) x.2 <
      distSq (castMatrix F) ((frame F c ξ δ).shift x.1) x.2 z) :
    1 / (radius F c L : ℝ)^2 ≤ distSq (castMatrix F) ((frame F c ξ δ).shift x.1) x.2 z -
      δ ((frame F c ξ δ).shift x.1) x.2 := by
  unfold radius
  rcases le_total (AdaptiveGap.scale F c L) (denominator F c) with hle|hle
  · rw [min_eq_left hle]
    exact AdaptiveGap.gap hf hl x (h.minimum x) z hz
  · rw [min_eq_right hle]
    apply (cleared F c ξ δ x).gap h.nonsingular (h.minimum x)
    exact fun hmem => hz.ne' (DuplicationTail.mem_nearest.mp hmem)

theorem evaluate_error (hf : F.det ≠ 0) (hl : Covers (ClosestShell.basis F c) L)
    (ξ : QV d) (t : ℕ) :
    ‖Poisson.theta (castMatrix F) (castVec c) (castVec ξ) -
      RationalInput.value (evaluate F c ξ L t)‖ < Precision.eps t := by
  have hr : (castMatrix F).det ≠ 0 := by
    rw [← RationalGeometry.cast_det]
    exact Rat.cast_ne_zero.mpr hf
  obtain ⟨δ, hm, he⟩ :=
    DuplicationTable.data_spec hr (ClosestShell.table_eq hr hl) ξ
  rw [evaluate_eq]
  exact DuplicationTable.adaptiveSolve_error hm he (radius_pos F c L)
    (uniform hf (δ := δ) hm) (separation hf hl (δ := δ) hm) t

def theta : BallTheta.Oracle := fun _ F c ξ t =>
  evaluate F c ξ (ParityTable.prepare F) t

theorem theta_correct : BallTheta.Correct theta := by
  intro d F hf c ξ t
  rw [norm_sub_rev]
  exact (evaluate_error hf (ParityTable.prepare_correct hf c) ξ t).le

end DLog.AdaptiveTheta
