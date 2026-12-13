import DLog.SquarePower

/-!
# Stored entries and dot-product accumulators in the adaptive square call

The bounds refer to the actual parity list and nearest-point source table.
They hold at every layer up to the selected stopping depth.
-/

namespace DLog.SquareStorage

open Matrix
open SquareBits (Query query)
open AdaptiveBits (actual)
open PairRows (Height)
open DuplicationTable (Site Matches Bounds Fits PairFits bits depth Entry)
open RationalGeometry (castMatrix)
open VoronoiDescent (Coeff)

variable {d p b u J t x : ℕ}

/-- Sources in the original column order, including all tied minimizers. -/
def source (q : Query d) :=
  DuplicationTable.data q.B q.c q.ν (ClosestShell.table q.B q.c (ParityTable.prepare q.B))

def stored (q : Query d) (k : ℕ) (y : Site d) :=
  let s := actual q
  DuplicationTable.read (DuplicationTable.layer (source q) s.p s.u s.J k) y

def accum (q : Query d) (k j : ℕ) (y : Site d) :=
  let s := actual q
  DuplicationTable.totals (source q) s.p j (DuplicationTable.layer (source q) s.p s.u s.J k) y

/-- The common denominator and numerator bound imply a bound on the
normalized rational in the entry-height convention. -/
theorem fits_height {a : ℚ} (ha : Fits p b a) : Height a (2 * p + b) := by
  obtain ⟨z, rfl, hz⟩ := ha
  have hd : Height ((2 : ℚ)^p) p := by
    have h : Height ((2 ^ p : ℕ) : ℚ) p := by
      simp [Height, Nat.one_le_two_pow]
    simpa using h
  exact ((Height.int hz).div hd).mono (by omega)

theorem parameters {q : Query d} (hf : q.B.det ≠ 0) :
    ∃ E : DuplicationTable.Exact d, Matches (source q) E ∧
      Bounds (source q) E (bits d (actual q).u (actual q).J q.p) (actual q).u (actual q).J := by
  dsimp only [source, actual, AdaptiveBits.schedule, AdaptiveBits.selected]
  have hr : (castMatrix q.B).det ≠ 0 := by
    rw [← RationalGeometry.cast_det]
    exact Rat.cast_ne_zero.mpr hf
  have hl := ParityTable.prepare_correct hf q.c
  obtain ⟨δ, hm, he⟩ := DuplicationTable.data_spec hr (ClosestShell.table_eq hr hl) q.ν
  refine ⟨_, hm, ?_⟩
  exact DuplicationTable.bounds_of_gap hm he
    (AdaptiveTheta.radius_pos q.B q.c (ParityTable.prepare q.B))
    (AdaptiveTheta.uniform hf (δ := δ) hm) (AdaptiveTheta.separation hf hl (δ := δ) hm)
    (DuplicationTable.depth_spec d (AdaptiveTheta.radius q.B q.c (ParityTable.prepare q.B))
      (AdaptiveTheta.mass q.B q.c) q.p).1

theorem stored_fits {q : Query d} (hf : q.B.det ≠ 0) {k : ℕ} (hk : k ≤ (actual q).J)
    (y : Site d) :
    let s := actual q
    let e := stored q k y
    Fits s.p (s.u + 1) e.mass ∧ PairFits s.p (s.u + 1) e.z ∧
      Fits s.p (d + 2 * (s.u + 1) + 1) e.raw := by
  obtain ⟨_, hm, hb⟩ := parameters hf
  dsimp only [actual, AdaptiveBits.schedule, AdaptiveBits.selected] at hb hk
  dsimp only [stored, actual, AdaptiveBits.schedule, AdaptiveBits.selected]
  exact DuplicationTable.layer_numerators hm hb hk y

theorem accum_fits {q : Query d} (hf : q.B.det ≠ 0) {k : ℕ} (hk : k ≤ (actual q).J)
    (j : ℕ) (y : Site d) :
    let s := actual q
    let a := accum q k j y
    Fits (3 * s.p) (d + 2 * (s.u + 1)) a.1 ∧
      PairFits (3 * s.p) (d + 2 * (s.u + 1)) a.2 := by
  obtain ⟨_, hm, hb⟩ := parameters hf
  dsimp only [actual, AdaptiveBits.schedule, AdaptiveBits.selected] at hb hk
  dsimp only [accum, actual, AdaptiveBits.schedule, AdaptiveBits.selected]
  exact DuplicationTable.totals_numerators hm hb hk j y

/-- Bound every normalized rational stored by a table step and both
accumulators before the root and quotient are taken. -/
structure LayerBounds (q : Query d) (k j : ℕ) (y : Site d) (H : ℕ) : Prop where
  raw : Height (stored q k y).raw H
  mass : Height (stored q k y).mass H
  re : Height (stored q k y).z.1 H
  im : Height (stored q k y).z.2 H
  sumMass : Height (accum q k j y).1 H
  sumRe : Height (accum q k j y).2.1 H
  sumIm : Height (accum q k j y).2.2 H

theorem layer_bounds {q : Query d} (hf : q.B.det ≠ 0) {k : ℕ} (hk : k ≤ (actual q).J)
    (j : ℕ) (y : Site d) :
    let s := actual q
    LayerBounds q k j y (6 * s.p + d + 2 * s.u + 3) := by
  obtain ⟨hm, ⟨hr, hi⟩, hx⟩ := stored_fits hf hk y
  obtain ⟨ha, ha₁, ha₂⟩ := accum_fits hf hk j y
  intro s
  exact ⟨(fits_height hx).mono (by unfold s; omega),
    (fits_height hm).mono (by unfold s; omega), (fits_height hr).mono (by unfold s; omega),
    (fits_height hi).mono (by unfold s; omega), (fits_height ha).mono (by unfold s; omega),
    (fits_height ha₁).mono (by unfold s; omega), (fits_height ha₂).mono (by unfold s; omega)⟩

theorem LayerBounds.mono {q : Query d} {k j H H' : ℕ} {y : Site d}
    (h : LayerBounds q k j y H) (he : H ≤ H') : LayerBounds q k j y H' :=
  ⟨h.raw.mono he, h.mass.mono he, h.re.mono he, h.im.mono he,
    h.sumMass.mono he, h.sumRe.mono he, h.sumIm.mono he⟩

section Uniform

variable {ι : Type} [Fintype ι] {F : Matrix ι (Fin d) ℚ} {a ξ : ι → ℚ}

/-- A common exponent controls all layers of the actual adaptive call. -/
theorem uniform (h : SquarePower.Uniform F a ξ t x) (hx : 9 ≤ x) (hd : d ≤ x)
    {k : ℕ} (hk : k ≤ (actual (query F a ξ t)).J) (j : ℕ) (y : Site d) :
    LayerBounds (query F a ξ t) k j y (x ^ 93) := by
  have h₁ := h.working
  have h₂ := h.mass.trans (Nat.pow_le_pow_right (by omega : 0 < x) (by decide : 39 ≤ 91))
  have h₃ : x ≤ x^91 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < x) (by decide : 1 ≤ 91)
  have he : 12 ≤ x^2 := le_trans (by decide : 12 ≤ 9^2) (Nat.pow_le_pow_left hx _)
  refine (layer_bounds h.det hk j y).mono ?_
  rw [show 93 = 2 + 91 by decide, pow_add]
  exact le_trans (by omega) (Nat.mul_le_mul_right (x^91) he)

/-- The number of weighted pairs over the selected number of levels. -/
theorem edges_le (h : SquarePower.Uniform F a ξ t x) :
    Fintype.card (DuplicationTable.Edge d (actual (query F a ξ t)).J) ≤
      x^47 * 2^(2*d+1) := by
  rw [DuplicationTable.edge_count]
  exact Nat.mul_le_mul_right _ h.depth

end Uniform

end DLog.SquareStorage
