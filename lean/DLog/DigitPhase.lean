import DLog.Pipeline
import DLog.WindowTheta

/-!
# The natural digit boxes as integer lattice boxes

This module uses the same least-significant-first indexing as the integer
lift. The real phase of the lattice calculation is evaluated on the joined
pair of digit vectors. No choice of integer representatives is left open.
-/

namespace DLog.DigitPhase

open Finset Matrix DLog.DigitBoxes DLog.FiniteField DLog.Auxiliary

variable {d p B U V : ℕ}

abbrev Pair (d : ℕ) := (Fin d → ℕ) × (Fin d → ℕ)

def join (x : Pair d) : Fin (d+d) → ℤ :=
  Fin.append (fun a => (x.1 a : ℤ)) (fun a => (x.2 a : ℤ))

def split (x : Fin (d+d) → ℤ) : Pair d :=
  (fun a => (x (Fin.castAdd d a)).toNat, fun a => (x (Fin.natAdd d a)).toNat)

theorem split_join (x : Pair d) : split (join x) = x := by
  apply Prod.ext <;> funext i
  · simp only [split, join, Fin.append_left, Int.toNat_natCast]
  · simp only [split, join, Fin.append_right, Int.toNat_natCast]

theorem join_injective : Function.Injective (join (d := d)) :=
  Function.LeftInverse.injective split_join

def start (B U : ℕ) (k a : Fin d) : ℤ :=
  if k < a then digit B U a else 0

def corner (B U V : ℕ) (k : Fin d × Fin d) : Fin (d+d) → ℤ :=
  Fin.append (start B U k.1) (start B V k.2)

/-- Read the side length directly from the pivot digit without allocating an interval. -/
def sideLength (B U : ℕ) (k a : Fin d) : ℕ :=
  if a < k then B else if a = k then digit B U a else 1

theorem sideLength_eq (B U : ℕ) (k a : Fin d) :
    sideLength B U k a = (side B U k a).card := by
  unfold sideLength side
  split_ifs <;> simp

def lengths (B U V : ℕ) (k : Fin d × Fin d) : Fin (d+d) → ℕ :=
  Fin.append (sideLength B U k.1) (sideLength B V k.2)

theorem side_iff (B U : ℕ) (k a : Fin d) (z : ℤ) :
    z ∈ Boundary.interval (start B U k a) (side B U k a).card ↔
    0 ≤ z ∧ z.toNat ∈ side B U k a := by
  rcases lt_trichotomy a k with h | h | h
  · simp [Boundary.interval, start, side, h, h.not_gt]
    omega
  · subst a
    simp [Boundary.interval, start, side]
    omega
  · simp [Boundary.interval, start, side, h, h.not_gt, h.ne']
    omega

noncomputable def sides (B U V : ℕ) (k : Fin d × Fin d) (i : Fin (d + d)) :=
  Boundary.interval (corner B U V k i) (lengths B U V k i)

theorem joined_box (B U V : ℕ) (k : Fin d × Fin d) :
    (pairBox B U V k).image join = Fintype.piFinset (sides B U V k) := by
  ext z
  rw [mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨v, hv, rfl⟩ i
    have hx := Fintype.mem_piFinset.mp (mem_product.mp hv).1
    have hy := Fintype.mem_piFinset.mp (mem_product.mp hv).2
    induction i using Fin.addCases with
    | left i => simpa [sides, corner, lengths, sideLength_eq, join, side_iff] using hx i
    | right i =>
      simp only [sides, corner, lengths, sideLength_eq, join, Fin.append_right, side_iff]
      exact ⟨Int.natCast_nonneg _, by simpa using hy i⟩
  · intro h
    have hx (i : Fin d) : 0 ≤ z (Fin.castAdd d i) ∧
        (split z).1 i ∈ side B U k.1 i := by
      simpa [split, sides, corner, lengths, sideLength_eq, side_iff] using h (Fin.castAdd d i)
    have hy (i : Fin d) : 0 ≤ z (Fin.natAdd d i) ∧
        (split z).2 i ∈ side B V k.2 i := by
      simpa only [split, sides, corner, lengths, sideLength_eq, Fin.append_right, side_iff] using
        h (Fin.natAdd d i)
    refine ⟨split z, mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => (hx i).2,
      Fintype.mem_piFinset.mpr fun i => (hy i).2⟩, ?_⟩
    funext i
    induction i using Fin.addCases with
    | left i => simp only [join, split, Fin.append_left, Int.toNat_of_nonneg (hx i).1]
    | right i => simp only [join, split, Fin.append_right, Int.toNat_of_nonneg (hy i).1]

theorem volume (B U V : ℕ) (k : Fin d × Fin d) :
    ∏ i, lengths B U V k i = (pairBox B U V k).card := by
  have h := congrArg Finset.card (joined_box B U V k)
  rw [card_image_of_injective _ join_injective, Fintype.card_piFinset] at h
  simpa only [sides, Boundary.card_interval] using h.symm

theorem length_bounds (hB : 0 < B) {k : Fin d × Fin d} (hk : k ∈ activePairs d B U V)
    (i : Fin (d+d)) : 0 < lengths B U V k i ∧ lengths B U V k i ≤ B := by
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨l, u, h, hu, he⟩ := (activePairs_side_intervals hB hk i).1
    simp only [lengths, Fin.append_left, sideLength_eq, he, Nat.card_Ico]
    omega
  | right i =>
    obtain ⟨l, u, h, hu, he⟩ := (activePairs_side_intervals hB hk i).2
    simp only [lengths, Fin.append_right, sideLength_eq, he, Nat.card_Ico]
    omega

noncomputable section

def realA (g : (ZMod p)ˣ) (d r t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (reducedA g d (radix p d) (generator r) t i j : ℝ)

def realC (h : (ZMod p)ˣ) (d r t : ℕ) : Fin d → ℝ :=
  fun i => (reducedC h d (radix p d) (generator r) t i : ℝ)

def phase (g h : (ZMod p)ˣ) (d r t : ℕ) :=
  WindowTheta.phase (realA g d r t) (realC h d r t)

theorem phase_join (g h : (ZMod p)ˣ) (r t : ℕ) (x : Pair d) :
    phase g h d r t (join x) = Complex.exp (2 * Real.pi * Complex.I *
      (rationalPhase g h d (radix p d) (generator r) t (extend x.1) (extend x.2) : ℂ)) := by
  rw [phase, join, WindowTheta.phase_append]
  simp [Poisson.e, rationalPhase, realA, realC, dotProduct, mulVec]

theorem rationalBox_eq (g h : (ZMod p)ˣ) (U r : ℕ) (k : Fin d × Fin d) (t : ℕ) :
    Pipeline.rationalBox g h U r k t =
      ∑ x ∈ Fintype.piFinset (sides (radix p d) U (p-1) k), phase g h d r t x := by
  rw [← joined_box, sum_image join_injective.injOn]
  exact sum_congr rfl fun x _ => (phase_join g h r t x).symm

end
end DLog.DigitPhase
