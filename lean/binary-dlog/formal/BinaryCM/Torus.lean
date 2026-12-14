import BinaryCM.TorusCurve
import BinaryCM.Addition

/-!
# The Weierstrass homomorphism

The derivative of the chord formula gives the ordinate of the sum.
An auxiliary parameter outside three fibres reduces arbitrary sums,
including tangent and vertical chords, to chords of distinct abscissae.
-/

noncomputable section

namespace BinaryCM

open Filter WeierstrassCurve
open scoped Topology

variable (L : PeriodPair) {z w : ℂ}

private lemma sum_regular (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hne : x L z ≠ x L w) : z + w ∉ L.lattice :=
  fun h ↦ hne ((x_eq_iff L hz hw).mpr (.inr h))

/-- The ordinate of the sum is the negative of the ordinate on the chord. -/
lemma y_add (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hne : x L z ≠ x L w) :
    y L (z + w) =
      (y L z - y L w) / (x L z - x L w) * (x L z - x L (z + w)) - y L z := by
  have hx := hasDerivAt_x L hz
  have hsum := (hasDerivAt_x L (sum_regular L hz hw hne)).comp_add_const z w
  have hs := hasDerivAt_slope L hz hw hne
  have he : (fun u ↦ x L (u + w)) =ᶠ[𝓝 z]
      fun u ↦ ((y L u - y L w) / (x L u - x L w)) ^ 2 - x L u - x L w := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
      hx.continuousAt.eventually_ne hne] with u hu hu'
    exact x_add L hu hw hu'
  have hd := hsum.unique ((((hs.pow 2).sub hx).sub_const (x L w)).congr_of_eventuallyEq he)
  norm_num at hd
  linear_combination hd / 2

private def torusPoint (z : ℂ) : (short L).toAffine.Point := by
  classical
  exact if hz : z ∈ L.lattice then 0 else .some _ _ (short_nonsingular L hz)

private lemma torusPoint_zero (hz : z ∈ L.lattice) : torusPoint L z = 0 := by
  simp [torusPoint, hz]

private lemma torusPoint_some (hz : z ∉ L.lattice) :
    torusPoint L z = .some _ _ (short_nonsingular L hz) := by
  simp [torusPoint, hz]

private lemma torusPoint_add_period (z : ℂ) (hw : w ∈ L.lattice) :
    torusPoint L (z + w) = torusPoint L z := by
  by_cases hz : z ∈ L.lattice
  · rw [torusPoint_zero L (add_mem hz hw), torusPoint_zero L hz]
  have hzw := (L.lattice.add_mem_iff_left hw).not.mpr hz
  rw [torusPoint_some L hzw, torusPoint_some L hz, Affine.Point.some.injEq]
  have h : z + w - z ∈ L.lattice := by simpa using hw
  exact ⟨x_eq_of_sub_mem_lattice L h, y_eq_of_sub_mem_lattice L h⟩

private lemma torusPoint_add_ne (hne : x L z ≠ x L w) :
    torusPoint L (z + w) = torusPoint L z + torusPoint L w := by
  by_cases hw : w ∈ L.lattice
  · rw [torusPoint_add_period L z hw, torusPoint_zero L hw, add_zero]
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z w, torusPoint_add_period L w hz, torusPoint_zero L hz, zero_add]
  rw [torusPoint_some L (sum_regular L hz hw hne), torusPoint_some L hz,
    torusPoint_some L hw, Affine.Point.add_of_X_ne hne, Affine.Point.some.injEq]
  simp only [Affine.slope_of_X_ne hne, Affine.addY, Affine.negAddY, Affine.negY, Affine.addX,
    short, toAffine, zero_mul, sub_zero, add_zero]
  constructor
  · exact x_add L hz hw hne
  · rw [y_add L hz hw hne, x_add L hz hw hne]
    ring

private lemma torusPoint_add (z w : ℂ) :
    torusPoint L (z + w) = torusPoint L z + torusPoint L w := by
  by_cases hw : w ∈ L.lattice
  · rw [torusPoint_add_period L z hw, torusPoint_zero L hw, add_zero]
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z w, torusPoint_add_period L w hz, torusPoint_zero L hz, zero_add]
  obtain ⟨_, ⟨u, hu, rfl⟩, hu'⟩ := (infinite_image_x L).exists_notMem_finset
    {x L w, x L (z + w), x L (z - w)}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'
  have hwu := sum_regular L hw hu (Ne.symm hu'.1)
  have hne : x L z ≠ x L (w + u) := by
    intro he
    rcases (x_eq_iff L hz hwu).mp he with h | h
    · rw [← sub_sub] at h
      exact hu'.2.2 (x_eq_of_sub_mem_lattice L h).symm
    · rw [← add_assoc, ← sub_neg_eq_add] at h
      apply hu'.2.1
      simpa [x] using (x_eq_of_sub_mem_lattice L h).symm
  apply add_right_cancel (b := torusPoint L u)
  rw [← torusPoint_add_ne L (Ne.symm hu'.2.1), add_assoc, add_assoc,
    ← torusPoint_add_ne L (Ne.symm hu'.1), torusPoint_add_ne L hne]

/-- The Weierstrass parametrisation, taking periods to the point at infinity. -/
def torus : ℂ →+ (short L).toAffine.Point where
  toFun := torusPoint L
  map_zero' := torusPoint_zero L (zero_mem _)
  map_add' := torusPoint_add L

lemma torus_eq_some (hz : z ∉ L.lattice) :
    torus L z = .some _ _ (short_nonsingular L hz) :=
  torusPoint_some L hz

lemma torus_eq_zero_iff (z : ℂ) : torus L z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun he ↦ ?_, torusPoint_zero L⟩
  by_contra hz
  rw [torus_eq_some L hz] at he
  exact Affine.Point.some_ne_zero _ he

lemma torus_ker : (torus L).ker = L.lattice.toAddSubgroup := by
  ext z
  exact torus_eq_zero_iff L z

lemma torus_eq_iff (z w : ℂ) : torus L z = torus L w ↔ z - w ∈ L.lattice := by
  rw [← sub_eq_zero, ← map_sub, torus_eq_zero_iff]

end BinaryCM
