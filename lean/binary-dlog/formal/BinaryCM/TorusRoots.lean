import BinaryCM.TorusDefs

/-! Three distinct nonzero half-periods give three distinct roots of the short cubic. -/

noncomputable section

namespace BinaryCM

private lemma short_discr_of_roots {a b r s t : ℂ}
    (hr : r ^ 3 + a * r + b = 0) (hs : s ^ 3 + a * s + b = 0)
    (ht : t ^ 3 + a * t + b = 0) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  have ha : a = -(r ^ 2 + r * s + s ^ 2) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hrs)
    linear_combination hr - hs
  have hb : b = r * s * (r + s) := by
    linear_combination hr - r * ha
  have ht' : t = -(r + s) := by
    apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hrt) (sub_ne_zero.mpr hst))
    linear_combination ht - t * ha - hb
  have h : 4 * a ^ 3 + 27 * b ^ 2 = -((r - s) * (r - t) * (s - t)) ^ 2 := by
    rw [ha, hb, ht']
    ring
  rw [h]
  exact neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hrs) (sub_ne_zero.mpr hrt)) (sub_ne_zero.mpr hst)))

variable (L : PeriodPair)

lemma third_half_notMem : L.ω₁ / 2 + L.ω₂ / 2 ∉ L.lattice := by
  simpa [inv_mul_eq_div] using
    (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by norm_num)

/-- The separation of parameter pairs by the two affine coordinates implies smoothness. -/
theorem short_isElliptic_of_xy
    (hxy : ∀ {z w : ℂ}, z ∉ L.lattice → w ∉ L.lattice →
      x L z = x L w → y L z = y L w → z - w ∈ L.lattice) :
    (short L).IsElliptic := by
  let z := L.ω₁ / 2
  let w := L.ω₂ / 2
  have hz : z ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hw : w ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hzw : z + w ∉ L.lattice := third_half_notMem L
  have hz2 : 2 * z ∈ L.lattice := by
    rw [show 2 * z = L.ω₁ by unfold z; ring]
    exact L.ω₁_mem_lattice
  have hw2 : 2 * w ∈ L.lattice := by
    rw [show 2 * w = L.ω₂ by unfold w; ring]
    exact L.ω₂_mem_lattice
  have hzw2 : 2 * (z + w) ∈ L.lattice := by
    rw [mul_add]
    exact add_mem hz2 hw2
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [short_Δ]
  refine mul_ne_zero (by norm_num) (short_discr_of_roots (half_root L hz hz2)
    (half_root L hw hw2) (half_root L hzw hzw2) ?_ ?_ ?_)
  · intro h
    have hm := hxy hz hw h ((half_y_zero L hz2).trans (half_y_zero L hw2).symm)
    apply hzw
    rw [show z + w = z - w + 2 * w by ring]
    exact add_mem hm hw2
  · intro h
    have hm := hxy hz hzw h ((half_y_zero L hz2).trans (half_y_zero L hzw2).symm)
    rw [show z - (z + w) = -w by ring, neg_mem_iff] at hm
    exact hw hm
  · intro h
    have hm := hxy hw hzw h ((half_y_zero L hw2).trans (half_y_zero L hzw2).symm)
    rw [show w - (z + w) = -z by ring, neg_mem_iff] at hm
    exact hz hm

end BinaryCM
