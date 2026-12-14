import BinaryCM.Cycle

/-! Integrality of the invariants in a finite family with two distinct edge parameters. -/

namespace BinaryCM

variable {j k l u v : ℂ} {R : ValuationSubring ℂ}

/-- A parameter outside the valuation ring leads to a strictly smaller bad neighbour. -/
private theorem Edge.descend (h : Edge j k u) (hu : u ∉ R) :
    k ∉ R ∧ R.valuation k < R.valuation j := by
  have hu' : 1 < R.valuation u :=
    lt_of_not_ge fun hle => hu (R.mem_of_valuation_le_one u hle)
  have h16 : R.valuation 16 < R.valuation u :=
    lt_of_le_of_lt ((R.valuation_le_one_iff _).mpr (ofNat_mem R 16)) hu'
  have h256 : R.valuation 256 < R.valuation u :=
    lt_of_le_of_lt ((R.valuation_le_one_iff _).mpr (ofNat_mem R 256)) hu'
  have hu0 := (R.valuation.ne_zero_iff).mpr h.1
  have hj : R.valuation j = R.valuation u ^ 2 := by
    apply mul_right_cancel₀ hu0
    rw [← map_mul, h.2.1, map_pow, R.valuation.map_add_eq_of_lt_left h16, ← pow_succ]
  have hk : R.valuation k = R.valuation u := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hu0)
    rw [← map_pow, ← map_mul, h.2.2, map_pow, R.valuation.map_add_eq_of_lt_left h256,
      map_pow, ← pow_succ']
  rw [← R.valuation_le_one_iff, hk, hj]
  exact ⟨hu'.not_ge, lt_self_pow₀ hu' (by decide)⟩

/-- Dividing the difference of the cubics by the difference of the parameters
expresses the invariant as an integral polynomial in the parameters. -/
private theorem Edge.mem_of_distinct (h : Edge j k u) (h' : Edge j l v) (hne : u ≠ v)
    (hu : u ∈ R) (hv : v ∈ R) : j ∈ R := by
  have heq : j = (u + 16) ^ 2 + (u + 16) * (v + 16) + (v + 16) ^ 2 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [mul_sub, h.2.1, h'.2.1]
    ring
  have hu' := add_mem hu (ofNat_mem R 16)
  have hv' := add_mem hv (ofNat_mem R 16)
  rw [heq]
  exact add_mem (add_mem (pow_mem hu' 2) (mul_mem hu' hv')) (pow_mem hv' 2)

/-- The finite-neighbour argument works in every residue characteristic. -/
theorem Closed.mem_valuationSubring (h : Closed j) (R : ValuationSubring ℂ) : j ∈ R := by
  obtain ⟨s, hs, hj, hn⟩ := h
  by_contra hj'
  let bad := {z ∈ s | z ∉ R}
  have hfin : bad.Finite := hs.subset fun _ hz => hz.1
  obtain ⟨i, ⟨hi, hi'⟩, hmin⟩ :=
    Set.exists_min_image bad R.valuation hfin ⟨j, hj, hj'⟩
  have hparam : ∀ {k u : ℂ}, k ∈ s → Edge i k u → u ∈ R := by
    intro k u hk he
    by_contra hu
    obtain ⟨hk', hlt⟩ := he.descend hu
    exact hlt.not_ge (hmin k ⟨hk, hk'⟩)
  rcases hn i hi with rfl | rfl | ⟨k, hk, l, hl, u, v, hu, hv, hne⟩
  · exact hi' R.zero_mem
  · exact hi' (ofNat_mem R 1728)
  · exact hi' (hu.mem_of_distinct hv hne (hparam hk hu) (hparam hl hv))

theorem Closed.integral {j : ℂ} (h : Closed j) (R : ValuationSubring ℂ)
    [CharP (IsLocalRing.ResidueField R) 2] : j ∈ R :=
  h.mem_valuationSubring R

end BinaryCM
