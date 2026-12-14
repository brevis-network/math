import BinaryCM.Cycle
import BinaryCM.Coeff

/-! The local degree-two formula for the j-invariant and the finite cycle it gives. -/

noncomputable section

namespace BinaryCM

variable {L M : PeriodPair} {μ h k : ℂ}

/-- Parameter of the quotient by a half-period with x-coordinate `h`. -/
private def edgeParam (L : PeriodPair) (h : ℂ) : ℂ :=
  -16 * (3 * h ^ 2 + 4 * A L) / (3 * h ^ 2 + A L)

/-- The two cubic equations for the edge follow from the two factorizations
of the discriminants through the chosen root and its derivative. -/
private lemma edge_of_coeff
    (hΔ : 4 * A L ^ 3 + 27 * B L ^ 2 ≠ 0)
    (hr : h ^ 3 + A L * h + B L = 0)
    (ha : A M = A L - 5 * (3 * h ^ 2 + A L))
    (hb : B M = B L - 7 * h * (3 * h ^ 2 + A L)) :
    Edge (sj L) (sj M) (edgeParam L h) := by
  have hB : B L = -(h ^ 3 + A L * h) := by linear_combination hr
  have hd : 4 * A L ^ 3 + 27 * B L ^ 2 =
      (3 * h ^ 2 + A L) ^ 2 * (3 * h ^ 2 + 4 * A L) := by
    rw [hB]
    ring
  have hd' : 4 * A M ^ 3 + 27 * B M ^ 2 =
      -16 * (3 * h ^ 2 + A L) * (3 * h ^ 2 + 4 * A L) ^ 2 := by
    rw [ha, hb, hB]
    ring
  rw [hd, sq (3 * h ^ 2 + A L)] at hΔ
  have hd₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hΔ)
  have hd₂ := right_ne_zero_of_mul hΔ
  unfold Edge sj edgeParam
  rw [hd, hd', ha]
  refine ⟨div_ne_zero (mul_ne_zero (by norm_num) hd₂) hd₁, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- Equal parameters at distinct roots force either a vanishing linear
coefficient or a pair of opposite roots, hence an exceptional j-invariant. -/
private lemma edgeParam_ne (hj : sj L ≠ 0) (hj' : sj L ≠ 1728)
    (hr : h ^ 3 + A L * h + B L = 0) (hs : k ^ 3 + A L * k + B L = 0)
    (hc : 3 * h ^ 2 + A L ≠ 0) (hd : 3 * k ^ 2 + A L ≠ 0)
    (hne : h ≠ k) : edgeParam L h ≠ edgeParam L k := by
  have ha : A L ≠ 0 := by
    intro h₀
    exact hj (by simp [sj, h₀])
  intro heq
  have hcross := (div_eq_div_iff hc hd).mp heq
  have he : 144 * A L * (h - k) * (h + k) = 0 := by
    linear_combination hcross
  have hn := (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) ha) (sub_ne_zero.mpr hne))
  have hb : B L = 0 := by
    rw [eq_neg_of_add_eq_zero_left hn] at hr
    linear_combination (hr + hs) / 2
  apply hj'
  rw [sj, hb]
  field_simp
  ring

private lemma Step.edge {T : ℂ} (s : Step L M T) :
    Edge (sj L) (sj M) (edgeParam L (x L T)) :=
  edge_of_coeff (short_discr_ne_zero L) (half_root L s.1 s.2.1) s.A_eq s.B_eq

/-- Rescaling the lattice multiplies numerator and denominator by the same twelfth power. -/
lemma Scale.sj_eq (s : Scale L M μ) : sj M = sj L := by
  unfold sj
  rw [s.A_eq, s.B_eq, ← mul_div_mul_left (1728 * (4 * A L ^ 3))
    (4 * A L ^ 3 + 27 * B L ^ 2) (pow_ne_zero 12 s.1)]
  ring

/-- At each vertex of a closed path the two directions give distinct parameters
unless the invariant is exceptional. The two neighbouring invariants may coincide. -/
theorem Path.closed {e : ℕ} (p : Path L μ e) (he : 0 < e) : Closed (sj L) := by
  refine ⟨(fun i => sj (p.lat i)) '' Set.Iio e, (Set.finite_Iio e).image _,
    ⟨0, he, congrArg sj p.start⟩, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  change i < e at hi
  by_cases hj : sj (p.lat i) = 0
  · exact Or.inl hj
  by_cases hj' : sj (p.lat i) = 1728
  · exact Or.inr (Or.inl hj')
  obtain ⟨T, hT⟩ := p.forward i hi
  obtain ⟨N, U, κ, hU, hκ, hne⟩ := p.backward i hi T hT
  refine Or.inr (Or.inr ⟨sj (p.lat (i + 1)), ?_, sj N, ?_, _, _, hT.edge, hU.edge, ?_⟩)
  · rcases (Nat.succ_le_of_lt hi).lt_or_eq with h | h
    · exact ⟨i + 1, h, rfl⟩
    · refine ⟨0, he, ?_⟩
      change sj (p.lat 0) = sj (p.lat i.succ)
      rw [h, p.start, p.stop.sj_eq]
  · exact ⟨(i + e - 1) % e, Nat.mod_lt _ he, hκ.sj_eq.symm⟩
  · have hu : U ∉ (p.lat (i + 1)).lattice :=
      fun hm => ((hT.2.2 U).mp hm).elim hU.1 hne
    exact edgeParam_ne hj hj' (half_root _ hT.1 hT.2.1) (half_root _ hU.1 hU.2.1)
      hT.c_ne hU.c_ne (hT.x_ne hu).symm

end BinaryCM
