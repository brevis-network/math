import BinaryCircle.EvaluateAt
import BinaryCircle.WeightMaximal

/-!
# Equality of geometric functions from affine values

A nonzero fraction can vanish at only finitely many affine points.
Indeed each such point ideal divides the ideal of a fixed numerator.
The Frobenius identity for regular values therefore gives an identity
in the function field.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve

variable {L : Type*} [Field L] [DecidableEq L] {W : Affine L}

private theorem mem_factorization {P : W.Point} (hP : P ≠ 0) (s : Multiset W.Point)
    (h : (s.map integral).prod ≤ integral P) : P ∈ s := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Ideal.one_eq_top] at h
    exact ((integral_max hP).ne_top (top_unique h)).elim
  | @cons Q s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    rcases (integral_max hP).isPrime.mul_le.mp h with he | he
    · exact Multiset.mem_cons.mpr (Or.inl (integral_le hP he).symm)
    · exact Multiset.mem_cons.mpr (Or.inr (ih he))

theorem finite_regular_zeros [IsAlgClosed L] [W.IsElliptic]
    {f : W.FunctionField} (hf : f ≠ 0) :
    {P : W.Point | ∃ hP : P ≠ 0, Regular (ev P hP) f 0}.Finite := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective W.CoordinateRing f
  have ha : a ≠ 0 := by
    intro h
    simp [h,hf.symm] at he
  have hn : (Ideal.span {a} : Ideal W.CoordinateRing) ≠ 0 :=
    fun h => ha (Ideal.span_singleton_eq_bot.mp h)
  obtain ⟨s,_,hs⟩ := factor_ideal W _ hn
  have hd (P : W.Point) (hP : P ≠ 0) (hz : Regular (ev P hP) f 0) :
      (Ideal.span {a} : Ideal W.CoordinateRing) ≤ integral P := by
    obtain ⟨u,v,hv,hf',hu⟩ := hz
    have ha' : algebraMap W.CoordinateRing W.FunctionField a =
        f * algebraMap W.CoordinateRing W.FunctionField b := by
      rw [← he, div_mul_cancel₀ _ ((map_ne_zero_iff _
        (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
          (nonZeroDivisors.ne_zero hb))]
    have hu' : a * v = u * b := by
      apply IsFractionRing.injective W.CoordinateRing W.FunctionField
      rw [map_mul, map_mul, ha', hf', mul_right_comm]
    have h0 := congrArg (ev P hP) hu'
    rw [map_mul, map_mul, hu, zero_mul, zero_mul] at h0
    rw [Ideal.span_singleton_le_iff_mem, ← ev_kernel hP, RingHom.mem_ker]
    exact (mul_eq_zero.mp h0).resolve_right hv
  apply s.toFinset.finite_toSet.subset
  rintro P ⟨hP,hz⟩
  apply Multiset.mem_toFinset.mpr
  apply mem_factorization hP
  rw [← hs]
  exact hd P hP hz

variable {π : W.Point →+ W.Point} (σ : L ≃+* L) (hw : W.map σ.toRingHom = W)
    (hπ : ∀ x y (h : W.Nonsingular x y), ∃ h' : W.Nonsingular (σ x) (σ y),
      π (.some x y h) = .some _ _ h')

include hπ in
theorem Regular.action {P : W.Point} (hP : P ≠ 0) (hP' : π P ≠ 0)
    {f : W.FunctionField} {c : L} (hv : Regular (ev P hP) f c) :
    Regular (ev (π P) hP') (coefficientAction σ hw f) (σ c) := by
  obtain ⟨a,b,hb,he,ha⟩ := hv
  refine ⟨coefEquiv σ hw a, coefEquiv σ hw b, ?_, ?_, ?_⟩
  · rw [ev_action σ hw hπ hP hP', ne_eq, map_eq_zero_iff _ σ.injective]
    exact hb
  · have hh := congrArg (IsFractionRing.ringEquivOfRingEquiv (K := W.FunctionField)
      (L := W.FunctionField) (coefEquiv σ hw)) he
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, map_mul,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap] at hh
    exact hh
  · rw [ev_action σ hw hπ hP hP', ev_action σ hw hπ hP hP', ha, map_mul]

include hπ in
theorem fixed_of_regular [IsAlgClosed L] [W.IsElliptic]
    {s : Set W.Point} (hs : s.Infinite) (hi : Function.Injective π)
    (f : W.FunctionField)
    (he : ∀ P ∈ s, ∃ (hP : P ≠ 0) (hP' : π P ≠ 0) (c : L),
      Regular (ev P hP) f c ∧ Regular (ev (π P) hP') f (σ c)) :
    coefficientAction σ hw f = f := by
  by_contra hn
  apply hs.image hi.injOn
  apply (finite_regular_zeros (sub_ne_zero.mpr hn)).subset
  rintro _ ⟨P,hP,rfl⟩
  obtain ⟨h,h',c,hu,hv⟩ := he P hP
  refine ⟨h',?_⟩
  have hz := (hu.action σ hw hπ h h').sub hv
  rw [sub_self] at hz
  exact hz

end BinaryCircle.Weight.Divisors.Weierstrass
