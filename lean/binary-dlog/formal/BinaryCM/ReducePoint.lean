import BinaryCM.Base

/-! Reduction of cyclic groups of integral affine points on a Weierstrass curve. -/

noncomputable section
namespace BinaryCM

open IsLocalRing WeierstrassCurve WeierstrassCurve.Affine

namespace Reduction

/-- The two divided differences of the equation of the curve along a line.
The second one retains the tangent condition when the abscissas coalesce. -/
private def Line {A : Type*} [CommRing A] (W : Affine A) (x u y v s : A) : Prop :=
  s * (x - u) = y - v ∧
  s * (y - W.negY u v) =
    x ^ 2 + x * u + u ^ 2 + W.a₂ * (x + u) + W.a₄ - W.a₁ * y

private lemma line_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {W : Affine A} {x u y v s : A} (h : Line W x u y v s) :
    Line (W.map f) (f x) (f u) (f y) (f v) (f s) := by
  unfold Line
  rw [map_negY]
  constructor
  · simpa only [map_mul, map_sub] using congrArg f h.1
  · simpa only [map_mul, map_sub, map_add, map_pow, Affine.map, WeierstrassCurve.map] using
      congrArg f h.2

private lemma line_of_map {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : Function.Injective f) {W : Affine A} {x u y v s : A}
    (h : Line (W.map f) (f x) (f u) (f y) (f v) (f s)) :
    Line W x u y v s := by
  unfold Line at h
  rw [map_negY] at h
  constructor
  · apply hf
    simpa only [map_mul, map_sub] using h.1
  · apply hf
    simpa only [map_mul, map_sub, map_add, map_pow, Affine.map, WeierstrassCurve.map] using h.2

section Field

variable {F : Type*} [Field F] [DecidableEq F] {W : Affine F} {x u y v s : F}

private lemma line_of_slope (h₁ : W.Equation x y) (h₂ : W.Equation u v)
    (h : ¬(x = u ∧ y = W.negY u v)) : Line W x u y v (W.slope x u y v) := by
  by_cases hx : x = u
  · have hy := show y ≠ W.negY u v from fun e => h ⟨hx, e⟩
    have he := Y_eq_of_Y_ne h₁ h₂ hx hy
    subst u v
    rw [slope_of_Y_ne rfl hy]
    refine ⟨by rw [sub_self, sub_self, mul_zero], ?_⟩
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    ring
  · rw [slope_of_X_ne hx]
    have hn := sub_ne_zero.mpr hx
    refine ⟨div_mul_cancel₀ _ hn, ?_⟩
    apply mul_right_cancel₀ hn
    rw [mul_right_comm, div_mul_cancel₀ _ hn, negY]
    rw [equation_iff] at h₁ h₂
    linear_combination h₁ - h₂

private lemma slope_of_line (h₁ : W.Nonsingular x y) (h : Line W x u y v s) :
    ¬(x = u ∧ y = W.negY u v) ∧ W.slope x u y v = s := by
  obtain ⟨hxy, hs⟩ := h
  by_cases hx : x = u
  · subst u
    have hyv : y = v := sub_eq_zero.mp (by rw [← hxy, sub_self, mul_zero])
    subst v
    have ht : s * (y - W.negY x y) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
      rw [hs]
      ring
    have hy : y ≠ W.negY x y := by
      intro he
      have hne := ((nonsingular_iff ..).mp h₁).2.resolve_right (not_not.mpr he)
      rw [sub_eq_zero.mpr he, mul_zero] at ht
      exact hne (sub_eq_zero.mp ht.symm).symm
    refine ⟨fun e => hy e.2, ?_⟩
    rw [slope_of_Y_ne rfl hy]
    exact (div_eq_iff (sub_ne_zero.mpr hy)).mpr ht.symm
  · refine ⟨fun e => hx e.1, ?_⟩
    rw [slope_of_X_ne hx]
    exact (div_eq_iff (sub_ne_zero.mpr hx)).mpr hxy.symm

end Field

variable {K : Type*} [Field K] {R : ValuationSubring K} {W : Affine R}

/-- The addition formula gives a monic quadratic for the slope. -/
private lemma slope_mem {x u : R} {s : K}
    (h : (W.map R.subtype).addX (R.subtype x) (R.subtype u) s ∈ R) : s ∈ R := by
  by_cases hz : s = 0
  · rw [hz]
    exact R.zero_mem
  rcases R.mem_or_inv_mem s with h' | h'
  · exact h'
  have hs : s ^ 2 + R.subtype W.a₁ * s ∈ R := by
    change s ^ 2 + R.subtype W.a₁ * s - R.subtype W.a₂ - R.subtype x - R.subtype u ∈ R at h
    have hu : R.subtype u ∈ R := u.property
    have hx : R.subtype x ∈ R := x.property
    have ha : R.subtype W.a₂ ∈ R := W.a₂.property
    simpa only [sub_add_cancel] using add_mem (add_mem (add_mem h hu) hx) ha
  have he : (s ^ 2 + R.subtype W.a₁ * s) * s⁻¹ - R.subtype W.a₁ = s := by
    rw [sq, ← add_mul, mul_inv_cancel_right₀ hz, add_sub_cancel_right]
  rw [← he]
  exact sub_mem (mul_mem hs h') W.a₁.property

/-- The graph of reduction on points with integral affine coordinates. -/
private inductive Reduces (W : Affine R) :
    (W.map R.subtype).Point → (W.map (residue R)).Point → Prop
  | zero : Reduces W 0 0
  | finite (x y : R)
      (h : (W.map R.subtype).Nonsingular (R.subtype x) (R.subtype y))
      (h' : (W.map (residue R)).Nonsingular (residue R x) (residue R y)) :
      Reduces W (.some _ _ h) (.some _ _ h')

variable {P P' : (W.map R.subtype).Point} {Q Q' : (W.map (residue R)).Point}

private lemma Reduces.zero_iff (h : Reduces W P Q) : P = 0 ↔ Q = 0 := by
  cases h with
  | zero => exact iff_of_true rfl rfl
  | finite x y h h' => exact iff_of_false (Point.some_ne_zero h) (Point.some_ne_zero h')

private lemma Reduces.x (h : Reduces W P Q) :
    ∃ x : R, (x : K) = xcoord P ∧ residue R x = xcoord Q := by
  cases h with
  | zero => exact ⟨0, rfl, map_zero _⟩
  | finite x y h h' => exact ⟨x, rfl, rfl⟩

private lemma exists_reduction [(W.map (residue R)).IsElliptic]
    (h : P ≠ 0 → xcoord P ∈ R ∧ ycoord P ∈ R) : ∃ Q, Reduces W P Q := by
  cases P with
  | zero => exact ⟨_, .zero⟩
  | some x y hxy =>
    obtain ⟨hx, hy⟩ := h (Point.some_ne_zero hxy)
    let u : R := ⟨x, hx⟩
    let v : R := ⟨y, hy⟩
    have he := (W.map_equation R.subtype_injective u v).mp hxy.1
    exact ⟨_, .finite u v hxy (equation_iff_nonsingular.mp (he.map (residue R)))⟩

variable [DecidableEq K] [DecidableEq (ResidueField R)]

/-- Integrality of the abscissa of a finite sum suffices for addition to commute
with reduction. This includes the case of two distinct lifts of the same point. -/
private lemma Reduces.add (hp : Reduces W P Q) (hp' : Reduces W P' Q')
    (h : P + P' ≠ 0 → xcoord (P + P') ∈ R) : Reduces W (P + P') (Q + Q') := by
  cases hp with
  | zero => simpa only [zero_add] using hp'
  | finite x y h₁ k₁ =>
    cases hp' with
    | zero => simpa only [add_zero] using Reduces.finite x y h₁ k₁
    | finite u v h₂ k₂ =>
      by_cases hv : R.subtype x = R.subtype u ∧
          R.subtype y = (W.map R.subtype).negY (R.subtype u) (R.subtype v)
      · have hx := R.subtype_injective hv.1
        have hy := R.subtype_injective (hv.2.trans (map_negY R.subtype u v))
        rw [Point.add_of_Y_eq hv.1 hv.2,
          Point.add_of_Y_eq (congrArg (residue R) hx)
            ((congrArg (residue R) hy).trans (map_negY (residue R) u v).symm)]
        exact .zero
      rw [Point.add_some hv] at h ⊢
      let s : R := ⟨_, slope_mem (W := W) (x := x) (u := u) (h (Point.some_ne_zero _))⟩
      have hl : Line W x u y v s :=
        line_of_map R.subtype_injective (line_of_slope h₁.1 h₂.1 hv)
      obtain ⟨hv', hs'⟩ := slope_of_line k₁ (line_map (residue R) hl)
      have hs : (W.map R.subtype).slope (R.subtype x) (R.subtype u)
          (R.subtype y) (R.subtype v) = R.subtype s := rfl
      rw [Point.add_some hv']
      simp only [hs, hs', map_addX, map_addY]
      exact .finite (W.addX x u s) (W.addY x u y s) _ _

private lemma reducePoint_of_map (W : WeierstrassCurve R) [(W.map (residue R)).IsElliptic]
    {m : ℕ} (P : (W.map R.subtype).toAffine.Point) (hm : addOrderOf P = m)
    (hint : ∀ i : ℕ, i • P ≠ 0 → xcoord (i • P) ∈ R ∧ ycoord (i • P) ∈ R) :
    ∃ Q : (W.map (residue R)).toAffine.Point, addOrderOf Q = m ∧
      ∃ x : R, (x : K) = xcoord P ∧ residue R x = xcoord Q := by
  obtain ⟨Q, hp⟩ := exists_reduction (W := W) (P := P) (by simpa only [one_smul] using hint 1)
  have hn (i : ℕ) : Reduces W (i • P) (i • Q) := by
    induction i with
    | zero =>
      simp only [zero_nsmul]
      exact .zero
    | succ i ih =>
      rw [succ_nsmul, succ_nsmul]
      apply ih.add hp
      rw [← succ_nsmul]
      exact fun h => (hint (i + 1) h).1
  refine ⟨Q, ?_, hp.x⟩
  rw [← hm]
  apply Nat.dvd_antisymm
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      ((hn _).zero_iff.mp (addOrderOf_nsmul_eq_zero P))
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      ((hn _).zero_iff.mpr (addOrderOf_nsmul_eq_zero Q))

private lemma map_model {A B : Type*} [CommRing A] [CommRing B] (a : A) (f : A →+* B) :
    (model a).map f = model (f a) := by
  simp only [model, WeierstrassCurve.map, map_zero, map_one]

end Reduction

/-- If every nonzero multiple has integral affine coordinates, reduction preserves
the order of the point and reduces its horizontal coordinate. -/
theorem reducePoint {K : Type*} [Field K] [DecidableEq K] (R : ValuationSubring K)
    [DecidableEq (ResidueField R)] (a : R) [(model (residue R a)).IsElliptic]
    {m : ℕ} (P : (model (a : K)).toAffine.Point) (hm : addOrderOf P = m)
    (hint : ∀ i : ℕ, i • P ≠ 0 → xcoord (i • P) ∈ R ∧ ycoord (i • P) ∈ R) :
    ∃ Q : (model (residue R a)).toAffine.Point, addOrderOf Q = m ∧
      ∃ x : R, (x : K) = xcoord P ∧ residue R x = xcoord Q := by
  have : ((model a).map (residue R)).IsElliptic := by
    rw [Reduction.map_model]
    infer_instance
  have h := Reduction.reducePoint_of_map (R := R) (model a) (m := m)
  rw [Reduction.map_model a R.subtype, Reduction.map_model a (residue R)] at h
  exact h P hm hint

end BinaryCM
