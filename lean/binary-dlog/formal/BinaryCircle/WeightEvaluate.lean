import BinaryCircle.WeightValue
import BinaryCircle.WeightFrob

/-!
# Evaluation at affine points and compatibility with Frobenius

The residue map is the actual quotient by the point ideal. Its
compatibility with coefficient Frobenius follows by subtracting the
residue and transporting membership in that ideal. An arbitrary
default value outside the domain of evaluation allows the value
map to be used with the geometric function interface.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine FreeAbelianGroup

variable {k : Type*} [Field k] {W : Affine k}

namespace At

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {ev : R →+* k} {f g : Kˣ} {c d : kˣ}

open scoped Classical in
def value (ev : R →+* k) (f : Kˣ) : kˣ :=
  if h : ∃ c, At ev f c then h.choose else 1

theorem value_eq (h : At ev f c) : value ev f = c := by
  rw [value, dif_pos ⟨c,h⟩]
  exact unique (Exists.choose_spec _) h

theorem at_value (h : ∃ c, At ev f c) : At ev f (value ev f) := by
  obtain ⟨c,hc⟩ := h
  rwa [hc.value_eq]

theorem value_mul (hf : ∃ c, At ev f c) (hg : ∃ d, At ev g d) :
    value ev (f*g) = value ev f * value ev g :=
  ((at_value hf).mul (at_value hg)).value_eq

theorem value_one (ev : R →+* k) : value ev (1:Kˣ) = 1 :=
  (one ev).value_eq

end At

/-- The quotient by the ideal of an affine point is its coefficient field. -/
def residue : (U : W.Point) → U ≠ 0 → W.CoordinateRing →ₐ[k] k
  | .zero,h => False.elim (h rfl)
  | .some _ _ h,_ =>
    (CoordinateRing.quotientXYIdealEquiv h.left).toAlgHom.comp (Ideal.Quotient.mkₐ k _)

def ev (U : W.Point) (hU : U ≠ 0) : W.CoordinateRing →+* k :=
  (residue U hU).toRingHom

theorem ev_scalar {U : W.Point} (hU : U ≠ 0) (c : k) :
    ev U hU (algebraMap k W.CoordinateRing c) = c :=
  (residue U hU).commutes c

theorem ev_kernel {U : W.Point} (hU : U ≠ 0) : RingHom.ker (ev U hU) = integral U := by
  cases U with
  | zero => exact (hU rfl).elim
  | some x y h =>
    ext a
    rw [RingHom.mem_ker]
    change CoordinateRing.quotientXYIdealEquiv h.left
      (Ideal.Quotient.mk (CoordinateRing.XYIdeal W x (Polynomial.C y)) a) = 0 ↔ _
    rw [map_eq_zero_iff _ (CoordinateRing.quotientXYIdealEquiv h.left).injective,
      Ideal.Quotient.eq_zero_iff_mem]
    rfl

theorem ev_X {x y : k} (h : W.Nonsingular x y) (a : k) :
    ev (.some x y h) (Point.some_ne_zero h) (CoordinateRing.XClass W a) = x-a := by
  let e := ev (.some x y h) (Point.some_ne_zero h)
  have hx : e (CoordinateRing.XClass W x) = 0 := by
    rw [← RingHom.mem_ker, ev_kernel]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hd : CoordinateRing.XClass W a = CoordinateRing.XClass W x +
      algebraMap k W.CoordinateRing (x-a) := by
    rw [CoordinateRing.XClass, CoordinateRing.XClass,
      IsScalarTower.algebraMap_apply k (Polynomial k) W.CoordinateRing, Polynomial.algebraMap_eq]
    change _ = _ + CoordinateRing.mk W (Polynomial.C (Polynomial.C (x-a)))
    simp only [map_sub]
    abel
  rw [hd, map_add, hx, zero_add, ev_scalar]

theorem ev_constant {U : W.Point} (hU : U ≠ 0) (c : kˣ) :
    At (ev U hU) (scalar W c) c :=
  ⟨algebraMap k W.CoordinateRing c.val,1,by simp,by rw [map_one,mul_one]; rfl,
    by rw [ev_scalar,map_one,mul_one]⟩

variable [DecidableEq k] {π : W.Point →+ W.Point}
  (σ : k ≃+* k) (hW : W.map σ.toRingHom = W)
  (hπ : ∀ x y (h : W.Nonsingular x y), ∃ h' : W.Nonsingular (σ x) (σ y),
    π (.some x y h) = .some _ _ h')

include hπ in
theorem integral_action (U : W.Point) :
    Ideal.map (coefEquiv σ hW) (integral U) = integral (π U) := by
  cases U with
  | zero =>
    rw [← Point.zero_def, map_zero]
    exact Ideal.map_top _
  | some x y h =>
    obtain ⟨h',he⟩ := hπ x y h
    rw [he, integral, integral, CoordinateRing.XYIdeal, CoordinateRing.XYIdeal,
      Ideal.map_span, Set.image_pair, coefEquiv_X, coefEquiv_Y]

include hπ in
theorem ev_action {U : W.Point} (hU : U ≠ 0) (hU' : π U ≠ 0)
    (a : W.CoordinateRing) :
    ev (π U) hU' (coefEquiv σ hW a) = σ (ev U hU a) := by
  have h : a-algebraMap k W.CoordinateRing (ev U hU a) ∈ integral U := by
    rw [← ev_kernel hU, RingHom.mem_ker, map_sub, ev_scalar, sub_self]
  have hm := Ideal.mem_map_of_mem (coefEquiv σ hW) h
  rw [integral_action σ hW hπ, ← ev_kernel hU', RingHom.mem_ker, map_sub,
    coefEquiv_scalar, map_sub, ev_scalar] at hm
  exact sub_eq_zero.mp hm

include hπ in
theorem ev_fraction_action {U : W.Point} (hU : U ≠ 0) (hU' : π U ≠ 0)
    {f : W.FunctionFieldˣ} {c : kˣ} (h : At (ev U hU) f c) :
    At (ev (π U) hU') (action σ hW f) (Units.map σ.toRingHom c) := by
  obtain ⟨a,b,hb,he,ha⟩ := h
  refine ⟨coefEquiv σ hW a, coefEquiv σ hW b, ?_, ?_, ?_⟩
  · rw [ev_action σ hW hπ hU hU', ne_eq, map_eq_zero_iff _ σ.injective]
    exact hb
  · have hh := congrArg (IsFractionRing.ringEquivOfRingEquiv (K := W.FunctionField)
      (L := W.FunctionField) (coefEquiv σ hW)) he
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, map_mul,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap] at hh
    exact hh
  · rw [ev_action σ hW hπ hU hU', ev_action σ hW hπ hU hU', ha, map_mul]
    rfl

theorem ne_zero_of_away {U : W.Point} (h : π (π (π (π U))) ≠ U) : U ≠ 0 := by
  rintro rfl
  exact h (by simp)

theorem Represents.off_fourth {Z : FreeAbelianGroup W.Point} {f : W.FunctionFieldˣ}
    (hf : Represents id Z f) {U : W.Point} (h : π (π (π (π U))) ≠ U)
    (hs : ∀ x ∈ Z.support, π (π (π (π x))) = x) :
    ∃ c, At (ev U (ne_zero_of_away h)) f c :=
  hf.evaluates (ne_zero_of_away h)
    (by intro x hx he; exact h ((show x = U from he) ▸ hs x hx)) (ev_kernel _)

theorem Represents.off_source {Z : Div π} {f : W.FunctionFieldˣ}
    (hf : Represents Subtype.val Z f) {U : W.Point} (h : π (π (π (π U))) ≠ U) :
    ∃ c, At (ev U (ne_zero_of_away h)) f c :=
  hf.evaluates (ne_zero_of_away h)
    (by intro x _ he; exact h (he ▸ x.property)) (ev_kernel _)

end BinaryCircle.Weight.Divisors.Weierstrass
