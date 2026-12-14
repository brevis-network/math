import BinaryCircle.JetOrdinate
import BinaryCircle.JetLift

/-!
# Local expansion of the ordinary binary curve at affine points

The parameter is obtained by adding the formal point at infinity.
The abscissa gives a linear term at every affine point with nonzero
abscissa. At the remaining point the ordinate supplies it.
-/

noncomputable section

namespace BinaryCircle.Plane.Local

open BinaryHecke.Model PowerSeries WeierstrassCurve
open scoped WeierstrassCurve.Affine
open BinaryCircle.Weight.Divisors.Weierstrass

variable {k K : Type*} [Field k] [Field K]

abbrev SeriesField (K : Type*) [Field K] := FractionRing (PowerSeries K)

def inclusion (K : Type*) [Field K] : PowerSeries K →ₐ[K] SeriesField K :=
  IsScalarTower.toAlgHom K (PowerSeries K) (SeriesField K)

theorem inclusion_inj (K : Type*) [Field K] : Function.Injective (inclusion K) :=
  IsFractionRing.injective _ _

local instance [CharP K 2] : CharP (SeriesField K) 2 :=
  CharP.of_ringHom_of_ne_zero (algebraMap K (SeriesField K)) 2 (by decide)

variable [Algebra k K] {A c : k}

def seriesX (P : Point K A c) : PowerSeries K :=
  translatedX (algebraMap k K A) (algebraMap k K c) (x P) (y P)

def seriesY (P : Point K A c) : PowerSeries K :=
  translatedY (algebraMap k K A) (algebraMap k K c) (x P) (y P)

variable [CharP k 2] [CharP K 2]

theorem series_equation (hc : c ≠ 0) (P : Point K A c) (hp : P ≠ 0) :
    let W := (curve A c)⁄K
    let Z := seriesX P
    let Y := seriesY P
    Y^2 + (C W.a₁*Z + C W.a₃)*Y = Z^3 + C W.a₂*Z^2 + C W.a₄*Z + C W.a₆ := by
  classical
  obtain ⟨T,hT⟩ := origin_exists (inclusion K) (inclusion_inj K) A hc
  obtain ⟨hx,hy⟩ := translated_xy _ (inclusion_inj K) hT P hp
  have he := affine _ (translated_ne _ (inclusion_inj K) hT P)
  apply inclusion_inj K
  simp only [curve,Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map,
    map_zero,map_one,one_mul,add_zero,zero_mul,map_pow,map_add,map_mul,map_base]
  rw [← hx,← hy] at he
  exact he

omit [CharP k 2] in
theorem seriesX_coeff (P : Point K A c) :
    coeff 0 (seriesX P) = x P ∧ coeff 1 (seriesX P) = x P :=
  let h := translatedX_coeff (algebraMap k K A) (algebraMap k K c) (x P) (y P)
  ⟨h.1,h.2.1⟩

omit [CharP k 2] in
theorem seriesY_coeff (P : Point K A c) :
    coeff 0 (seriesY P) = y P ∧ coeff 1 (seriesY P) = x P ^ 2 + y P :=
  translatedY_coeff _ _ _ _

omit [CharP k 2] [CharP K 2] in
theorem order_sub_one {Z : PowerSeries K} {z : K}
    (hz : coeff 0 Z = z) (hn : coeff 1 Z ≠ 0) : (Z-C z).order = 1 := by
  rw [← Nat.cast_one (R:=ℕ∞),order_eq_nat]
  constructor
  · simpa [coeff_C] using hn
  intro i hi
  have : i = 0 := by omega
  rw [this,map_sub,hz,coeff_zero_eq_constantCoeff_apply,constantCoeff_C,sub_self]

variable (hc : c ≠ 0) (P : Point K A c) (hp : P ≠ 0)

def seriesMap : ((curve A c)⁄K).CoordinateRing →+* PowerSeries K :=
  substitution _ (seriesX P) (seriesY P) (series_equation hc P hp)

theorem seriesMap_constant (a : ((curve A c)⁄K).CoordinateRing) :
    constantCoeff (seriesMap hc P hp a) = ev P hp a := by
  have hx : constantCoeff (seriesX P) = x P := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (seriesX_coeff P).1
  have hy : constantCoeff (seriesY P) = y P := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (seriesY_coeff P).1
  cases P with
  | zero => exact (hp rfl).elim
  | some z w hw => exact subst_constant (series_equation hc _ hp) hw hx hy a

theorem seriesMap_linear : ∃ a, (seriesMap hc P hp a).order = 1 := by
  by_cases hx : x P = 0
  · have hy : y P ≠ 0 := by
      intro hy
      have hb := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hc
      have he := affine P hp
      simp [BinaryHecke.Kloosterman.eqn,hx,hy] at he
      exact pow_ne_zero 2 hb he.symm
    refine ⟨Affine.CoordinateRing.YClass _ (Polynomial.C (y P)),?_⟩
    rw [seriesMap,subst_Y]
    apply order_sub_one (seriesY_coeff P).1
    simpa [hx,(seriesY_coeff P).2] using hy
  refine ⟨Affine.CoordinateRing.XClass _ (x P),?_⟩
  rw [seriesMap,subst_X]
  apply order_sub_one (seriesX_coeff P).1
  exact (seriesX_coeff P).2 ▸ hx

/-- Normalized expansion of an affine point into the field of formal fractions. -/
def parameter : Parameter P hp :=
  parameterOf P hp (seriesMap hc P hp) (seriesMap_constant hc P hp) (seriesMap_linear hc P hp)

theorem parameter_constant (a : K) :
    (parameter hc P hp).field (coefficient ((curve A c)⁄K) a) =
      algebraMap K (SeriesField K) a := by
  rw [coefficient,RingHom.comp_apply,(parameter hc P hp).extend]
  change inclusion K (seriesMap hc P hp _) = _
  rw [seriesMap,subst_scalar,map_const]

theorem parameter_fieldX :
    (parameter hc P hp).field (fieldX ((curve A c)⁄K)) = inclusion K (seriesX P) := by
  rw [fieldX,(parameter hc P hp).extend]
  change inclusion K (seriesMap hc P hp _) = _
  rw [seriesMap,subst_X,map_zero,sub_zero]

theorem parameter_fieldY :
    (parameter hc P hp).field (fieldY ((curve A c)⁄K)) = inclusion K (seriesY P) := by
  rw [fieldY,(parameter hc P hp).extend]
  change inclusion K (seriesMap hc P hp _) = _
  rw [seriesMap,subst_Y,map_zero,sub_zero]

variable [DecidableEq K]

section Translation

variable [DecidableEq (SeriesField K)]
  {T : Point (SeriesField K) A c} (hT : Origin (inclusion K) T)
include hT

omit [CharP k 2] in
theorem horizontal_ratio (Q : Point K A c) :
    inclusion K (horizontal Q).1 / inclusion K (horizontal Q).2 =
    x (extend K (SeriesField K) A c Q + T) := by
  by_cases hq : Q = 0
  · rw [hq,map_zero,zero_add,hT.xval]
    change inclusion K 1 / inclusion K (inverseX _ _) = _
    rw [map_one,one_div]
  have h : horizontal Q = (seriesX Q,1) := by
    cases Q with
    | zero => exact (hq rfl).elim
    | some _ _ _ => rfl
  rw [h]
  change inclusion K (seriesX Q) / inclusion K 1 = _
  rw [map_one,div_one]
  exact (translated_xy _ (inclusion_inj K) hT Q hq).1

theorem parameter_xy :
    (parameter hc P hp).field (fieldX ((curve A c)⁄K)) =
      x (extend K (SeriesField K) A c P + T) ∧
    (parameter hc P hp).field (fieldY ((curve A c)⁄K)) =
      y (extend K (SeriesField K) A c P + T) := by
  rw [parameter_fieldX,parameter_fieldY]
  exact translated_xy _ (inclusion_inj K) hT P hp

theorem shiftedX_eq (H : Point K A c) :
    (parameter hc P hp).field (shiftedX H) =
      x (extend K (SeriesField K) A c (P-H) + T) := by
  obtain ⟨hx,hy⟩ := parameter_xy hc P hp hT
  by_cases hh : H = 0
  · simp only [shiftedX,if_true,hh,sub_zero,hx]
  let e := extend K (SeriesField K) A c
  have hu := translated_ne _ (inclusion_inj K) hT P
  have hv : -e H ≠ 0 := neg_ne_zero.mpr (fun he =>
    hh (extend_injective (he.trans (map_zero _).symm)))
  have hn : x (e P + T) + x (-e H) ≠ 0 := by
    rw [x_neg]
    exact translated_distinct _ (inclusion_inj K) hT P H hh
  have he := (secant (e P + T) (-e H) hu hv hn).2
  have hmove : e (P-H) + T = e P + T + (-e H) := by
    rw [map_sub]
    abel
  change _ = x (e (P-H) + T)
  rw [hmove,he,x_neg,y_neg]
  unfold e
  rw [extend_x,extend_y]
  simp only [shiftedX,if_neg hh,map_add,map_div₀,map_pow,hx,hy,parameter_constant,
    ← IsScalarTower.algebraMap_apply k K (SeriesField K)]

end Translation

/-- Every translated projection is the quotient of its two projective series.
This includes the chart at the origin, where the denominator has order two. -/
theorem parameter_shiftedX (H : Point K A c) :
    (parameter hc P hp).field (shiftedX H) =
      algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) (horizontal (P-H)).1 /
      algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) (horizontal (P-H)).2 := by
  classical
  obtain ⟨T,hT⟩ := origin_exists (inclusion K) (inclusion_inj K) A hc
  exact (shiftedX_eq hc P hp hT H).trans (horizontal_ratio hT (P-H)).symm

end BinaryCircle.Plane.Local

end
