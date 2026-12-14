import BinaryCircle.JetOrigin

/-!
# The ordinate after formal translation

The translated abscissa differs from its constant term by X times
a power series. This cancels the pole of the secant slope, so that
the translated ordinate is itself regular even at the two-torsion
point, where its linear coefficient is nonzero.
-/

noncomputable section

namespace BinaryCircle.Plane.Local

open BinaryHecke.Model PowerSeries

variable {k K L : Type*} [Field k] [Field K] [Field L]

def delta (A c z w : K) : PowerSeries K :=
  let r := rho A c z w
  r + X*r^2 + X^3*(C (c^2)*S A c^2)

def translatedY (A c z w : K) : PowerSeries K :=
  C w + translatedX A c z w + (1+X^2*rho A c z w)*delta A c z w

theorem translatedX_eq (A c z w : K) :
    translatedX A c z w = C z + X*delta A c z w := by
  unfold translatedX delta
  ring

theorem translatedY_coeff [CharP K 2] (A c z w : K) :
    coeff 0 (translatedY A c z w) = w ∧ coeff 1 (translatedY A c z w) = z^2+w := by
  obtain ⟨h0,h1,_⟩ := rho_coeff A c z w
  obtain ⟨hx0,hx1,_⟩ := translatedX_coeff A c z w
  have hd : coeff 0 (delta A c z w) = z ∧ coeff 1 (delta A c z w) = z+w+z^2 := by
    unfold delta
    norm_num [coeff_succ_X_mul,coeff_X_pow_mul',h0,h1]
    rw [coeff_zero_eq_constantCoeff_apply] at h0
    simp only [h0,and_self]
  rw [translatedY]
  simp only [map_add,Covers.coeff_product]
  norm_num [Finset.sum_range_succ,hx0,hx1,hd.1,hd.2,coeff_C,coeff_one,coeff_X_pow]
  grind

variable [Algebra k K] [DecidableEq K]

theorem secant_y [CharP K 2] {A c : k} (P Q : Point K A c)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hn : x P + x Q ≠ 0) :
    y (P+Q) = y P + x (P+Q) + (y P+y Q)/(x P+x Q)*(x (P+Q)+x P) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some z w h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v g =>
      have hne : z ≠ u := mt CharTwo.add_eq_zero.mpr hn
      rw [WeierstrassCurve.Affine.Point.add_of_X_ne hne]
      simp only [x,y,WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY,WeierstrassCurve.Affine.slope_of_X_ne hne,
        CharTwo.neg_eq,CharTwo.sub_eq_add,WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange,WeierstrassCurve.map,curve,map_zero,map_one]
      ring

variable [Algebra k L] [Algebra K L] [IsScalarTower k K L] [DecidableEq L] [CharP L 2]
  {A c : k} (ι : PowerSeries K →ₐ[K] L) (hi : Function.Injective ι)

structure Origin (T : Point L A c) : Prop where
  nz : T ≠ 0
  xval : x T = (ι (inverseX (algebraMap k K A) (algebraMap k K c)))⁻¹
  yval : y T = x T / ι X

include hi

omit [DecidableEq K] [DecidableEq L] in
theorem origin_exists [CharP k 2] (A : k) (hc : c ≠ 0) :
    ∃ T : Point L A c, Origin ι T := by
  let a := algebraMap k K A
  let b := algebraMap k K c
  let v := ι (inverseX a b)
  have he : BinaryHecke.Kloosterman.eqn (algebraMap k L A) (algebraMap k L c) v⁻¹ (v⁻¹/ι X) := by
    unfold v inverseX
    rw [map_mul,map_pow]
    exact param_eq (parameter_ne ι hi) (series_ne ι hi a b) (map_S ι A c)
  obtain ⟨T,ht,hz,hw⟩ := realize (A:=A) hc _ _ he
  exact ⟨T,ht,hz,by rw [hw,hz]⟩

variable {T : Point L A c} (hT : Origin ι T)
include hT

omit [CharP L 2] in
theorem not_constant (P : Point K A c) : T ≠ extend K L A c P := by
  intro he
  have h := avoids ι hi (algebraMap k K A) (algebraMap k K c) (-(x P))
  rw [map_neg,← hT.xval,he,extend_x,neg_add_cancel] at h
  exact h rfl

omit [CharP L 2] in
theorem translated_ne (P : Point K A c) : extend K L A c P + T ≠ 0 := by
  intro he
  apply not_constant ι hi hT (-P)
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_right he

theorem translated_distinct (P H : Point K A c) (hh : H ≠ 0) :
    x (extend K L A c P + T) + x (extend K L A c H) ≠ 0 := by
  have hne := translated_ne ι hi hT P
  have hh' : extend K L A c H ≠ 0 := fun he =>
    hh (extend_injective (he.trans (map_zero _).symm))
  intro he
  rcases pair _ _ hne hh' (CharTwo.add_eq_zero.mp he) with h|h
  · apply not_constant ι hi hT (H-P)
    rw [map_sub,← h,add_sub_cancel_left]
  apply not_constant ι hi hT (-H-P)
  rw [map_sub,map_neg,← h,add_sub_cancel_left]

theorem translated_xy (P : Point K A c) (hp : P ≠ 0) :
    let a := algebraMap k K A
    let b := algebraMap k K c
    ι (translatedX a b (x P) (y P)) = x (extend K L A c P + T) ∧
    ι (translatedY a b (x P) (y P)) = y (extend K L A c P + T) := by
  let a := algebraMap k K A
  let b := algebraMap k K c
  have hu : extend K L A c P ≠ 0 := fun he =>
    hp (extend_injective (he.trans (map_zero _).symm))
  have hn : x (extend K L A c P) + x T ≠ 0 := by
    rw [extend_x,hT.xval]
    exact avoids ι hi a b _
  have hx : ι (translatedX a b (x P) (y P)) = x (extend K L A c P + T) := by
    have he := affine_translation ι hi P hp T hT.nz hT.xval hT.yval
    have hh : horizontal P = (translatedX a b (x P) (y P),1) := by
      cases P with
      | zero => exact (hp rfl).elim
      | some _ _ _ => rfl
    rw [hh,abscissa_of_ne_zero (translated_ne ι hi hT P)] at he
    exact (Prod.mk.inj he).1
  have hr := congrArg ι (rho_eq a b (x P) (y P))
  simp only [map_add,map_mul,map_one,map_const,inverseX,map_pow] at hr
  have he := slope_eq (parameter_ne ι hi) (series_ne ι hi a b) hr
  let r := ι (rho a b (x P) (y P))
  have hw : (y (extend K L A c P) + y T)/(x (extend K L A c P) + x T) = 1/ι X+ι X*r := by
    rw [div_eq_iff hn,extend_y,extend_x,hT.yval,hT.xval,inverseX,map_mul,map_pow]
    exact he.symm
  refine ⟨hx,?_⟩
  change ι (translatedY a b (x P) (y P)) = _
  rw [translatedY,map_add,map_add,map_const,hx,secant_y _ _ hu hT.nz hn,hw,extend_x,extend_y]
  congr 1
  rw [map_mul,map_add,map_one,map_mul,map_pow,← hx,translatedX_eq,map_add,map_const]
  have hpar := parameter_ne ι hi
  rw [add_comm _ (algebraMap K L (x P)),CharTwo.add_cancel_left,map_mul]
  change (1+ι X^2*r)*_ = _
  field_simp

end BinaryCircle.Plane.Local

end
