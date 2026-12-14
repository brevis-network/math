import BinaryCircle.JetLocal
import BinaryHecke.Lang

/-!
# The jet chart is translation by the formal parameter point

Work in any field containing the power series ring, for instance its
fraction field. The parameter point has x/y equal to the indeterminate.
Translation by that point gives exactly the projective series from
JetLocal. In particular the assertions include poles of either chart.
-/

noncomputable section

namespace BinaryCircle.Plane.Local

open BinaryHecke.Model PowerSeries

variable {L : Type*} [Field L] [CharP L 2]

theorem param_eq {A c t s : L} (ht : t ≠ 0) (hs : s ≠ 0)
    (he : s = 1 + t*s + t^2*(A*s) + t^6*(c^2*s^3)) :
    ((t^2*s)⁻¹/t)^2 + (t^2*s)⁻¹*((t^2*s)⁻¹/t) =
      ((t^2*s)⁻¹)^3+A*((t^2*s)⁻¹)^2+c^2 := by
  field_simp
  grind

theorem slope_eq {z w t s r : L} (ht : t ≠ 0) (hs : s ≠ 0)
    (hr : r*(1+z*(t^2*s)) = (z+t*w)*s) :
    (1/t+t*r) * (z+(t^2*s)⁻¹) = w+(t^2*s)⁻¹/t := by
  field_simp
  grind

theorem secant_eq {A c z t s : L} (ht : t ≠ 0) (hs : s ≠ 0)
    (he : s = 1 + t*s + t^2*(A*s) + t^6*(c^2*s^3)) (r : L) :
    (1/t+t*r)^2+(1/t+t*r)+z+(t^2*s)⁻¹+A =
      z + t*r + t^2*r^2 + t^4*(c^2*s^2) := by
  have hu : (1/t)^2+1/t+(t^2*s)⁻¹+A=t^4*(c^2*s^2) := by
    field_simp
    grind
  rw [CharTwo.add_sq,mul_pow]
  exact (show _ = _ by linear_combination hu)

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra K L]
  [Algebra k L] [IsScalarTower k K L] [DecidableEq K] [DecidableEq L]
  {A c : k}

omit [CharP L 2] in
theorem extend_x (P : Point K A c) : x (extend K L A c P) = algebraMap K L (x P) := by
  cases P with
  | zero => exact (map_zero _).symm
  | some _ _ _ => rfl

omit [CharP L 2] in
theorem extend_y (P : Point K A c) : y (extend K L A c P) = algebraMap K L (y P) := by
  cases P with
  | zero => exact (map_zero _).symm
  | some _ _ _ => rfl

variable (ι : PowerSeries K →ₐ[K] L) (hi : Function.Injective ι)

omit [CharP L 2] [DecidableEq K] [DecidableEq L] in
theorem map_const (u : K) : ι (C u) = algebraMap K L u := ι.commutes u

omit [CharP L 2] [DecidableEq K] [DecidableEq L] in
theorem map_base (a : k) : ι (C (algebraMap k K a)) = algebraMap k L a := by
  rw [map_const,← IsScalarTower.algebraMap_apply k K L]

omit [CharP L 2] [DecidableEq K] [DecidableEq L] in
theorem map_S (A c : k) :
    let t := ι X
    let s := ι (S (algebraMap k K A) (algebraMap k K c))
    s = 1 + t*s + t^2*(algebraMap k L A*s) + t^6*((algebraMap k L c)^2*s^3) := by
  have h := congrArg ι (S_eq (algebraMap k K A) (algebraMap k K c))
  simpa only [map_add,map_mul,map_one,map_pow,map_base,map_const,
    ← IsScalarTower.algebraMap_apply k K L] using h

include hi

omit [CharP L 2] [DecidableEq K] [DecidableEq L] in
theorem parameter_ne : ι X ≠ 0 := (map_ne_zero_iff _ hi).mpr X_ne_zero

omit [CharP L 2] [DecidableEq K] [DecidableEq L] in
theorem series_ne (a b : K) : ι (S a b) ≠ 0 := by
  apply (map_ne_zero_iff _ hi).mpr
  intro he
  have h := (S_coeff a b).1
  rw [he,map_zero] at h
  exact zero_ne_one h

omit [CharP L 2] [DecidableEq K] [DecidableEq L] in
theorem avoids (a b z : K) :
    algebraMap K L z + (ι (inverseX a b))⁻¹ ≠ 0 := by
  have hn := (map_ne_zero_iff _ hi).mpr (inverseX_ne a b)
  intro he
  have h : C z * inverseX a b + 1 = 0 := by
    apply hi
    rw [map_add,map_mul,map_one,map_zero,map_const]
    simpa [add_mul,inv_mul_cancel₀ hn] using congrArg (fun u => u * ι (inverseX a b)) he
  have hg := congrArg constantCoeff h
  simp at hg

theorem affine_translation (P : Point K A c) (hp : P ≠ 0) (T : Point L A c)
    (ht : T ≠ 0)
    (hx : x T = (ι (inverseX (algebraMap k K A) (algebraMap k K c)))⁻¹)
    (hy : y T = x T/ι X) :
    (ι (horizontal P).1,ι (horizontal P).2) = abscissa (extend K L A c P + T) := by
  let a := algebraMap k K A
  let b := algebraMap k K c
  have hu : extend K L A c P ≠ 0 :=
    fun he => hp (extend_injective (he.trans (map_zero _).symm))
  have hn : x (extend K L A c P) + x T ≠ 0 := by
    rw [extend_x,hx]
    exact avoids ι hi a b _
  have hs : extend K L A c P + T ≠ 0 := by
    intro he
    exact hn (CharTwo.add_eq_zero.mpr (by rw [add_eq_zero_iff_eq_neg.mp he,x_neg]))
  have hh : horizontal P = (translatedX a b (x P) (y P),1) := by
    cases P with
    | zero => exact (hp rfl).elim
    | some _ _ _ => rfl
  rw [hh,abscissa_of_ne_zero hs]
  apply Prod.ext
  · have hr := congrArg ι (rho_eq a b (x P) (y P))
    simp only [map_add,map_mul,map_one,map_const,inverseX,map_pow] at hr
    have he := slope_eq (parameter_ne ι hi) (series_ne ι hi a b) hr
    have hm := (secant _ _ hu ht hn).2
    let r := ι (rho a b (x P) (y P))
    have hw : (y (extend K L A c P) + y T) / (x (extend K L A c P) + x T) = 1/ι X+ι X*r := by
      rw [div_eq_iff hn,extend_y,extend_x,hy,hx,inverseX,map_mul,map_pow]
      exact he.symm
    rw [hw,extend_x,hx,inverseX,map_mul,map_pow] at hm
    have hg := secant_eq (z:=algebraMap K L (x P)) (parameter_ne ι hi)
      (series_ne ι hi a b) (map_S ι A c) r
    simp only [translatedX,map_add,map_mul,map_pow,map_const]
    rw [hm,hg]
    unfold a b r
    rw [← IsScalarTower.algebraMap_apply k K L]
  · exact map_one _

/-- There is a single formal point T such that every local series is
the horizontal projection after translation by T. -/
theorem formal_translation [CharP k 2] (A : k) (hc : c ≠ 0) :
    ∃ T : Point L A c, T ≠ 0 ∧ x T / y T = ι X ∧
      ∀ P : Point K A c, ∃ u : L, u ≠ 0 ∧
        (ι (horizontal P).1,ι (horizontal P).2) = u • abscissa (extend K L A c P + T) := by
  let a := algebraMap k K A
  let b := algebraMap k K c
  let v := ι (inverseX a b)
  have hv : v ≠ 0 := (map_ne_zero_iff _ hi).mpr (inverseX_ne a b)
  have hx : ι X ≠ 0 := parameter_ne ι hi
  have he : BinaryHecke.Kloosterman.eqn (algebraMap k L A) (algebraMap k L c) v⁻¹ (v⁻¹/ι X) := by
    unfold v inverseX
    rw [map_mul,map_pow]
    exact param_eq hx (series_ne ι hi a b) (map_S ι A c)
  obtain ⟨T,ht,hz,hw⟩ := realize (A:=A) hc _ _ he
  refine ⟨T,ht,by rw [hz,hw]; field_simp,?_⟩
  intro P
  by_cases hp : P = 0
  · subst P
    refine ⟨v,hv,?_⟩
    rw [map_zero,zero_add,abscissa_of_ne_zero ht,hz]
    change (ι 1,v) = _
    rw [map_one]
    exact Prod.ext (mul_inv_cancel₀ hv).symm (mul_one v).symm
  refine ⟨1,one_ne_zero,?_⟩
  rw [one_smul]
  exact affine_translation ι hi P hp T ht hz (by rw [hw,hz])

end BinaryCircle.Plane.Local

end
