import BinaryCircle.ParameterRep
import BinaryCircle.WeightTranslation
import BinaryCircle.JetRing
import BinaryHecke.KummerLaw

/-!
# Two double poles of the binary isogeny functions

At −Q only the translate by Q in the Vélu sum has a pole. At Q the
Lang secant has a simple pole because its denominator has first
coefficient x(Q) and the numerator has constant coefficient x(Q).
Squaring the secant gives order −2 without cancellation.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open BinaryHecke.Model BinaryCircle.Plane.Local
open scoped WeierstrassCurve.Affine

variable {k L : Type*} [Field k] [Field L]

namespace SeriesOrder

open PowerSeries

private theorem order_of_constant {a : PowerSeries L} (h : constantCoeff a ≠ 0) :
    a.order = ↑(0 : ℕ) := by
  rw [order_eq_nat,coeff_zero_eq_constantCoeff_apply]
  exact ⟨h,fun _ i => by omega⟩

theorem pole_add (d a : PowerSeries L) (hd : d.order = ↑(2 : ℕ)) :
    SeriesOrder (1 / inclusion L d + inclusion L a) (-2) := by
  have hn : inclusion L d ≠ 0 := (map_ne_zero_iff _ (inclusion_inj L)).mpr
    (order_eq_top.not.mp (by rw [hd]; simp))
  have hz : constantCoeff d = 0 := one_le_order_iff_constCoeff_eq_zero.mp
    (by rw [hd]; norm_num)
  have h : (1+a*d).order = ↑(0 : ℕ) := order_of_constant (by simp [hz])
  have he : 1 / inclusion L d + inclusion L a = inclusion L (1+a*d) / inclusion L d := by
    rw [map_add,map_one,map_mul]
    field_simp
  rw [he]
  exact SeriesOrder.of_pair h hd

theorem square_pole (n d a : PowerSeries L) (hn : constantCoeff n ≠ 0) (hd : d.order = 1) :
    let r := inclusion L n / inclusion L d
    SeriesOrder (r^2+r+inclusion L a) (-2) := by
  dsimp only
  have hd' : inclusion L d ≠ 0 := (map_ne_zero_iff _ (inclusion_inj L)).mpr
    (order_eq_top.not.mp (by rw [hd]; simp))
  have hz : constantCoeff d = 0 := one_le_order_iff_constCoeff_eq_zero.mp hd.ge
  have hu : (n^2+n*d+a*d^2).order = ↑(0 : ℕ) :=
    order_of_constant (by simp [hz,hn])
  have hv : (d^2).order = ↑(2 : ℕ) := by rw [order_pow,hd]; norm_num
  have he : (inclusion L n / inclusion L d)^2 + inclusion L n / inclusion L d + inclusion L a =
      inclusion L (n^2+n*d+a*d^2) / inclusion L (d^2) := by
    simp only [map_add,map_mul,map_pow]
    field_simp
  rw [he]
  exact SeriesOrder.of_pair hu hv

theorem inverseX_order [CharP L 2] (a b : L) : (inverseX a b).order = ↑(2 : ℕ) := by
  have hs : (S a b).order = ↑(0 : ℕ) :=
    order_of_constant (by rw [← coeff_zero_eq_constantCoeff_apply,(S_coeff a b).1]; exact one_ne_zero)
  rw [inverseX,order_mul,order_X_pow,hs,Nat.cast_zero,add_zero]

end SeriesOrder

variable [Algebra k L] [CharP k 2] [CharP L 2] [DecidableEq L]
  {A C : k} (hc : C ≠ 0) {d q : ℕ} [IsAlgClosed L]

local notation "W" => ((curve A C)⁄L)
local notation "FF" => WeierstrassCurve.Affine.FunctionField ((curve A C)⁄L)

theorem shift_as_coordinate (Q : Point L A C) :
    Translation.shift hc Q (fieldX W) = shiftedX (-Q) := by
  by_cases h : Q = 0
  · rw [h,Translation.zero,neg_zero,shiftedX,if_pos rfl]
  rw [Translation.on_horizontal hc Q h,shiftedX,if_neg (neg_ne_zero.mpr h)]
  simp only [y_neg,x_neg,add_assoc,CharTwo.add_self_eq_zero,add_zero]

omit [CharP k 2] [CharP L 2] [IsAlgClosed L] in
private theorem point_ne {Q : Point L A C} (hQ : addOrderOf Q = d) (hd : 4 < d) : Q ≠ 0 := by
  rintro rfl
  rw [addOrderOf_zero] at hQ
  omega

omit [CharP k 2] [CharP L 2] [IsAlgClosed L] in
private theorem shift_index (Q : Point L A C) (hQ : addOrderOf Q = d) (hd : 4 < d)
    (i : ℕ) (hi : i < d) : i • Q = Q ↔ i = 1 := by
  calc
    i • Q = Q ↔ i • Q = (1 : ℕ) • Q := by rw [one_smul]
    _ ↔ i = 1 := by
      rw [nsmul_eq_nsmul_iff_modEq,hQ,Nat.ModEq,Nat.mod_eq_of_lt hi,
        Nat.mod_eq_of_lt (by omega : 1 < d)]

variable [((curve A C)⁄L).IsElliptic]

theorem velu_pole (Q : Point L A C) (hQ : addOrderOf Q = d) (hd : 4 < d)
    (u : FFˣ) (hu : u.val =
      ∑ i ∈ Finset.range d, Translation.shift hc (i • Q) (fieldX W)) :
    FreeAbelianGroup.coeff (-Q) (divisor u) = -2 := by
  have hp := neg_ne_zero.mpr (point_ne hQ hd)
  let e := parameter hc (-Q) hp
  let X (i : ℕ) := Translation.shift hc (i • Q) (fieldX W)
  let a (i : ℕ) := (horizontal (-Q+i • Q)).1
  let z := inverseX (algebraMap k L A) (algebraMap k L C)
  have h₁ : e.field (X 1) = 1 / inclusion L z := by
    unfold X e
    rw [one_smul,shift_as_coordinate,parameter_shiftedX,sub_self]
    change inclusion L 1 / inclusion L z = _
    rw [map_one]
  have hreg (i : ℕ) (hi : i ∈ (Finset.range d).erase 1) : e.field (X i) = inclusion L (a i) := by
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    have hn : -Q+i • Q ≠ 0 := by
      rw [ne_eq,neg_add_eq_zero,eq_comm,shift_index Q hQ hd i (Finset.mem_range.mp hi)]
      exact hne
    have hd' : (horizontal (-Q+i • Q)).2 = 1 := by
      cases ht : -Q+i • Q with
      | zero => exact (hn ht).elim
      | some => rfl
    unfold X e
    rw [shift_as_coordinate,parameter_shiftedX,sub_neg_eq_add,hd',map_one,div_one]
    rfl
  have hs : e.field u.val =
      1 / inclusion L z + inclusion L (∑ i ∈ (Finset.range d).erase 1, a i) := by
    rw [hu,map_sum]
    change (∑ i ∈ Finset.range d, e.field (X i)) = _
    have hi : 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hi,h₁,map_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl hreg)
  apply (e.order_divisor u).unique
  rw [hs]
  exact SeriesOrder.pole_add z _ (SeriesOrder.inverseX_order _ _)

section Lang

open PowerSeries

variable [Fintype k]

omit [CharP k 2] [IsAlgClosed L] [((curve A C)⁄L).IsElliptic] in
private theorem denominator_order (Q : Point L A C)
    (hk : Fintype.card k = q) (hπ : π L A C Q = Q) (hx : x Q ≠ 0) :
    ((seriesX Q)^q + seriesX Q).order = 1 := by
  have hq : (q : L) = 0 := by
    rw [← hk,← map_natCast (algebraMap k L),Nat.cast_card_eq_zero,map_zero]
  have hz : (x Q)^q = x Q := by rw [← hk,← x_frob,hπ]
  rw [← Nat.cast_one (R:=ℕ∞),order_eq_nat]
  constructor
  · rw [map_add,coeff_one_pow,hq,zero_mul,zero_mul,zero_add,(seriesX_coeff Q).2]
    exact hx
  · intro i hi
    rw [show i = 0 by omega,coeff_zero_eq_constantCoeff_apply,map_add,map_pow,
      ← coeff_zero_eq_constantCoeff_apply,(seriesX_coeff Q).1,hz,CharTwo.add_self_eq_zero]

omit [CharP k 2] [IsAlgClosed L] [((curve A C)⁄L).IsElliptic] in
private theorem numerator_nonzero (Q : Point L A C)
    (hk : Fintype.card k = q) (hπ : π L A C Q = Q) (hx : x Q ≠ 0) :
    constantCoeff ((seriesY Q)^q + seriesY Q + seriesX Q) ≠ 0 := by
  have hz : (y Q)^q = y Q := by rw [← hk,← y_frob,hπ]
  rw [map_add,map_add,map_pow,← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply,(seriesY_coeff Q).1,(seriesX_coeff Q).1,
    hz,CharTwo.add_self_eq_zero,zero_add]
  exact hx

include hc in
theorem lang_pole (Q : Point L A C) (hQ : addOrderOf Q = d) (hd : 4 < d)
    (hk : Fintype.card k = q) (hπ : π L A C Q = Q) (u : FFˣ)
    (hu : u.val =
      let X := fieldX W
      let Y := fieldY W
      let r := (Y^q+(Y+X))/(X^q+X)
      r^2+r+X^q+X+coefficient W (algebraMap k L A)) :
    FreeAbelianGroup.coeff Q (divisor u) = -2 := by
  have hp := point_ne hQ hd
  have hx : x Q ≠ 0 := by
    intro h
    have hle : addOrderOf Q ≤ 2 :=
      Nat.le_of_dvd (by decide) (addOrderOf_dvd_of_nsmul_eq_zero ((x_eq_zero_iff Q).mp h))
    omega
  have he := SeriesOrder.square_pole _ _ ((seriesX Q)^q+seriesX Q+PowerSeries.C (algebraMap k L A))
    (numerator_nonzero Q hk hπ hx) (denominator_order Q hk hπ hx)
  apply ((parameter hc Q hp).order_divisor u).unique
  rw [hu]
  dsimp only
  simp only [map_add,map_div₀,map_pow,parameter_fieldX,parameter_fieldY,
    parameter_constant,Plane.Local.map_const,add_assoc] at he ⊢
  exact he

end Lang

end BinaryCircle.Weight.Divisors.Weierstrass
