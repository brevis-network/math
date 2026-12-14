import BinaryCircle.WeightPull

/-!
# The pullback order factor

An additive map of curves has a single order factor at all points.
Indeed at one good affine point the target regular functions pull back
to regular functions. The source order after pullback therefore factors
through the target order. Translating the two points transports this
identity to every point, including infinity. A single double pole of
the pulled-back horizontal coordinate proves that the factor is one.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve BinaryHecke BinaryHecke.Model BinaryCircle.Plane.Local FreeAbelianGroup
open scoped WeierstrassCurve.Affine

theorem order_factor {M : Type*} [AddCommGroup M] (v w : M →+ ℤ)
    (hv : ∃ x, v x = 1) (he : ∀ x, 0 ≤ v x → 0 ≤ w x) :
    ∃ e : ℤ, ∀ z, w z = v z * e := by
  obtain ⟨x,hx⟩ := hv
  have hzero (z : M) (hz : v z = 0) : w z = 0 := by
    have h₁ := he z hz.ge
    have h₂ := he (-z) (by rw [map_neg,hz,neg_zero])
    rw [map_neg] at h₂
    omega
  refine ⟨w x,fun z => ?_⟩
  have hh := hzero (z-v z • x) (by rw [map_sub,map_zsmul,smul_eq_mul,hx,mul_one,sub_self])
  rw [map_sub,map_zsmul,smul_eq_mul] at hh
  exact sub_eq_zero.mp hh

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {A C B : k}
  [CharP k 2] [CharP L 2] [IsAlgClosed L] [DecidableEq L]

local notation "W" => ((curve A C)⁄L)
local notation "V" => ((curve A B)⁄L)
local notation "FF" => Affine.FunctionField ((curve A C)⁄L)
local notation "GG" => Affine.FunctionField ((curve A B)⁄L)

omit [CharP k 2] [CharP L 2] in
theorem horizontal_origin [(W).IsElliptic] :
    coeff (0 : Point L A C) (divisor (vertical W 0)) = -2 := by
  have h : (W).Nonsingular 0 (algebraMap k L C) := by
    rw [← Affine.equation_iff_nonsingular,Model.equation_ext]
    simp [Kloosterman.eqn]
  have hn := Affine.Point.some_ne_zero h
  rw [(vertical_rep h).divisor_eq,map_sub,map_add,map_nsmul,
    coeff_point,coeff_point,coeff_point,if_neg (Ne.symm hn),if_neg (Ne.symm (neg_ne_zero.mpr hn)),
    if_pos rfl]
  decide

namespace Pulls

variable {p : Point L A C →+ Point L A B}
  {ρ : ((curve A B)⁄L).FunctionField →+* ((curve A C)⁄L).FunctionField}
  (H : Pulls p ρ) (hc : C ≠ 0) (hb : B ≠ 0)

include H hc hb in
theorem factors [(W).IsElliptic] [(V).IsElliptic] :
    ∃ e : ℤ, ∀ (U : Point L A C) (g : GGˣ),
      coeff U (divisor (Units.map ρ.toMonoidHom g)) = coeff (p U) (divisor g) * e := by
  let _ := infinite_points (L := L) A hc
  obtain ⟨s,hs,ha⟩ := H.2
  obtain ⟨R,hR⟩ := hs.exists_notMem
  obtain ⟨hr,hr',hrg⟩ := ha R (by simpa using hR)
  let M := Units.map ρ.toMonoidHom
  have hle (g : Additive GGˣ) :
      0 ≤ orders (p R) g → 0 ≤ (orders R).comp M.toAdditive g := by
    intro h
    obtain ⟨a,he⟩ := (regular_iff hr' g.toMul).mpr h
    exact regular_nonnegative hr (f := M g.toMul) (hrg _ _ he)
  obtain ⟨e,he⟩ := order_factor _ _ (Translation.one_order hb _ hr') hle
  refine ⟨e,?_⟩
  intro U g
  let T := U-R
  let h := Units.map (Translation.shift hb (p T)).toMonoidHom g
  have hm : M h = Units.map (Translation.shift hc T).toMonoidHom (M g) := by
    apply Units.ext
    exact (H.translate hc hb T g.val).symm
  have hv : coeff R (divisor (M h)) = coeff (p R) (divisor h) * e :=
    he (Additive.ofMul h)
  rw [hm,Translation.shift_divisor,shifted_coeff,show R+T = U from add_sub_cancel R U] at hv
  unfold h at hv
  rw [Translation.shift_divisor,shifted_coeff,← map_add,show R+T = U from add_sub_cancel R U] at hv
  exact hv

include H hc hb in
theorem orders_equal [(W).IsElliptic] [(V).IsElliptic] {P : Point L A C}
    (hP : p P = 0) (hpole : coeff P (divisor (Units.map ρ.toMonoidHom (vertical V 0))) = -2)
    (U : Point L A C) (g : GGˣ) :
    coeff U (divisor (Units.map ρ.toMonoidHom g)) = coeff (p U) (divisor g) := by
  obtain ⟨e,he⟩ := H.factors hc hb
  have h := he P (vertical V 0)
  rw [hP,horizontal_origin,hpole] at h
  rw [he,show e = 1 by omega,mul_one]

include H hc hb in
theorem velu_orders [(W).IsElliptic] [(V).IsElliptic] {d : ℕ}
    (Q : Point L A C) (hQ : addOrderOf Q = d) (hd : 4 < d) (hk : p Q = 0)
    (hx : ρ (fieldX V) = ∑ i ∈ Finset.range d, Translation.shift hc (i • Q) (fieldX W))
    (U : Point L A C) (g : GGˣ) :
    coeff U (divisor (Units.map ρ.toMonoidHom g)) = coeff (p U) (divisor g) :=
  H.orders_equal hc hb (P := -Q) (by rw [map_neg,hk,neg_zero])
    (velu_pole hc Q hQ hd _ hx) U g

end Pulls

theorem lang_orders [(W).IsElliptic] [Fintype k] {d q : ℕ} {ρ : FF →+* FF}
    (H : Pulls (π L A C - AddMonoidHom.id _) ρ) (hc : C ≠ 0)
    (Q : Point L A C) (hQ : addOrderOf Q = d) (hd : 4 < d)
    (hk : Fintype.card k = q) (hπ : π L A C Q = Q)
    (hx : ρ (fieldX W) =
      let X := fieldX W
      let Y := fieldY W
      let r := (Y^q+(Y+X))/(X^q+X)
      r^2+r+X^q+X+coefficient W (algebraMap k L A))
    (U : Point L A C) (g : FFˣ) :
    coeff U (divisor (Units.map ρ.toMonoidHom g)) = coeff (π L A C U - U) (divisor g) :=
  H.orders_equal hc hc (P := Q) (sub_eq_zero.mpr hπ)
    (lang_pole hc Q hQ hd hk hπ _ hx) U g

end BinaryCircle.Weight.Divisors.Weierstrass
