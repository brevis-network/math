import BinaryCircle.Projective
import BinaryCircle.PlaneDet
import BinaryHecke.PairedSum
import BinaryHecke.Torsion
import Mathlib.Tactic.Abel

/-!
# A rational double cover with a specified fiber sum

Halving the prescribed point sum gives a geometric translation of
the horizontal coordinate. Its Frobenius defect is a two-torsion
point. Translation by the nonzero such point interchanges zero and
infinity and sends the horizontal coordinate to its reciprocal times
the curve parameter. A quadratic-field projectivity cancels this defect.
-/

namespace BinaryCircle.Plane

open BinaryHecke BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] {q : ℕ}

theorem direction_smul [DecidableEq K] {a : K} (ha : a ≠ 0) (v : K × K) :
    direction (a • v) = direction v := by
  simp only [direction,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_eq_zero,or_iff_right ha,mul_div_mul_left _ _ ha]

theorem direction_bar [DecidableEq K] (hq : q ≠ 0) (v : K × K) :
    direction (bar q v) = frob q (direction v) := by
  by_cases hv : v.2 = 0
  · simp [direction,bar,frob,hv,zero_pow hq]
  · simp [direction,bar,frob,hv,pow_ne_zero q hv,div_pow]

namespace Mobius

/-- All four matrix entries lie in the quadratic extension. -/
def Quadratic (M : Mobius K) (q : ℕ) : Prop :=
  M.a^(q^2) = M.a ∧ M.b^(q^2) = M.b ∧ M.c^(q^2) = M.c ∧ M.d^(q^2) = M.d

def reciprocal (c : K) (hc : c ≠ 0) : Mobius K :=
  ⟨0,c,1,0,by simp [hc]⟩

theorem reciprocal_apply {c : K} (hc : c ≠ 0) (v : K × K) :
    (reciprocal c hc).apply v = (c*v.2,v.1) := by simp [reciprocal,apply]

/-- For `r²=c`, this matrix intertwines the reciprocal followed by
conjugation with ordinary conjugation on the projective line. -/
def descent (q : ℕ) (r z : K) (hr : r ≠ 0) (hz : z^q ≠ z) : Mobius K where
  a := z
  b := r*z^q
  c := 1
  d := r
  nz := by
    rw [mul_one,mul_comm z,sub_ne_zero]
    exact fun h => hz (mul_left_cancel₀ hr h).symm

variable {r z c : K}

theorem descent_quadratic (hr : r ≠ 0) (hz : z^q ≠ z)
    (hrq : r^q = r) (hzq : (z^q)^q = z) :
    (descent q r z hr hz).Quadratic q := by
  simp only [Quadratic,descent,sq q,pow_mul,mul_pow,hrq,hzq,one_pow,and_self]

theorem descent_apply [CharP K 2] (hp : ∃ m : ℕ, q = 2^m) (hc : c ≠ 0)
    (hr : r ≠ 0) (hz : z^q ≠ z) (hrq : r^q = r) (hzq : (z^q)^q = z)
    (hrc : r^2 = c) (v : K × K) :
    (descent q r z hr hz).apply ((reciprocal c hc).apply (bar q v)) =
      r • bar q ((descent q r z hr hz).apply v) := by
  rw [reciprocal_apply,← hrc]
  ext <;> simp only [apply,descent,bar,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Plane.add_pow hp,mul_pow,hrq,hzq,one_mul] <;> ring

end Mobius

variable [Algebra k K] [DecidableEq K] {A C : k}

/-- The coordinate of the double cover, defined at every geometric point. -/
def cover (M : Mobius K) (H U : Point K A C) : Option K :=
  direction (M.apply (abscissa (U-H)))

theorem cover_fiber (M : Mobius K) (H U V : Point K A C) {D : Point K A C}
    (h : 2 • H = D) :
    cover M H U = cover M H V ↔ V = U ∨ V = D-U := by
  rw [cover,cover,M.direction_eq_iff (abscissa_ne_zero _) (abscissa_ne_zero _),
    abscissa_eq_iff,sub_left_inj,neg_sub,sub_eq_sub_iff_add_eq_add,
    eq_sub_iff_add_eq,← h,two_nsmul,add_comm V,eq_comm (a := U) (b := V)]

section TwoTorsion
variable [CharP K 2]

omit [CharP K 2] in
private theorem neg_of_two {P : Point K A C} (h : 2 • P = 0) : -P = P := by
  rw [two_nsmul,add_eq_zero_iff_eq_neg] at h
  exact h.symm

/-- Translation by the unique nonzero two-torsion point on the whole
projective line, including the two exceptional input points. -/
theorem abscissa_translate (hc : algebraMap k K C ≠ 0)
    {W : Point K A C} (hw : W ≠ 0) (h₂ : 2 • W = 0) (P : Point K A C) :
    direction (abscissa (P+W)) =
      direction ((Mobius.reciprocal (algebraMap k K C) hc).apply (abscissa P)) := by
  have hx := (x_eq_zero_iff W).mpr h₂
  rw [Mobius.reciprocal_apply]
  by_cases hp : P = 0
  · simp [hp,abscissa_of_ne_zero hw,hx,direction]
  by_cases hpx : x P = 0
  · have he : P = W := by
      rcases pair _ _ hp hw (hpx.trans hx.symm) with h|h
      · exact h
      · exact h.trans (neg_of_two h₂)
    subst P
    rw [← two_nsmul,h₂,abscissa_zero,abscissa_of_ne_zero hw,hx]
    simp [direction]
  have hn : P+W ≠ 0 := by
    intro he
    have h := add_eq_zero_iff_eq_neg.mp he
    exact hpx (by rw [h,x_neg,hx])
  have ho : addOrderOf W = 2*1 := by rw [mul_one]; exact addOrderOf_eq_prime h₂ hw
  have hm := PairedSum.midpoint_translate W P (by decide : 0 < 1) ho hp hpx
  rw [one_smul] at hm
  simp [abscissa_of_ne_zero hp,abscissa_of_ne_zero hn,direction,hm,hpx]

end TwoTorsion

variable [Fintype k]

private theorem pi_nonzero {P : Point K A C} (hp : P ≠ 0) : π K A C P ≠ 0 := by
  have hi : Function.Injective (π K A C) :=
    WeierstrassCurve.Affine.Point.map_injective (W' := curve A C)
      (FiniteField.frobeniusAlgHom k K)
  exact fun he => hp (hi (he.trans (map_zero _).symm))

theorem abscissa_frob (P : Point K A C) :
    abscissa (π K A C P) = bar (Fintype.card k) (abscissa P) := by
  by_cases hp : P = 0
  · simp [hp,bar,zero_pow (Fintype.card_pos (α := k)).ne']
  · simp [abscissa_of_ne_zero hp,abscissa_of_ne_zero (pi_nonzero hp),bar,x_frob]

theorem half_defect (H : Point K A C) (h : π K A C (2 • H) = 2 • H) :
    2 • (π K A C H - H) = 0 := by
  rw [smul_sub,← map_nsmul,h,sub_self]

theorem two_torsion_fixed [CharP K 2] {W : Point K A C} (h : 2 • W = 0) :
    π K A C W = W := by
  by_cases hw : W = 0
  · rw [hw,map_zero]
  have hx := (x_eq_zero_iff W).mpr h
  have he : x (π K A C W) = x W := by rw [x_frob,hx,zero_pow Fintype.card_pos.ne']
  exact (pair _ _ (pi_nonzero hw) hw he).elim id fun h' => h'.trans (neg_of_two h)

/-- Every half of a rational point is defined over the quadratic extension. -/
theorem half_quadratic [CharP K 2] (H : Point K A C) (h : π K A C (2 • H) = 2 • H) :
    π K A C (π K A C H) = H := by
  have h₂ := half_defect H h
  have hw := two_torsion_fixed h₂
  rw [map_sub] at hw
  exact sub_left_inj.mp (hw.trans (by rw [← neg_of_two h₂,neg_sub]))

/-- A coordinate moved by Frobenius whenever the half is nonrational. -/
def parameter (H : Point K A C) : K :=
  if x H ^ Fintype.card k = x H then y H else x H

theorem parameter_fixed_iff (H : Point K A C) :
    parameter H ^ Fintype.card k = parameter H ↔ π K A C H = H := by
  unfold parameter
  split
  next hx =>
    constructor
    · intro hy
      cases H with
      | zero => exact map_zero _
      | some u v h =>
        rw [π,WeierstrassCurve.Affine.Point.map_some,
          WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx,hy⟩
    · intro he
      rw [← y_frob,he]
  next hx => exact iff_of_false hx (fun he => hx (by rw [← x_frob,he]))

theorem parameter_quadratic (H : Point K A C) (h : π K A C (π K A C H) = H) :
    (parameter H ^ Fintype.card k)^Fintype.card k = parameter H := by
  unfold parameter
  split
  · rw [← y_frob,← y_frob,h]
  · rw [← x_frob,← x_frob,h]

/-- Explicit matrix from a half-point. The square root of the curve
parameter is computed in the base field by powering. -/
def coverMatrix (H : Point K A C) (hc : C ≠ 0) : Mobius K :=
  if hz : parameter H ^ Fintype.card k = parameter H then Mobius.id K
  else Mobius.descent (Fintype.card k) (algebraMap k K (C^(Fintype.card k / 2)))
    (parameter H) ((map_ne_zero_iff _ (algebraMap k K).injective).mpr
      (pow_ne_zero _ hc)) hz

variable [CharP k 2] [CharP K 2]

/-- The matrix has quadratic coefficients and gives a cover defined over
the base field. The identity holds on the entire geometric point group. -/
theorem coverMatrix_spec (H : Point K A C) (hc : C ≠ 0)
    (h : π K A C (2 • H) = 2 • H) :
    (coverMatrix H hc).Quadratic (Fintype.card k) ∧
      ∀ U, cover (coverMatrix H hc) H (π K A C U) =
        frob (Fintype.card k) (cover (coverMatrix H hc) H U) := by
  have hq := (Fintype.card_pos (α := k)).ne'
  unfold coverMatrix
  split
  next hz =>
    have hfix := (parameter_fixed_iff H).mp hz
    refine ⟨by simp [Mobius.Quadratic,Mobius.id,zero_pow (pow_ne_zero 2 hq)],?_⟩
    intro U
    rw [cover,cover,Mobius.id_apply,Mobius.id_apply,← direction_bar hq,
      ← abscissa_frob,map_sub,hfix]
  next hz =>
    let r := algebraMap k K (C^(Fintype.card k / 2))
    have hr : r ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr (pow_ne_zero _ hc)
    have hrq : r^Fintype.card k = r := by unfold r; rw [← map_pow,FiniteField.pow_card]
    have hrc : r^2 = algebraMap k K C := by
      have hd : 2 ∣ Fintype.card k :=
        Nat.dvd_of_mod_eq_zero (FiniteField.even_card_of_char_two (ringChar.eq k 2))
      unfold r
      rw [← map_pow,← pow_mul,Nat.div_mul_cancel hd,FiniteField.pow_card]
    have hzq := parameter_quadratic H (half_quadratic H h)
    have hC : algebraMap k K C ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hc
    have hp : ∃ m : ℕ, Fintype.card k = 2^m := by
      obtain ⟨m,_,hm⟩ := FiniteField.card k 2
      exact ⟨m,hm⟩
    refine ⟨Mobius.descent_quadratic hr hz hrq hzq,?_⟩
    intro U
    let W := π K A C H - H
    have hw : W ≠ 0 := sub_ne_zero.mpr (mt (parameter_fixed_iff H).mpr hz)
    have he : π K A C U - H = π K A C (U-H) + W := by
      rw [map_sub]
      unfold W
      abel
    let M := Mobius.descent (Fintype.card k) r (parameter H) hr hz
    have htr := (M.direction_eq_iff (abscissa_ne_zero _)
      ((Mobius.reciprocal _ hC).apply_ne_zero (abscissa_ne_zero _))).mpr
      (abscissa_translate hC hw (half_defect H h) (π K A C (U-H)))
    change cover M H (π K A C U) = frob _ (cover M H U)
    rw [cover,cover,he,htr,abscissa_frob]
    unfold M
    rw [Mobius.descent_apply hp hC hr hz hrq hzq hrc,direction_smul hr,direction_bar hq]

/-- Existence of the double-cover data, with both fiber branches and
Frobenius compatibility certified on geometric points. -/
theorem exists_cover [IsAlgClosed K] (hc : C ≠ 0) (D : Point K A C)
    (hD : π K A C D = D) :
    ∃ (H : Point K A C) (M : Mobius K),
      2 • H = D ∧ π K A C (π K A C H) = H ∧ M.Quadratic (Fintype.card k) ∧
      (∀ U, cover M H (π K A C U) = frob (Fintype.card k) (cover M H U)) ∧
      (∀ U V, cover M H U = cover M H V ↔ V = U ∨ V = D-U) := by
  obtain ⟨H,hH⟩ : ∃ H, 2 • H = D := by
    by_cases hd : D = 0
    · exact ⟨0,by rw [smul_zero,hd]⟩
    · exact half_point hc D hd
  have h : π K A C (2 • H) = 2 • H := by rw [hH,hD]
  obtain ⟨hq,hf⟩ := coverMatrix_spec H hc h
  exact ⟨H,coverMatrix H hc,hH,half_quadratic H h,hq,hf,fun U V => cover_fiber _ H U V hH⟩

end BinaryCircle.Plane
