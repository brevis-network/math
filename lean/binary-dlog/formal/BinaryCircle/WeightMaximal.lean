import BinaryCircle.WeightOrders
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# All ideals of a smooth affine Weierstrass curve

Over an algebraically closed field, Zariski's lemma makes every
maximal ideal the ideal of a geometric point. The explicit inverse
of that ideal allows one to divide off a point. Nakayama's lemma
makes this a strict enlargement of every nonzero proper ideal.
Noetherian induction gives existence of a factorization. Uniqueness
of the associated divisor is already proved in WeightOrders.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine
open scoped nonZeroDivisors Polynomial.Bivariate
open Polynomial

variable {k : Type*} [Field k] {W : Affine k}

private theorem const_mk (φ : W.CoordinateRing →ₐ[k] k) (a : k) :
    φ (CoordinateRing.mk W (C (C a))) = a := φ.commutes a

private theorem equation_residue (φ : W.CoordinateRing →ₐ[k] k) :
    W.Equation (φ (CoordinateRing.mk W (C X))) (φ (CoordinateRing.mk W Y)) := by
  have h : CoordinateRing.mk W W.polynomial = 0 := AdjoinRoot.mk_self
  have hh := congrArg φ h
  simp only [Affine.polynomial, map_sub, map_add, map_mul, map_pow, const_mk, map_zero] at hh
  rw [Affine.equation_iff]
  rw [add_mul,← add_assoc] at hh
  exact sub_eq_zero.mp hh

private theorem contains_point (φ : W.CoordinateRing →ₐ[k] k) [W.IsElliptic] :
    ∃ P : W.Point, P ≠ 0 ∧ integral P ≤ RingHom.ker φ := by
  let x := φ (CoordinateRing.mk W (C X))
  let y := φ (CoordinateRing.mk W Y)
  have h : W.Nonsingular x y := equation_iff_nonsingular.mp (equation_residue φ)
  refine ⟨.some x y h, Point.some_ne_zero h, Ideal.span_le.mpr ?_⟩
  intro z hz
  rcases (Set.mem_insert_iff.mp hz) with he|he
  · rw [he]
    change φ (CoordinateRing.XClass W x) = 0
    rw [CoordinateRing.XClass,map_sub,map_sub,map_sub,const_mk]
    exact sub_self _
  · rw [Set.mem_singleton_iff.mp he]
    change φ (CoordinateRing.YClass W (C y)) = 0
    rw [CoordinateRing.YClass,map_sub,map_sub,const_mk]
    exact sub_self _

theorem of_maximal (W : Affine k) [IsAlgClosed k] [W.IsElliptic]
    (I : Ideal W.CoordinateRing) (hI : I.IsMaximal) :
    ∃ P : W.Point, P ≠ 0 ∧ I = integral P := by
  let : Field (W.CoordinateRing ⧸ I) := Ideal.Quotient.field I
  let : Module.Finite k (W.CoordinateRing ⧸ I) :=
    finite_of_finite_type_of_isJacobsonRing k _
  let ψ : (W.CoordinateRing ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  obtain ⟨P,hP,h⟩ := contains_point (ψ.comp (Ideal.Quotient.mkₐ k I))
  refine ⟨P,hP,((integral_max hP).eq_of_le hI.ne_top ?_).symm⟩
  intro a ha
  have he : ψ (Ideal.Quotient.mk I a) = 0 := h ha
  exact Ideal.Quotient.eq_zero_iff_mem.mp (ψ.injective (he.trans (map_zero ψ).symm))

open FractionalIdeal in
theorem divide_point {I : Ideal W.CoordinateRing} {P : W.Point} (he : I ≤ integral P) :
    ∃ J : Ideal W.CoordinateRing, I = integral P * J := by
  have hx : (integral P : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = (ideal P).val :=
    integral_coe P
  have h : ((ideal P)⁻¹).val * (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≤ 1 := by
    calc
      _ ≤ ((ideal P)⁻¹).val * (integral P :
          FractionalIdeal W.CoordinateRing⁰ W.FunctionField) :=
        mul_right_mono ((coeIdeal_le_coeIdeal W.FunctionField).mpr he)
      _ = 1 := by rw [hx,Units.inv_mul]
  obtain ⟨J,hJ⟩ := le_one_iff_exists_coeIdeal.mp h
  refine ⟨J, (coeIdeal_inj (K := W.FunctionField)).mp ?_⟩
  rw [coeIdeal_mul,hJ,hx,← mul_assoc,Units.mul_inv,one_mul]

theorem strict_division {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {I M J : Ideal R} (hI : I ≠ ⊥) (hM : M ≠ ⊤) (he : I = M * J) : I < J := by
  refine lt_of_le_of_ne (he.le.trans Ideal.mul_le_right) ?_
  rintro rfl
  obtain ⟨r,hr,hr'⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul M I
    (IsNoetherian.noetherian _) he.le
  obtain ⟨x,hx,hx'⟩ := (Submodule.ne_bot_iff _).mp hI
  have h : r = 1 := mul_right_cancel₀ hx' ((hr' x hx).trans (one_mul x).symm)
  exact hM ((Ideal.eq_top_iff_one _).mpr (h ▸ hr))

theorem factor_ideal (W : Affine k) [IsAlgClosed k] [W.IsElliptic]
    (I : Ideal W.CoordinateRing) (hI : I ≠ ⊥) :
    ∃ s : Multiset W.Point, 0 ∉ s ∧ I = (s.map integral).prod := by
  revert hI
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    intro hI
    by_cases h : I = ⊤
    · exact ⟨0,by simp,by simp [h]⟩
    obtain ⟨M,hM,he⟩ := Ideal.exists_le_maximal I h
    obtain ⟨P,hP,rfl⟩ := of_maximal W M hM
    obtain ⟨J,hJ⟩ := divide_point he
    have ht := strict_division hI hM.ne_top hJ
    obtain ⟨s,hs,hs'⟩ := ih J ht (bot_lt_iff_ne_bot.mp (bot_le.trans_lt ht))
    refine ⟨P ::ₘ s, by simp [hP.symm,hs], ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, ← hs', hJ]

end BinaryCircle.Weight.Divisors.Weierstrass
