import BinaryCircle.Parameter
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Reading local multiplicity from the affine point ideal

In the completed local ring the point ideal generates the parameter,
and each different point ideal generates the whole ring. Thus the
order of the expansion of an affine function counts copies of this
point in any factorization of its principal ideal.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine PowerSeries

variable {K : Type*} [Field K]

/-- The order of a quotient is independent of its presentation. -/
def SeriesOrder (z : FractionRing (PowerSeries K)) (m : ℤ) : Prop :=
  ∃ a b : PowerSeries K, a ≠ 0 ∧ b ≠ 0 ∧
    z = algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) a /
      algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) b ∧
    (a.order.toNat : ℤ) - b.order.toNat = m

theorem SeriesOrder.unique {z : FractionRing (PowerSeries K)} {m n : ℤ}
    (hm : SeriesOrder z m) (hn : SeriesOrder z n) : m = n := by
  obtain ⟨a,b,ha,hb,he,rfl⟩ := hm
  obtain ⟨c,d,hc,hd,he',rfl⟩ := hn
  have hi := IsFractionRing.injective (PowerSeries K) (FractionRing (PowerSeries K))
  have hx := (div_eq_div_iff ((map_ne_zero_iff _ hi).mpr hb)
    ((map_ne_zero_iff _ hi).mpr hd)).mp (he.symm.trans he')
  rw [← map_mul,← map_mul] at hx
  have ho := congrArg (fun w : PowerSeries K => w.order.toNat) (hi hx)
  simp only [order_mul,ENat.toNat_add (order_eq_top.not.mpr ha) (order_eq_top.not.mpr hd),
    ENat.toNat_add (order_eq_top.not.mpr hc) (order_eq_top.not.mpr hb)] at ho
  omega

theorem SeriesOrder.of_pair {a b : PowerSeries K} {m n : ℕ}
    (ha : a.order = m) (hb : b.order = n) :
    SeriesOrder (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) a /
      algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) b) (m-n : ℤ) := by
  refine ⟨a,b,order_eq_top.not.mp ?_,order_eq_top.not.mp ?_,rfl,?_⟩
  · rw [ha]; simp
  · rw [hb]; simp
  · simp [ha,hb]

private theorem span_order_one {a : PowerSeries K} (ha : a.order = 1) :
    Ideal.span {a} = Ideal.span {X} := by
  have hn : a ≠ 0 := order_eq_top.not.mp (by rw [ha]; simp)
  have hu : IsUnit a.divXPowOrder := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    exact constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hn
  have he := X_pow_order_mul_divXPowOrder (f := a)
  rw [ha,ENat.toNat_one,pow_one] at he
  exact Ideal.span_singleton_eq_span_singleton.mpr (Associated.symm ⟨hu.unit,he⟩)

private theorem order_span_pow {a : PowerSeries K} {n : ℕ}
    (ha : Ideal.span {a} = Ideal.span {X} ^ n) : a.order = n := by
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_eq_span_singleton] at ha
  obtain ⟨u,hu⟩ := ha
  have h := congrArg order hu
  rwa [order_mul,order_zero_of_unit u.isUnit,add_zero,order_X_pow] at h

variable {W : Affine K} {P : W.Point} {hP : P ≠ 0}

namespace Parameter

variable (t : Parameter P hP)

theorem map_here : Ideal.map t.e (integral P) = Ideal.span {X} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap,Ideal.mem_span_singleton,X_dvd_iff,t.constant]
    exact RingHom.mem_ker.mp (by rw [ev_kernel]; exact ha)
  · obtain ⟨a,ha⟩ := t.linear
    rw [← span_order_one ha,Ideal.span_singleton_le_iff_mem]
    apply Ideal.mem_map_of_mem
    rw [← ev_kernel hP,RingHom.mem_ker,← t.constant]
    exact one_le_order_iff_constCoeff_eq_zero.mp ha.ge

variable [DecidableEq K]

theorem map_elsewhere (Q : W.Point) (hq : Q ≠ P) : Ideal.map t.e (integral Q) = ⊤ := by
  have hl : ¬ integral Q ≤ integral P := fun h => hq (integral_le hP h)
  obtain ⟨a,ha,hn⟩ := Set.not_subset.mp hl
  apply Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem t.e ha)
  rw [isUnit_iff_constantCoeff,t.constant,isUnit_iff_ne_zero,ne_eq,← RingHom.mem_ker,ev_kernel]
  exact hn

theorem map_prod (s : Multiset W.Point) :
    Ideal.map t.e (s.map integral).prod = Ideal.span {X} ^ s.count P := by
  induction s using Multiset.induction_on with
  | empty => simp [Ideal.one_eq_top,Ideal.map_top]
  | cons Q s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Ideal.map_mul,ih]
    by_cases hq : Q = P
    · subst Q
      rw [map_here,Multiset.count_cons_self,pow_succ']
    · rw [map_elsewhere t Q hq,← Ideal.one_eq_top,one_mul,Multiset.count_cons_of_ne (Ne.symm hq)]

theorem order_factor {a : W.CoordinateRing} {s : Multiset W.Point}
    (hs : Ideal.span {a} = (s.map integral).prod) : (t.e a).order = s.count P := by
  have h := t.map_prod s
  rw [← hs,Ideal.map_span,Set.image_singleton] at h
  exact order_span_pow h

theorem order_ratio {a b : W.CoordinateRing} {s r : Multiset W.Point}
    (hs : Ideal.span {a} = (s.map integral).prod)
    (hr : Ideal.span {b} = (r.map integral).prod) :
    SeriesOrder (t.field (algebraMap _ W.FunctionField a / algebraMap _ W.FunctionField b))
      ((s.count P : ℤ) - r.count P) := by
  rw [map_div₀,t.extend,t.extend]
  exact SeriesOrder.of_pair (t.order_factor hs) (t.order_factor hr)

end Parameter

end BinaryCircle.Weight.Divisors.Weierstrass
