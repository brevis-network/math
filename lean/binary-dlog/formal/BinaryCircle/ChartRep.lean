import BinaryCircle.ChartOrder
import BinaryCircle.GraphDivisor
import BinaryCircle.EvaluateAt

/-!
# Function-field divisors from the projective chart expansions

The denominator in the pullback of a linear form is the fiber at
infinity. In a bilinear form both denominator orders are subtracted.
Orders are computed in the fraction field, so the calculation allows
arbitrary overlap between the numerator zeros and the poles.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine FreeAbelianGroup
open Plane

variable {K : Type*} [Field K] {W : Affine K}

theorem SeriesOrder.ne_zero {z : FractionRing (PowerSeries K)} {m : ℤ}
    (h : SeriesOrder z m) : z ≠ 0 := by
  obtain ⟨a,b,ha,hb,rfl,_⟩ := h
  have hi := IsFractionRing.injective (PowerSeries K) (FractionRing (PowerSeries K))
  exact div_ne_zero ((map_ne_zero_iff _ hi).mpr ha) ((map_ne_zero_iff _ hi).mpr hb)

theorem finiteDiv_degree (s : Multiset W.Point) : deg₁ W.Point (finiteDiv s) = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [finiteDiv]
  | cons Q s ih =>
    rw [finiteDiv,Multiset.map_cons,Multiset.sum_cons,map_add,Multiset.card_cons]
    unfold finiteDiv at ih
    rw [ih,deg₁,lift_apply_of,Nat.cast_add,Nat.cast_one,add_comm]

section Fraction

variable {J L : Type*} [Field J] [Field L]
    {ι : K →+* J} {φ : J →+* L} {η : PowerSeries K →+* L}
    (hc : ∀ a, φ (ι a) = η (PowerSeries.C a))

include hc in
theorem cut_fraction (x : J) (a : K) (v : PowerSeries K × PowerSeries K)
    (hx : φ x = η v.1 / η v.2) (hn : η v.2 ≠ 0) :
    φ (x-ι a) = η (cutSeries (some a) v) / η v.2 := by
  rw [map_sub,hx,hc,cutSeries,map_sub,map_mul]
  field_simp

include hc in
theorem section_fraction (B : Raw K) (x y : J)
    (v w : PowerSeries K × PowerSeries K)
    (hx : φ x = η v.1 / η v.2) (hy : φ y = η w.1 / η w.2)
    (hn : η v.2 ≠ 0) (hm : η w.2 ≠ 0) :
    φ (form ι B x y) = η (Covers.section B v w) / η (v.2*w.2) := by
  simp only [form,Covers.section,map_add,map_mul,hx,hy,hc]
  field_simp

end Fraction

variable [DecidableEq K]

/-- The homogeneous local lifts used by the jet tests represent the
given rational function on the curve. -/
structure LiftedChart {E J L : Type*} [Zero E] [Field J] [Field L]
    (ι : K →+* J) (η : PowerSeries K →+* L) (τ : ∀ P : E, P ≠ 0 → (J →+* L))
    (D : Chart E K) (x : J) where
  lift : E → PowerSeries K × PowerSeries K
  coord : ∀ P, (D.jet P).Coord (lift P)
  constants : ∀ P hP a, τ P hP (ι a) = η (PowerSeries.C a)
  ratio : ∀ P hP, τ P hP x = η (lift P).1 / η (lift P).2

abbrev ChartFunction (t : ∀ P : W.Point, ∀ hP : P ≠ 0, Parameter P hP)
    (D : Chart W.Point K) (x : W.FunctionField) :=
  LiftedChart (coefficient W) (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)))
    (fun P hP => (t P hP).field) D x

namespace ChartFunction

variable {t : ∀ P : W.Point, ∀ hP : P ≠ 0, Parameter P hP}
  {D D' : Chart W.Point K} {x y : W.FunctionField}
  (X : ChartFunction t D x) (Y : ChartFunction t D' y)

theorem denominator (P : W.Point) :
    algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) (X.lift P).2 ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (D.cut_ne P none (X.coord P))

include X in
theorem cut_order (a : K) (P : W.Point) (hP : P ≠ 0) :
    SeriesOrder ((t P hP).field (x-coefficient W a))
      ((D.multiplicity P (some a) : ℤ) - D.multiplicity P none) := by
  rw [cut_fraction (X.constants P hP) x a (X.lift P) (X.ratio P hP) (X.denominator P)]
  exact SeriesOrder.of_pair (D.order_cut P (some a) (X.coord P)) (D.order_cut P none (X.coord P))

theorem section_order (B : Raw K) (P : W.Point) (hP : P ≠ 0) {m : ℕ}
    (hs : (Covers.section B (X.lift P) (Y.lift P)).order = m) :
    SeriesOrder ((t P hP).field (form (coefficient W) B x y))
      ((m : ℤ) - D.multiplicity P none - D'.multiplicity P none) := by
  rw [section_fraction (X.constants P hP) B x y (X.lift P) (Y.lift P) (X.ratio P hP)
    (Y.ratio P hP) (X.denominator P) (Y.denominator P)]
  have h₁ : (X.lift P).2.order = D.multiplicity P none := D.order_cut P none (X.coord P)
  have h₂ : (Y.lift P).2.order = D'.multiplicity P none := D'.order_cut P none (Y.coord P)
  have hd : ((X.lift P).2 * (Y.lift P).2).order =
      ↑(D.multiplicity P none + D'.multiplicity P none) := by
    rw [PowerSeries.order_mul,h₁,h₂,Nat.cast_add]
  rw [sub_sub,← Nat.cast_add]
  exact SeriesOrder.of_pair hs hd

variable [IsAlgClosed K] [W.IsElliptic]

include X in
theorem fiber (P₀ : W.Point) (hp : P₀ ≠ 0) (a : K) (U V : W.Point)
    (hu : direction (D.jet U).value = some a) (hv : direction (D.jet V).value = none) :
    Principal Rep (x-coefficient W a)
      (of U + of (D.mate U) - (of V + of (D.mate V))) := by
  have hn : x-coefficient W a ≠ 0 :=
    (map_ne_zero_iff _ (t P₀ hp).field.injective).mp (X.cut_order a P₀ hp).ne_zero
  refine ⟨Units.mk0 _ hn,rfl,(parameter_criterion t _ _).mpr ⟨?_,?_⟩⟩
  · simp only [map_sub,map_add,deg₁,lift_apply_of,sub_self]
  · intro P hP
    rw [map_sub,← D.multiplicity_coeff P U (some a) hu,← D.multiplicity_coeff P V none hv]
    exact X.cut_order a P hP

theorem plane (B : Raw K) (s : Multiset W.Point) (hs : s.card = 4)
    (hm : ∀ P, (Covers.section B (X.lift P) (Y.lift P)).order = s.count P)
    (U V : W.Point) (hu : direction (D.jet U).value = none)
    (hv : direction (D'.jet V).value = none)
    (z : W.FunctionFieldˣ) (hz : z.val = form (coefficient W) B x y) :
    Rep z (finiteDiv s - (of U + of (D.mate U)) - (of V + of (D'.mate V))) := by
  apply (parameter_criterion t _ _).mpr
  constructor
  · rw [map_sub,map_sub,finiteDiv_degree,hs,map_add,map_add,deg₁,
      lift_apply_of,lift_apply_of,lift_apply_of,lift_apply_of]
    decide
  · intro P hP
    rw [hz,map_sub,map_sub,finiteDiv_coeff,← D.multiplicity_coeff P U none hu,
      ← D'.multiplicity_coeff P V none hv]
    exact X.section_order Y B P hP (hm P)

end ChartFunction

end BinaryCircle.Weight.Divisors.Weierstrass
