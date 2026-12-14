import BinaryCircle.ParameterRep
import BinaryCircle.JetSeries

/-!
# Orders of the sections defining a double-cover fiber

A linear form vanishing at a projective label has order one on an
ordinary sheet and order two at ramification. This calculation uses
the value and the first two coefficients of a projective lift and
applies also to the label at infinity.
-/

noncomputable section

namespace BinaryCircle.Plane

open PowerSeries

variable {K E : Type*} [Field K]

/-- A linear equation for a single point on the projective line. -/
def cut (x : Option K) (v : K × K) : K :=
  match x with
  | none => v.2
  | some a => v.1-a*v.2

def cutSeries (x : Option K) (v : PowerSeries K × PowerSeries K) : PowerSeries K :=
  match x with
  | none => v.2
  | some a => v.1-C a*v.2

theorem coeff_cut (x : Option K) (v : PowerSeries K × PowerSeries K) (n : ℕ) :
    coeff n (cutSeries x v) = cut x (Jet.pairCoeff n v) := by
  cases x <;> simp only [cutSeries,cut,Jet.pairCoeff,map_sub,coeff_C_mul]

variable [DecidableEq K]

theorem cut_zero (x : Option K) {v : K × K} (hv : v ≠ 0) :
    cut x v = 0 ↔ direction v = x := by
  cases x with
  | none => simp [cut,direction]
  | some a =>
    by_cases h : v.2 = 0
    · have hn : v.1 ≠ 0 := fun e => hv (Prod.ext e h)
      simp [cut,direction,h,hn]
    · simp [cut,direction,h,sub_eq_zero,div_eq_iff h]

theorem cut_tangent {v : K × K} (hv : v ≠ 0) (w : K × K) :
    cut (direction v) w = 0 ↔ detPair v w = 0 := by
  by_cases h : v.2 = 0
  · have hn : v.1 ≠ 0 := fun e => hv (Prod.ext e h)
    simp [cut,direction,detPair,h,hn]
  rw [direction,if_neg h,cut,detPair,sub_eq_zero,sub_eq_zero,div_mul_eq_mul_div,
    eq_div_iff h,mul_comm w.1,eq_comm]

namespace Chart

variable [DecidableEq E] (D : Chart E K)

def multiplicity (P : E) (x : Option K) : ℕ :=
  if direction (D.jet P).value = x then if P = D.mate P then 2 else 1 else 0

theorem order_cut (P : E) (x : Option K) {v : PowerSeries K × PowerSeries K}
    (hv : (D.jet P).Coord v) :
    (cutSeries x v).order = D.multiplicity P x := by
  rw [multiplicity]
  by_cases h : direction (D.jet P).value = x
  · rw [if_pos h,← h]
    have hz : coeff 0 (cutSeries (direction (D.jet P).value) v) = 0 := by
      rw [coeff_cut,hv.zero,cut_zero _ (D.nz P)]
    have hl : coeff 1 (cutSeries (direction (D.jet P).value) v) = 0 ↔ P = D.mate P := by
      rw [coeff_cut,hv.one,cut_tangent (D.nz P),D.ram]
    by_cases hm : P = D.mate P
    · rw [if_pos hm,order_eq_nat]
      refine ⟨?_,?_⟩
      · rw [coeff_cut,hv.two,ne_eq,cut_tangent (D.nz P)]
        exact (D.branch P hm).2
      · intro i hi
        interval_cases i
        · exact hz
        · exact hl.mpr hm
    · rw [if_neg hm,order_eq_nat]
      exact ⟨hl.not.mpr hm,fun i hi => by rw [show i = 0 by omega]; exact hz⟩
  · rw [if_neg h,order_eq_nat]
    exact ⟨by rw [coeff_cut,hv.zero,ne_eq,cut_zero _ (D.nz P)]; exact h,fun _ j => by omega⟩

theorem cut_ne (P : E) (x : Option K) {v : PowerSeries K × PowerSeries K}
    (hv : (D.jet P).Coord v) : cutSeries x v ≠ 0 := by
  rw [ne_eq,← order_eq_top,order_cut D P x hv]
  simp

theorem multiplicity_pair (P Q : E) (x : Option K) (hx : direction (D.jet Q).value = x) :
    (D.multiplicity P x : ℤ) =
      (if P = Q then 1 else 0) + (if P = D.mate Q then 1 else 0) := by
  have hp : direction (D.jet P).value = x ↔ P = Q ∨ P = D.mate Q := by
    rw [← hx,eq_comm,direction_eq_iff (D.nz Q) (D.nz P),D.pair]
  rw [multiplicity]
  by_cases he : P = Q
  · subst Q
    rw [if_pos hx,if_pos rfl]
    split <;> norm_num
  by_cases hm : P = D.mate Q
  · have h : direction (D.jet P).value = x := hp.mpr (Or.inr hm)
    have ht : Q = D.mate P :=
      ((D.pair P Q).mp ((direction_eq_iff (D.nz P) (D.nz Q)).mp (h.trans hx.symm))).resolve_left
        (Ne.symm he)
    rw [if_pos h,if_neg he,if_pos hm,if_neg (show P ≠ D.mate P by rw [← ht]; exact he)]
    norm_num
  · rw [if_neg (mt hp.mp (not_or.mpr ⟨he,hm⟩)),if_neg he,if_neg hm]
    norm_num

theorem multiplicity_coeff (P Q : E) (x : Option K) (hx : direction (D.jet Q).value = x) :
    (D.multiplicity P x : ℤ) =
      FreeAbelianGroup.coeff P (FreeAbelianGroup.of Q + FreeAbelianGroup.of (D.mate Q)) := by
  rw [D.multiplicity_pair P Q x hx,map_add,
    Weight.Divisors.Weierstrass.coeff_point,Weight.Divisors.Weierstrass.coeff_point]

end Chart

end BinaryCircle.Plane
