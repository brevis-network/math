import BinaryKummer.CircleSplit
import BinaryKummer.Geometry

/-!
# The center and the polar equation of a Kummer circle

Only the small field F and its quadratic extension K occur here.
-/

namespace BinaryKummer.CircleCoord

open BinaryKummer.CircleSplit
open BinaryKummer.Geometry

variable {F K U : Type*} [Field F] [Field K] [CommGroup U] {q : ℕ}

def point (A : Circle F K U q) (t : Fˣ) (i : U) : K := A.e t.val * A.u i

theorem point_ne (A : Circle F K U q) (t : Fˣ) (i : U) : point A t i ≠ 0 :=
  mul_ne_zero (Polar.unit_nz A t) (Polar.unz A i)

theorem point_inv (A : Circle F K U q) (t : Fˣ) (i : U) :
    (point A t i)⁻¹ = point A t⁻¹ i⁻¹ := by
  rw [point,point,Units.val_inv_eq_inv_val,map_inv₀,map_inv,mul_inv]

def center (A : Circle F K U q) (c t : Fˣ) (i : U) : K :=
  ((A.e c.val)^2 * tau (point A t i) + tau (point A t i⁻¹)) /
    tau (A.e c.val)^2

variable [Fintype F] [Fintype K] [Fintype U] {A : Circle F K U q} {c : Fˣ}

theorem point_conj (P : Polar A) (t : Fˣ) (i : U) :
    point A t i ^ q = point A t i⁻¹ := by
  rw [point,point,mul_pow,P.unit_conj,A.conj]

variable [CharP F 2] [CharP K 2]

theorem tau_conj (P : Polar A) (x : K) : tau x ^ q = tau (x^q) := by
  rw [tau,tau,add_q P,inv_pow]

theorem center_conj (P : Polar A) (c t : Fˣ) (i : U) :
    center A c t i ^ q =
      ((A.e c.val)^2 * tau (point A t i⁻¹) + tau (point A t i)) /
        tau (A.e c.val)^2 := by
  rw [center,div_pow,add_q P,mul_pow,pow_right_comm,P.unit_conj,
    tau_conj P,point_conj P,tau_conj P,point_conj P,inv_inv,
    pow_right_comm,tau_conj P,P.unit_conj]

omit [CharP K 2] [Fintype F] [Fintype K] [Fintype U] in
theorem trace_ne (A : Circle F K U q) (hc : c ≠ 1) : tau (A.e c.val) ≠ 0 := by
  rw [← map_tau]
  exact (map_ne_zero A.e).mpr (tau_ne hc)

omit [CharP F 2] [Fintype F] [Fintype K] [Fintype U] in
private theorem center_scalar {s : K} (hs : s ≠ 0) (ht : tau s ≠ 0) (x y : K) :
    s^2 * ((s^2 * x+y) / tau s ^ 2) + (s^2 * y+x)/tau s ^ 2 = s^2 * x := by
  field_simp
  rw [tau, CharTwo.add_sq]
  field_simp
  grind

/-- The linear equation for the center, cleared of the factor λ⁻¹. -/
theorem center_eq (P : Polar A) (hc : c ≠ 1) (t : Fˣ) (i : U) :
    (A.e c.val)^2 * center A c t i + center A c t i ^ q =
    (A.e c.val)^2 * tau (point A t i) := by
  rw [center_conj P,center]
  exact center_scalar (Polar.unit_nz A c) (trace_ne A hc) _ _

omit [CharP F 2] [CharP K 2] [Fintype F] [Fintype K] [Fintype U] in
private theorem trace_scalar (r x y z : K)
    (hr : r ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (_ht : tau r ≠ 0) :
    (r^2 * tau (x*y) + tau (x*y⁻¹)) / tau r^2 * z⁻¹
    + (r^2 * tau (x*y⁻¹) + tau (x*y)) / tau r^2 * z =
    r * (x * ((r * tau (y/z) + r⁻¹ * tau (y*z)) / tau r^2)
        + ((r * tau (y*z) + r⁻¹ * tau (y/z)) / tau r^2)/x) := by
  simp only [tau] at *
  field_simp
  ring

theorem center_trace (P : Polar A) (hc : c ≠ 1) (t : Fˣ) (i v : U) :
    center A c t i * (A.u v)⁻¹ + center A c t i^q * A.u v =
    A.e c.val * A.e (jac t (A.X c i v) (A.Y c i v)) := by
  rw [center_conj P,center,jac,Y_formula,Circle.X]
  simp only [point,map_pow,map_add,map_div₀,map_mul,map_inv₀,trace_map,map_tau,
    map_inv,map_div]
  exact trace_scalar _ _ _ _ (Polar.unit_nz A c) (Polar.unit_nz A t) (Polar.unz A i)
    (Polar.unz A v) (trace_ne A hc)

/-- In radial coordinates, testing membership in the translated circle
is equivalent to the trace test in the matrix definition. -/
theorem circle_iff (P : Polar A) (hc : c ≠ 1) (t b : Fˣ) (i v : U) :
    (point A (c*b) v + center A c t i)^(q+1) = center A c t i^(q+1)+(A.e c.val)^2
    ↔ tau b.val = jac t (A.X c i v) (A.Y c i v) := by
  have hs := Polar.unit_nz A c
  have hb := Polar.unit_nz A b
  have hv := Polar.unz A v
  have hk := center_trace P hc t i v
  rw [← A.e.injective.eq_iff, map_tau]
  rw [pow_succ,add_q P,point_conj P,pow_succ]
  simp only [point,Units.val_mul,map_mul,map_inv]
  let r := A.e c.val
  let x := A.e b.val
  let z := A.u v
  let a := center A c t i
  have e :
      (r*x*z⁻¹ + a^q)*(r*x*z+a) =
        a^q*a + r^2*x^2 + r*x*(a*z⁻¹ + a^q*z) := by
    have h : z ≠ 0 := hv
    field_simp
    ring
  rw [e]
  change a*z⁻¹ + a^q*z = r * _ at hk
  rw [hk, add_assoc, add_right_inj, ← CharTwo.add_eq_zero]
  have hr : r ≠ 0 := hs
  have hx : x ≠ 0 := hb
  rw [show r^2*x^2 + r*x*(r * A.e (jac t (A.X c i v) (A.Y c i v))) + r^2 =
    (r^2*x) * (tau x + A.e (jac t (A.X c i v) (A.Y c i v))) by
      unfold tau
      field_simp
      ring]
  rw [mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero _ hr) hx),CharTwo.add_eq_zero]

omit [Fintype F] [Fintype K] [Fintype U] in
theorem center_c (A : Circle F K U q) (hc : c ≠ 1) (i : U) :
    center A c c i = point A c i := by
  have hs := Polar.unit_nz A c
  have hv := Polar.unz A i
  have ht := trace_ne A hc
  simp only [center,point,map_inv]
  field_simp
  simp only [tau,CharTwo.add_sq]
  field_simp
  grind

omit [Fintype F] [Fintype K] [Fintype U] in
theorem center_cinv (A : Circle F K U q) (hc : c ≠ 1) (i : U) :
    center A c c⁻¹ i = point A c i⁻¹ := by
  rw [← center_c A hc,center,center]
  simp only [← point_inv, inv_inv, tau_inv]
  rw [← tau_inv (point A c⁻¹ i),point_inv,inv_inv]

/-- No other parameter can give a zero-radius circle. -/
theorem center_norm (P : Polar A) (hc : c ≠ 1) (t : Fˣ) (i : U) :
    (center A c t i)^(q+1) = (A.e c.val)^2 ↔ t=c ∨ t=c⁻¹ := by
  constructor
  · intro hn
    have hc2 := pow_ne_zero 2 (Polar.unit_nz A c)
    have ha : center A c t i ≠ 0 := by
      intro hz
      exact hc2 (by rw [← hn,hz,zero_pow (Nat.succ_ne_zero _)])
    have ht := center_eq P hc t i
    have hq : center A c t i ^ q = (A.e c.val)^2 * (center A c t i)⁻¹ := by
      rw [← hn,pow_succ,mul_assoc,mul_inv_cancel₀ ha,mul_one]
    rw [hq, ← mul_add, mul_right_inj' hc2] at ht
    rcases (tau_eq_iff ha (point_ne A t i)).mp ht with h|h
    · left
      rw [h,point,P.radial_norm] at hn
      exact Units.ext (A.e.injective (frobenius_inj K 2 hn))
    · right
      rw [h,point_inv,point,P.radial_norm] at hn
      exact inv_eq_iff_eq_inv.mp (Units.ext (A.e.injective (frobenius_inj K 2 hn)))
  · rintro (rfl|rfl)
    · rw [center_c A hc,point,P.radial_norm]
    · rw [center_cinv A hc,point,P.radial_norm]

end BinaryKummer.CircleCoord
