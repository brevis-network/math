import BinaryKummer.Orthogonality
import BinaryKummer.Polar

/-!
# The affine-line equations for binary Kummer logarithms

Fix a direction i. The trace-one affine line has exactly one point in
each direction except its parallel direction. The polynomial of these
q points, evaluated at θ, leaves a constant multiple of θ+u(i).
Character orthogonality turns the resulting log identity into (4).
-/

namespace BinaryKummer.Affine

open Polynomial
open BinaryKummer.Geometry

variable {F K U L R : Type*} [Field F] [Field K] [CommGroup U]
    [Field L] [CommRing R] {q : ℕ} {A : Circle F K U q} {c : Fˣ}

section Line

variable [Fintype F] [Fintype K] [Fintype U]

/-- Normalization of the trace functional. Its argument v below uses
the reciprocal parameter so that the coordinate is X rather than Y. -/
def normal (A : Circle F K U q) (c : Fˣ) (i : U) : K :=
  (A.e ((c:F)⁻¹)*A.u i⁻¹ + A.e (c:F)*A.u i) /
    A.e ((c:F) * (tau (c:F))^2)

variable [CharP F 2] [CharP K 2]

theorem normal_conj (H : Polar A) (c : Fˣ) (i : U) :
    (normal A c i)^q = normal A c i⁻¹ := by
  have hadd (x y : K) : (x+y)^q = x^q+y^q := by
    obtain ⟨k, _, hk⟩ := FiniteField.card F 2
    rw [← H.f_card, hk, add_pow_char_pow]
  unfold normal
  rw [div_pow,hadd,mul_pow,mul_pow,H.unit_conj,H.unit_conj,H.unit_conj,A.conj,A.conj]

theorem normal_eq (H : Polar A) (hc : c ≠ 1) (i : U) :
    normal A c i + A.e (c:F)^2 * (normal A c i)^q = A.u i⁻¹ := by
  have h := (map_ne_zero A.e).mpr (mul_ne_zero c.ne_zero (pow_ne_zero 2 (tau_ne hc)))
  rw [normal_conj H]
  unfold normal
  rw [inv_inv, ← mul_div_assoc, ← add_div, div_eq_iff h, map_mul,
    map_pow, tau, map_add, CharTwo.add_sq]
  have h₀ := Polar.unit_nz A c
  rw [map_inv₀]
  field_simp
  grind

theorem normal_ne (H : Polar A) (hc : c ≠ 1) (i : U) : normal A c i ≠ 0 := by
  intro hz
  have hp : 0 < q := H.f_card ▸ Fintype.card_pos (α:=F)
  have h := normal_eq H hc i
  rw [hz, zero_pow hp.ne', mul_zero, add_zero] at h
  exact Polar.unz A i⁻¹ h.symm

theorem normal_value (H : Polar A) (c : Fˣ) (i v : U) :
    normal A c i * A.u v⁻¹ + (normal A c i)^q * A.u v = A.e (A.X c i v / (c:F)) := by
  rw [normal_conj H]
  unfold normal
  rw [inv_inv,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
  rw [Circle.X, div_div, map_div₀, mul_comm (tau (c:F)^2) (c:F)]
  congr 1
  simp only [map_add,map_mul,A.tr_eq,div_eq_mul_inv,mul_inv_rev,map_inv,inv_inv]
  ring

variable [DecidableEq F]

abbrev Direction (A : Circle F K U q) (c : Fˣ) (i : U) :=
  {v : U // A.X c i v ≠ 0}

/-- The nonparallel directions are exactly q in number. -/
theorem direction_card (H : Polar A) (hc : c ≠ 1) (i : U) :
    Fintype.card (Direction A c i) = q := by
  obtain ⟨a,ha,hu⟩ := Orthogonality.unique_zero A H.f_card H.u_card hc i
  have h1 : Fintype.card {v : U // A.X c i v = 0} = 1 := by
    exact Fintype.card_eq_one_iff.mpr ⟨⟨a,ha⟩, fun v => Subtype.ext (hu v.val v.property)⟩
  unfold Direction
  rw [Fintype.card_subtype_compl (fun v => A.X c i v = 0), h1, H.u_card]
  omega

def radius (i : U) (v : Direction A c i) : Fˣ :=
  Units.mk0 ((c:F) / A.X c i v.val) (div_ne_zero c.ne_zero v.property)

def point (i : U) (v : Direction A c i) : K :=
  A.e ((radius i v).val) * A.u v.val⁻¹

omit [CharP F 2] [DecidableEq F] in
theorem point_injective (H : Polar A) (c : Fˣ) (i : U) :
    Function.Injective (point (A:=A) (c:=c) i) := by
  intro v w h
  have p := H.radial_injective (a₁ := (radius i v,v.val⁻¹))
    (a₂ := (radius i w,w.val⁻¹)) h
  exact Subtype.ext (inv_injective (congrArg Prod.snd p))

omit [DecidableEq F] in
theorem point_trace (H : Polar A) (i : U) (v : Direction A c i) :
    normal A c i * point i v + (normal A c i)^q * (point i v)^q = 1 := by
  unfold point
  rw [mul_pow, H.unit_conj, A.conj, inv_inv, mul_left_comm, mul_left_comm ((normal A c i)^q),
    ← mul_add, normal_value H, ← map_mul]
  have hv : (radius i v).val * (A.X c i v.val / (c:F)) = 1 := by
    change (c:F) / A.X c i v.val * (A.X c i v.val / (c:F)) = 1
    rw [div_mul_div_comm, mul_comm (c:F), div_self (mul_ne_zero v.property c.ne_zero)]
  rw [hv,map_one]

end Line

section Product

variable [CharP L 2]

/-- A monic affine q-polynomial is the product of its q distinct linear
factors. This proof also verifies the evaluation identity at any argument. -/
theorem line_product {I : Type*} [Fintype I] (hq : 1 < q)
    (hI : Fintype.card I = q) (a b : L) (w : I → L) (hi : Function.Injective w)
    (hr : ∀ i, (w i)^q + (a * w i + b) = 0) (x : L) :
    ∏ i, (x + w i) = x^q + (a*x + b) := by
  have hl : (C a * X + C b).natDegree ≤ 1 := by
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le a X).trans (le_of_eq natDegree_X)) (by simp))
  have me : (X^q + (C a * X + C b) : L[X]) = ∏ i, (X - C (w i)) := by
    apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C w _)
      (monic_X_pow_add (lt_of_le_of_lt (degree_le_of_natDegree_le hl)
        (by exact_mod_cast hq)))
    · apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hi)
      intro i
      rw [dvd_iff_isRoot, IsRoot.def, eval_add, eval_pow, eval_X, eval_add,
          eval_mul, eval_C, eval_X, eval_C, hr]
    · rw [natDegree_finsetProd_X_sub_C_eq_card,Finset.card_univ,hI]
      exact (natDegree_add_le _ _).trans (max_le
        (le_of_eq (natDegree_X_pow q)) (hl.trans hq.le))
  simpa only [eval_prod,eval_sub,eval_pow,eval_X,eval_C,eval_mul,eval_add,CharTwo.sub_eq_add]
    using (congrArg (eval x) me).symm

variable [Fintype F] [Fintype K] [Fintype U] [DecidableEq F]
  [CharP F 2] [CharP K 2] {χ : F →*₀ R} {ε : R} {f : K →+* L} {θ : L} {log : L → R}

theorem affine_product (H : Polar A) (D : LogData A c χ ε f θ log)
    (hc : c ≠ 1) (i : U) :
    (∏ v : Direction A c i, (θ + f (point i v))) =
      f ((A.u i⁻¹) / (normal A c i)^q) * (θ + f (A.u i)) := by
  have hq : 1 < q := H.f_card ▸ Fintype.one_lt_card
  have hn := pow_ne_zero q (normal_ne H hc i)
  let a := normal A c i / (normal A c i)^q
  let b := 1 / (normal A c i)^q
  have hr (v : Direction A c i) :
      (f (point i v))^q + (f a * f (point i v) + f b) = 0 := by
    rw [← map_pow, ← map_mul, ← map_add, ← map_add, map_eq_zero]
    have he := point_trace H i v
    unfold a b
    rw [div_mul_eq_mul_div, ← add_div, CharTwo.add_eq_zero, eq_div_iff hn,
      mul_comm, ← he]
    grind
  rw [line_product hq (direction_card H hc i) (f a) (f b) (fun v => f (point i v))
      (f.injective.comp (point_injective H c i)) hr θ, D.θq]
  have he : (A.e (c:F))^2 + a = (A.u i⁻¹) / (normal A c i)^q := by
    unfold a
    rw [add_div', div_left_inj' hn,add_comm, normal_eq H hc]
    exact hn
  have hm : ((A.u i⁻¹) / (normal A c i)^q) * A.u i = b := by
    rw [div_mul_eq_mul_div, ← map_mul, inv_mul_cancel, map_one]
  rw [mul_add, ← map_mul, hm]
  rw [← he, map_add,map_pow]
  ring

theorem log_line (H : Polar A) (D : LogData A c χ ε f θ log)
    (hc : c ≠ 1) (i : U) :
    (∑ v : Direction A c i, log (θ + f (point i v))) =
      log (θ + f (A.u i)) := by
  have hn := div_ne_zero (Polar.unz A i⁻¹) (pow_ne_zero q (normal_ne H hc i))
  rw [← D.log_prod Finset.univ (fun v : Direction A c i => θ + f (point i v))
    (fun v _ => D.out _), affine_product H D hc i,
    D.add _ _ ((map_ne_zero f).mpr hn) (D.out _), D.trivial _ hn, zero_add]

end Product

section Logarithms

variable [Fintype F] [Fintype K] [Fintype U] [DecidableEq F]
  [CharP F 2] [CharP K 2] [CharP L 2] {χ : F →*₀ R} {ε : R}
  {f : K →+* L} {θ : L} {log : L → R}

/-- The trace-one line yields a scalar multiple of each coordinate of
the transformed logarithm vector. -/
theorem line_equation (H : Polar A) (D : LogData A c χ ε f θ log)
    (hc : c ≠ 1) :
    (fun i => log (θ + f (A.u i))) =
    (χ c.val * ε) • (N A c χ).mulVec (fun i => log (θ + f (A.u i))) := by
  funext i
  change log (θ + f (A.u i)) =
    (χ c.val * ε) * ∑ v, χ ((A.X c i v)⁻¹) * log (θ + f (A.u v))
  rw [← log_line H D hc i, Finset.mul_sum]
  let g : U → R := fun v =>
    (χ c.val * ε) * (χ ((A.X c i v)⁻¹) * log (θ + f (A.u v)))
  have hz : ∑ v : {v : U // ¬ (A.X c i v ≠ 0)}, g v.val = 0 := by
    exact Finset.sum_eq_zero fun v _ => by
      simp [g, not_not.mp v.property]
  change _ = ∑ v, g v
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : U => A.X c i v ≠ 0) g, hz, add_zero]
  apply Fintype.sum_congr
  intro v
  rw [point, D.scale, D.inv]
  change χ ((c:F) / A.X c i v.val) * (ε * log (θ + f (A.u v.val))) = g v.val
  rw [div_eq_mul_inv,map_mul]
  unfold g
  ring

variable [DecidableEq U]

/-- Both simultaneous eigenvector equations (4). The commutative
coefficient ring need not be a field. -/
theorem eigen (H : Polar A) (D : LogData A c χ ε f θ log)
    (hc : c ≠ 1) (hs : (∑ a : Fˣ, χ a.val) = 0) (he : ε^2 = 1)
    (hh : χ (c⁻¹ : Fˣ).val ^ 2 = ε * (q:R)) :
    (P A c χ).mulVec (fun i => log (θ + f (A.u i))) =
      χ (c⁻¹ : Fˣ).val • (fun i => log (θ + f (A.u i))) ∧
    (N A c χ).mulVec (fun i => log (θ + f (A.u i))) =
      (ε * χ (c⁻¹ : Fˣ).val) • (fun i => log (θ + f (A.u i))) := by
  let p : U → R := fun i => log (θ + f (A.u i))
  let h := χ (c⁻¹ : Fˣ).val
  have hi : χ c.val * h = 1 := by
    unfold h
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,map_one]
  have hscl : (χ c.val * ε) * (q:R) = h := by
    rw [mul_assoc, ← hh, sq, ← mul_assoc]
    exact (congrArg (· * h) hi).trans (one_mul _)
  have hall : (ε*h) * (χ c.val * ε) = 1 := by
    rw [mul_comm ε h, mul_mul_mul_comm, ← sq, mul_comm h, hi, he, mul_one]
  have hp : p = (χ c.val * ε) • (N A c χ).mulVec p := line_equation H D hc
  constructor
  · change (P A c χ).mulVec p = h • p
    calc
      _ = (P A c χ).mulVec ((χ c.val * ε) • (N A c χ).mulVec p) :=
        congrArg (P A c χ).mulVec hp
      _ = h • p := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          Orthogonality.pn A χ H.f_card H.u_card hc hs, Matrix.smul_mulVec,
          Matrix.one_mulVec, ← mul_smul, hscl]
  · change (N A c χ).mulVec p = (ε*h) • p
    exact (show (ε*h) • p = (N A c χ).mulVec p from calc
      _ = (ε*h) • ((χ c.val * ε) • (N A c χ).mulVec p) :=
        congrArg ((ε*h) • ·) hp
      _ = _ := by rw [← mul_smul,hall,one_smul]).symm

end Logarithms

end BinaryKummer.Affine
