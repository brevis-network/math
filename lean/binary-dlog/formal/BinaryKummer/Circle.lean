import BinaryKummer.CircleCoord

/-!
# The true logarithms satisfy the Kummer circle equations

First expand the translated norm at the Kummer generator and use the
equation for its center. The same logarithm is a sum over polar coordinates
by complete splitting. The repeated-root term is the pair of corrections
in the definition of the matrix M.
-/

namespace BinaryKummer

open CircleSplit CircleCoord Matrix

namespace CircleCoord

variable {F K U L R : Type*} [Field F] [Field K] [CommGroup U] [Field L] [CommRing R]
  {q : ℕ} {A : Circle F K U q} {c : Fˣ} {χ : F →*₀ R} {ε : R}
  {f : K →+* L} {θ : L} {log : L → R}
  [CharP F 2] [CharP K 2] [CharP L 2] [Fintype F] [Fintype K] [Fintype U]

private theorem norm_scalar (x a z w d : L) (hw : w ≠ 0)
    (he : d*a+z = d*(w+w⁻¹)) :
    (d*x+z)*(x+a)+(z*a+d) = d*((x+w)*(x+w⁻¹)) := by
  calc
    _ = d*x^2 + (d*a+z)*x+d := by grind
    _ = _ := by rw [he]; field_simp; ring

/-- At θ the circle polynomial is λ times the product of the two
prescribed linear factors. -/
theorem norm_eval (P : Polar A) (D : LogData A c χ ε f θ log) (hc : c ≠ 1)
    (t : Fˣ) (i : U) :
    (θ+f (center A c t i))^(q+1) +
        f ((center A c t i)^(q+1) + (A.e c.val)^2) =
      f ((A.e c.val)^2) * ((θ + f (point A t i))*(θ + f (point A t⁻¹ i⁻¹))) := by
  have he := congrArg f (center_eq P hc t i)
  simp only [tau,map_add,map_mul,map_pow,map_inv₀] at he
  rw [pow_succ, add_q P, D.θq, map_add, map_pow, pow_succ _ q, map_pow,
    ← point_inv, map_inv₀]
  exact norm_scalar _ _ _ _ _ ((map_ne_zero f).mpr (point_ne _ _ _)) he

variable [DecidableEq F] [DecidableEq K]

omit [CharP L 2] in
/-- The simple-root contribution to the logarithm, before accounting
for the possible multiplicity q+1. -/
theorem polar_sum (P : Polar A) (D : LogData A c χ ε f θ log) (hc : c ≠ 1)
    (t : Fˣ) (i : U) :
    (∑ z : Kˣ, if ((z:K)+center A c t i)^(q+1) =
                    center A c t i^(q+1) + (A.e c.val)^2
       then log (θ+f z) else 0) =
      χ c.val * ((T A c χ t) *ᵥ (fun v => log (θ + f (A.u v)))) i := by
  let e : Fˣ × U ≃ Kˣ := (Equiv.prodCongr (Equiv.mulLeft c)
    (Equiv.refl U)).trans P.param
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [T,Matrix.of_apply,H,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  have ev : (e (b,v) : K) = point A (c*b) v := rfl
  simp only [ev, circle_iff P hc, ite_mul, mul_ite, zero_mul, mul_zero,
    show log (θ+f (point A (c*b) v)) =
      χ c.val * (χ b.val * log (θ+f (A.u v))) by
        rw [point,D.scale,Units.val_mul,map_mul,mul_assoc]]

end CircleCoord

namespace LogData

variable {F K U L R : Type*} [Field F] [Field K] [CommGroup U] [Field L] [CommRing R]
  {q : ℕ} {A : Circle F K U q} {c : Fˣ} {χ : F →*₀ R} {ε : R}
  {f : K →+* L} {θ : L} {log : L → R}
  [CharP F 2] [CharP K 2] [Fintype F] [Fintype K] [Fintype U]
  [DecidableEq F] [DecidableEq U]

private theorem j_value (p : U → R) (i : U) :
    ((J U R) *ᵥ p) i = p i⁻¹ := by
  simp [J,Matrix.mulVec,dotProduct,ite_mul]

variable [DecidableEq K]

theorem center_correction (D : LogData A c χ ε f θ log) (P : Polar A) (hc : c ≠ 1)
    (t : Fˣ) (i : U) :
    (if center A c t i^(q+1) = (A.e c.val)^2 then (q:R)*log (θ+f (center A c t i)) else 0)
      = χ c.val *
        (((if t=c then (q:R) • (1 : Matrix U U R) else 0) *ᵥ
            (fun v => log (θ+f (A.u v)))) i +
          ((if t=c⁻¹ then (q:R) • J U R else 0) *ᵥ
            (fun v => log (θ+f (A.u v)))) i) := by
  have hcc : c ≠ c⁻¹ := fun h => Geometry.tau_ne hc (CharTwo.add_eq_zero.mpr
    (by simpa only [Units.val_inv_eq_inv_val] using congrArg Units.val h))
  by_cases h : t=c
  · rw [if_pos ((center_norm P hc t i).mpr (.inl h)), h,center_c A hc,point,D.scale,
      if_pos rfl,if_neg hcc,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.zero_mulVec,
      Pi.zero_apply,add_zero,Pi.smul_apply,smul_eq_mul]
    ring
  rw [if_neg h,Matrix.zero_mulVec,Pi.zero_apply,zero_add]
  by_cases h' : t=c⁻¹
  · rw [if_pos ((center_norm P hc t i).mpr (.inr h')), h',center_cinv A hc,point,D.scale,
      if_pos rfl,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,j_value]
    ring
  rw [if_neg (mt (center_norm P hc t i).mp (not_or.mpr ⟨h,h'⟩)), if_neg h',
    Matrix.zero_mulVec,Pi.zero_apply,mul_zero]

variable [CharP L 2]

omit [DecidableEq K] in
theorem circle (D : LogData A c χ ε f θ log) (P : Polar A) (hc : c ≠ 1) (t : Fˣ) :
    (M (T A c χ) q c t) *ᵥ (fun v => log (θ+f (A.u v))) =
      μ χ (χ (c⁻¹).val) ε t • (fun v => log (θ+f (A.u v))) := by
  classical
  funext i
  have he := translated_log P D (center A c t i)
  rw [norm_eval P D hc, polar_sum P D hc, D.center_correction P hc,
    D.add _ _ ((map_ne_zero f).mpr (pow_ne_zero 2 (Polar.unit_nz A c)))
      (mul_ne_zero (D.out _) (D.out _)),D.trivial _ (pow_ne_zero 2 (Polar.unit_nz A c)),
    zero_add,D.add _ _ (D.out _) (D.out _),point,point,D.scale,D.scale,D.inv] at he
  have hcχ : χ (c⁻¹).val * χ c.val = 1 := by
    rw [← map_mul, ← Units.val_mul,inv_mul_cancel,Units.val_one,map_one]
  rw [M,Matrix.add_mulVec,Matrix.add_mulVec,Pi.add_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,μ,mul_assoc,add_mul,mul_comm ε (χ _),
    mul_assoc (χ (t⁻¹).val),he,← mul_add,← mul_assoc (χ (c⁻¹).val),hcχ,one_mul,add_assoc]

end LogData

end BinaryKummer
