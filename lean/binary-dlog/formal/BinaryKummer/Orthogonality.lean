import BinaryKummer.MatrixBasic
import BinaryKummer.Geometry

/-!
# Character orthogonality on the norm-one circle

The determinant of a pair of coordinate rows factors into two nonzero
traces whenever the rows and columns are distinct. The ratio between
two different rows therefore parametrizes the projective line exactly
once, including the point at infinity. This gives the matrix identity
(3) over a commutative ring, without dividing by its group order.
-/

namespace BinaryKummer.Orthogonality

open BinaryKummer.Geometry

variable {F K U R : Type*} [Field F] [Field K] [CommGroup U] [CommRing R]
  {q : ℕ} (A : Circle F K U q) {c : Fˣ}

section Coordinates

variable [CharP K 2]

theorem trace_div_ne {i j : U} (h : i ≠ j) : A.tr (i/j) ≠ 0 := by
  intro he
  have x : A.u (i/j) = A.u (i/j)⁻¹ := by
    have hk := A.tr_eq (i/j)
    rw [he,map_zero] at hk
    exact CharTwo.add_eq_zero.mp hk.symm
  have hs : (i/j)^2 = (1:U)^2 := by
    rw [sq, one_pow, ← mul_inv_cancel (i/j)]
    exact congrArg (fun z => i/j * z) (A.inj x)
  exact h (div_eq_one.mp (unit_sq_inj A.u A.inj hs))

/-- A rank-two expression for the numerator of the trace coordinate. -/
theorem coord_linear (c : Fˣ) (i a : U) :
    A.e ((c:F) * A.tr (i/a) + (c:F)⁻¹ * A.tr (i*a)) =
    A.e (A.tr i) * (A.e (tau (c:F)) * A.u a + A.e ((c:F)⁻¹) * A.e (A.tr a)) +
      A.e (tau (c:F)) * A.u i * A.e (A.tr a) := by
  have h : A.tr (i*a) = A.tr i * A.tr a + A.tr (i/a) := by
    rw [trace_prod A i a]
    apply A.e.injective
    rw [map_add, map_add]
    grind
  rw [h,map_add,map_mul,map_mul,map_add,map_mul,trace_div_linear]
  rw [tau,map_add]
  ring

private theorem factored {L : Type*} [Field L] [CharP L 2] (x y z w u v a b c d : L) :
    (x * (c * a + d * z) + c * u * z) * (y * (c * b + d * w) + c * v * w) +
    (x * (c * b + d * w) + c * u * w) * (y * (c * a + d * z) + c * v * z) =
    c ^ 2 * (x * v + y * u) * (z * b + w * a) := by
  grind

variable [CharP F 2]

theorem minor (hc : c ≠ 1) (i j a b : U) :
    A.X c i a * A.X c j b + A.X c i b * A.X c j a =
    A.tr (i/j) * A.tr (a/b) / (tau (c:F))^2 := by
  unfold Circle.X
  have ht := tau_ne hc
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
  have ht2 := pow_ne_zero 2 ht
  rw [div_eq_div_iff (mul_ne_zero ht2 ht2) ht2,
    ← mul_assoc (A.tr (i/j) * A.tr (a/b)), mul_left_inj' ht2]
  apply A.e.injective
  rw [map_add, map_mul, coord_linear, coord_linear, map_mul, coord_linear, coord_linear,
      map_mul, map_mul, trace_div_linear, trace_div_linear, map_pow, factored]
  ring

/-- Linear forms from two different rows of X separate the projective points. -/
theorem cross_ne (hc : c ≠ 1) {i j a b : U} (hij : i ≠ j) (hab : a ≠ b) :
    A.X c i a * A.X c j b ≠ A.X c i b * A.X c j a := by
  rw [Ne, ← CharTwo.add_eq_zero, minor A hc]
  exact div_ne_zero (mul_ne_zero (trace_div_ne A hij) (trace_div_ne A hab))
    (pow_ne_zero 2 (tau_ne hc))

end Coordinates

section Projective

variable [Fintype F] [Fintype U] [DecidableEq F] [CharP K 2] [CharP F 2]

def ratio (c : Fˣ) (i j a : U) : Option F :=
  if A.X c j a = 0 then none else some (A.X c i a / A.X c j a)

omit [Fintype F] [Fintype U] in
theorem ratio_injective (hc : c ≠ 1) {i j : U} (hij : i ≠ j) :
    Function.Injective (ratio A c i j) := by
  intro a b h
  by_contra hab
  apply cross_ne A hc hij hab
  unfold ratio at h
  split_ifs at h with ha hb hb
  · simp [ha,hb]
  · exact (div_eq_div_iff ha hb).mp (Option.some.inj h)

theorem ratio_bijective (hF : Fintype.card F = q) (hU : Fintype.card U = q + 1)
    (hc : c ≠ 1) {i j : U} (hij : i ≠ j) :
    Function.Bijective (ratio A c i j) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ratio_injective A hc hij, by rw [hU,Fintype.card_option,hF]⟩

omit [Fintype F] [Fintype U] [CharP K 2] [CharP F 2] in
theorem ratio_none (c : Fˣ) (i j a : U) :
    ratio A c i j a = none ↔ A.X c j a = 0 := by
  unfold ratio
  split <;> simp_all

/-- Each row has exactly one projective zero. -/
theorem unique_zero (hF : Fintype.card F = q) (hU : Fintype.card U = q + 1)
    (hc : c ≠ 1) (j : U) :
    ∃! a : U, A.X c j a = 0 := by
  obtain ⟨i, hij⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card U by
    rw [hU, ← hF]
    exact Nat.lt_succ_of_lt Fintype.one_lt_card) j
  have h := ratio_bijective A hF hU hc hij
  obtain ⟨a, ha⟩ := h.2 none
  refine ⟨a, (ratio_none A c i j a).mp ha, ?_⟩
  exact fun b hb => h.1 (((ratio_none A c i j b).mpr hb).trans ha.symm)

end Projective

section Matrix

variable [Fintype F] [Fintype U] [DecidableEq F] (χ : F →*₀ R)

theorem sum_all (hs : (∑ a : Fˣ, χ a.val) = 0) : ∑ x : F, χ x = 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : F => x ≠ 0) χ]
  have s : (∑ x : {a : F // a ≠ 0}, χ x.val) = 0 :=
    (Fintype.sum_equiv unitsEquivNeZero (fun a : Fˣ => χ a.val)
      (fun a : {a : F // a ≠ 0} => χ a.val) (fun _ => rfl)).symm.trans hs
  rw [s,zero_add]
  exact Finset.sum_eq_zero fun x _ => by rw [not_not.mp x.property,map_zero]

variable [CharP F 2] [CharP K 2]

theorem diagonal (hF : Fintype.card F = q) (hU : Fintype.card U = q + 1)
    (hc : c ≠ 1) (i : U) :
    (P A c χ * N A c χ) i i = q := by
  obtain ⟨z, hz, hu⟩ := unique_zero A hF hU hc i
  classical
  rw [Matrix.mul_apply]
  calc
    _ = ∑ a : U, ((1:R) - if a = z then 1 else 0) := by
      apply Fintype.sum_congr
      intro a
      change χ (A.X c i a) * χ ((A.X c a i)⁻¹) = _
      rw [X_symm A c a i, ← map_mul]
      by_cases ha : a = z
      · simp [ha,hz]
      · have hn : A.X c i a ≠ 0 := fun h => ha (hu a h)
        rw [mul_inv_cancel₀ hn,map_one,if_neg ha,sub_zero]
    _ = q := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hU,
        Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      simp

theorem off_diagonal (hF : Fintype.card F = q) (hU : Fintype.card U = q + 1)
    (hc : c ≠ 1) (hs : (∑ a : Fˣ, χ a.val) = 0) {i j : U} (hij : i ≠ j) :
    (P A c χ * N A c χ) i j = 0 := by
  rw [Matrix.mul_apply]
  let g : Option F → R := fun a => χ (a.getD 0)
  let E := Equiv.ofBijective (ratio A c i j) (ratio_bijective A hF hU hc hij)
  calc
    _ = ∑ a : Option F, g a := by
      apply Fintype.sum_equiv E
      intro a
      change χ (A.X c i a) * χ ((A.X c a j)⁻¹) = g (ratio A c i j a)
      rw [X_symm A c a j, ← map_mul]
      by_cases ha : A.X c j a = 0
      · simp [ratio, ha, g]
      · simp [ratio, ha, g, div_eq_mul_inv]
    _ = 0 := by
      rw [Fintype.sum_option]
      change χ 0 + ∑ x : F, χ x = 0
      rw [sum_all χ hs, map_zero,add_zero]

variable [DecidableEq U]

/-- The first matrix identity in (3). -/
theorem pn (hF : Fintype.card F = q) (hU : Fintype.card U = q + 1)
    (hc : c ≠ 1) (hs : (∑ a : Fˣ, χ a.val) = 0) :
    P A c χ * N A c χ = (q : R) • (1 : Matrix U U R) := by
  ext i j
  rw [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  split
  · next h => subst j; exact (diagonal A χ hF hU hc i).trans (mul_one _).symm
  · next h => exact (off_diagonal A χ hF hU hc hs h).trans (mul_zero _).symm

/-- The reverse product follows by symmetry and transposition. -/
theorem np (hF : Fintype.card F = q) (hU : Fintype.card U = q + 1)
    (hc : c ≠ 1) (hs : (∑ a : Fˣ, χ a.val) = 0) :
    N A c χ * P A c χ = (q : R) • (1 : Matrix U U R) := by
  have p : (P A c χ).transpose = P A c χ := by
    ext i a
    change χ (A.X c a i) = χ (A.X c i a)
    rw [X_symm]
  have n : (N A c χ).transpose = N A c χ := by
    ext i a
    change χ ((A.X c a i)⁻¹) = χ ((A.X c i a)⁻¹)
    rw [X_symm]
  have ht := congrArg Matrix.transpose (pn A χ hF hU hc hs)
  rwa [Matrix.transpose_mul,n,p,Matrix.transpose_smul,Matrix.transpose_one] at ht

end Matrix

end BinaryKummer.Orthogonality
