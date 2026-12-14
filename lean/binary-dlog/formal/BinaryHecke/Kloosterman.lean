import BinaryHecke.KloostermanBasic

/-!
# The quadratic lifting identity for binary Kloosterman sums

Write each element of the quadratic field as x + t w, with w² + w = c
for a scalar c of absolute trace one. Its trace and norm are t and
x² + xt + c t². In the square of the base-field Kloosterman sum the
corresponding parameters are t and x² + xt. Pairing the two sums removes
the quadratic condition and gives an elementary orthogonality calculation.
-/

namespace BinaryHecke.Kloosterman

open Finset Orbit
variable {F K : Type*} [Field F] [Field K] [CharP F 2] [CharP K 2]
  [DecidableEq F] [DecidableEq K] [Fintype F] [Fintype K] {m : ℕ}

/-- Kloosterman summand, extended by zero at the origin. -/
def summand (m : ℕ) (C x : F) : ℤ := if x = 0 then 0 else sign m (x + C/x)

def kl (m : ℕ) (C : F) : ℤ := ∑ x : F, summand m C x

private def pairSign (m : ℕ) (C t n : F) : ℤ :=
  if n = 0 then 0 else sign m (t * (1+C/n))

private theorem multiply_summands (hc : Fintype.card F = 2^m) (C x y : F) :
    summand m C x * summand m C y = pairSign m C (x+y) (x*y) := by
  by_cases hx : x = 0
  · simp [summand,pairSign,hx]
  by_cases hy : y = 0
  · simp [summand,pairSign,hy]
  rw [summand,summand,pairSign,if_neg hx,if_neg hy,if_neg (mul_ne_zero hx hy),← sign_add hc]
  congr 1
  field_simp
  ring

private theorem square_sum (hc : Fintype.card F = 2^m) (C : F) :
    kl m C ^ 2 = ∑ t : F, ∑ x : F, pairSign m C t (x^2+x*t) := by
  rw [kl,pow_two,Fintype.sum_mul_sum]
  simp_rw [multiply_summands hc]
  rw [sum_comm (f := fun t x => pairSign m C t (x^2+x*t))]
  refine sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
  have he : x^2+x*(x+y) = x*y := by rw [mul_add,← add_assoc, sq,CharTwo.add_self_eq_zero,zero_add]
  change _ = pairSign m C (x+y) (x^2+x*(x+y))
  rw [he]

omit [Fintype K] [Fintype F] [CharP F 2] in
private theorem sign_of_trace (e : F →+* K) {u : K} {t : F} (he : u+u^(2^m)=e t) :
    sign (2*m) u = sign m t := by
  have ht : tr m (e t) = e (tr m t) := by simp [tr,map_sum,map_pow]
  simp only [sign,tr_double,he,ht,map_eq_zero]

omit [Fintype K] [Fintype F] [CharP F 2] in
private theorem summand_of_trace_norm (e : F →+* K) (C : F) (hC : C^(2^m)=C)
    {u : K} {t n : F} (ht : u+u^(2^m)=e t) (hn : u*u^(2^m)=e n) :
    summand (2*m) (e C) u = pairSign m C t n := by
  by_cases hu : u=0
  · have he : n = 0 := e.injective (by rw [← hn,hu,zero_mul,map_zero])
    simp [summand,pairSign,hu,he]
  have hv := pow_ne_zero (2^m) hu
  have hnn : n ≠ 0 := by
    apply (map_ne_zero e).mp
    rw [← hn]
    exact mul_ne_zero hu hv
  rw [summand,pairSign,if_neg hu,if_neg hnn]
  apply sign_of_trace e
  rw [add_pow_char_pow,div_pow,← map_pow,hC,map_mul,map_add,map_one,map_div₀,← ht,← hn]
  field_simp
  ring

section Basis

omit [DecidableEq F] [DecidableEq K] [CharP F 2] in
private theorem exists_basis (e : F →+* K)
    (hf : Fintype.card F = 2^m) (hk : Fintype.card K = (2^m)^2)
    {c : F} (hc : tr m c = 1) :
    ∃ w : K, w^2+w = e c ∧ w^(2^m) = w+1 := by
  have hfix : (e c)^(2^m) = e c := by rw [← map_pow,← hf,FiniteField.pow_card]
  have h0 := Anti.tr_even (by decide : Even 2) hfix
  obtain ⟨t,ht⟩ := Anti.trace_one (hk.trans (pow_mul (2:ℕ) m 2).symm)
  let w := Anti.sectionAS (m*2) t (e c)
  have hw : w^2+w=e c := Anti.sectionAS_spec h0 ht
  have hm : tr m (e c) = e (tr m c) := by simp [tr,map_sum,map_pow]
  have hw' := tr_sq_add m w
  rw [hw,hm,hc,map_one] at hw'
  refine ⟨w,hw,?_⟩
  grind

private def point (e : F →+* K) (w : K) (x t : F) : K := e x + e t*w

omit [Fintype K] [DecidableEq F] [DecidableEq K] [CharP F 2] in
private theorem point_trace (e : F →+* K) (hf : Fintype.card F = 2^m)
    {w : K} (hw : w^(2^m)=w+1) (x t : F) :
    point e w x t + (point e w x t)^(2^m) = e t := by
  have h (x : F) : (e x)^(2^m) = e x := by rw [← map_pow,← hf,FiniteField.pow_card]
  rw [point,add_pow_char_pow,mul_pow,h,h,hw]
  grind

omit [Fintype K] [DecidableEq F] [DecidableEq K] [CharP F 2] in
private theorem point_norm (e : F →+* K) (hf : Fintype.card F = 2^m)
    {c : F} {w : K} (hc : w^2+w=e c) (hw : w^(2^m)=w+1) (x t : F) :
    point e w x t * (point e w x t)^(2^m) = e (x^2+x*t+c*t^2) := by
  have h (x : F) : (e x)^(2^m) = e x := by rw [← map_pow,← hf,FiniteField.pow_card]
  rw [point,add_pow_char_pow,mul_pow,h,h,hw,map_add,map_add,map_pow,map_mul,map_mul,
      map_pow,← hc]
  grind

omit [DecidableEq F] [DecidableEq K] [CharP F 2] in
private theorem basis_bijective (e : F →+* K) (hf : Fintype.card F = 2^m)
    (hk : Fintype.card K = (2^m)^2) {w : K} (hw : w^(2^m)=w+1) :
    Function.Bijective (fun p : F × F => point e w p.2 p.1) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_prod,hf,hk,pow_two]⟩
  rintro ⟨t,x⟩ ⟨u,y⟩ h
  change point e w x t = point e w y u at h
  have htu : t=u := by
    apply e.injective
    rw [← point_trace e hf hw x t,h, point_trace e hf hw y u]
  subst u
  exact Prod.ext rfl (e.injective (add_right_cancel h))

omit [CharP F 2] in
private theorem quadratic_sum (e : F →+* K)
    (hf : Fintype.card F = 2^m) (hk : Fintype.card K = (2^m)^2)
    (C : F) {c : F} (hc : tr m c = 1) :
    kl (2*m) (e C) = ∑ t : F, ∑ x : F, pairSign m C t (x^2+x*t+c*t^2) := by
  obtain ⟨w,hc',hw⟩ := exists_basis e hf hk hc
  let E := Equiv.ofBijective _ (basis_bijective e hf hk hw)
  have hC : C^(2^m)=C := by rw [← hf, FiniteField.pow_card]
  rw [kl,← Equiv.sum_comp E, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
  exact summand_of_trace_norm e C hC (point_trace e hf hw x t) (point_norm e hf hc' hw x t)

end Basis

private theorem trace_norm_sum (hf : Fintype.card F = 2^m) {C : F} (hC : C ≠ 0) :
    ∑ t : F, ∑ n : F, pairSign m C t n = (Fintype.card F : ℤ) := by
  rw [sum_comm, sum_eq_single_of_mem C (mem_univ _)]
  · simp [pairSign,hC,CharTwo.add_self_eq_zero]
  · intro n _ hn
    by_cases h : n = 0
    · simp [h,pairSign]
    have hnz : (1:F)+C/n ≠ 0 := by
      intro he
      have h' := (div_eq_iff h).mp (CharTwo.add_eq_zero.mp he).symm
      exact hn (by simpa using h'.symm)
    simp only [pairSign, if_neg h, sign_orthogonality hf, if_neg hnz]

/-- The quadratic extension identity, proved by finite sums. -/
theorem quadratic (e : F →+* K)
    (hf : Fintype.card F = 2^m) (hk : Fintype.card K = (2^m)^2)
    {C : F} (hC : C ≠ 0) :
    kl m C ^ 2 + kl (2*m) (e C) = 2 * (Fintype.card F : ℤ) := by
  obtain ⟨c,hc⟩ := Anti.trace_one hf
  rw [square_sum hf, quadratic_sum e hf hk C hc, ← sum_add_distrib,
    ← trace_norm_sum hf hC, mul_sum]
  exact sum_congr rfl fun t _ => pair_fibre hf hc t (pairSign m C t)

end BinaryHecke.Kloosterman
