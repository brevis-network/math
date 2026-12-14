import BinaryCircle.WeightOrders

/-!
# Evaluation off the support of a divisor

An evaluation of a nonzero fraction at a residue map is witnessed
by a numerator and denominator whose residues are both nonzero.
If the principal ideal of a fraction is a quotient of integral
ideals, neither contained in the kernel of the residue map, such a
witness exists. For point ideal products this applies at every
affine point outside the support of the divisor.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine FreeAbelianGroup
open scoped nonZeroDivisors

variable {k R K : Type*} [Field k] [CommRing R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Regular and nonzero evaluation at a residue homomorphism. -/
def At (ev : R →+* k) (f : Kˣ) (c : kˣ) : Prop :=
  ∃ a b : R, ev b ≠ 0 ∧ algebraMap R K a = f.val * algebraMap R K b ∧ ev a = c.val * ev b

namespace At

variable {ev : R →+* k} {f g : Kˣ} {c d : kˣ}

theorem unique (h : At ev f c) (h' : At ev f d) : c = d := by
  obtain ⟨a,b,hb,he,ha⟩ := h
  obtain ⟨x,y,hy,he',hx⟩ := h'
  have hr : a*y = x*b := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_mul, he, he', mul_assoc, mul_assoc, mul_comm (algebraMap R K b)]
  have ht := congrArg ev hr
  rw [map_mul, map_mul, ha, hx, mul_assoc, mul_assoc, mul_comm (ev y)] at ht
  exact Units.ext (mul_right_cancel₀ (mul_ne_zero hb hy) ht)

omit [IsFractionRing R K] in
theorem one (ev : R →+* k) : At ev (1 : Kˣ) 1 :=
  ⟨1,1, by simp, by simp, by simp⟩

omit [IsFractionRing R K] in
theorem mul (hf : At ev f c) (hg : At ev g d) : At ev (f*g) (c*d) := by
  obtain ⟨a,b,hb,he,ha⟩ := hf
  obtain ⟨x,y,hy,he',hx⟩ := hg
  refine ⟨a*x,b*y,by rw [map_mul]; exact mul_ne_zero hb hy,?_,?_⟩
  · rw [map_mul, map_mul, he, he', Units.val_mul, mul_mul_mul_comm]
  · rw [map_mul, map_mul, ha, hx, Units.val_mul, mul_mul_mul_comm]

omit [IsFractionRing R K] in
theorem inv (hf : At ev f c) : At ev f⁻¹ c⁻¹ := by
  obtain ⟨a,b,hb,he,ha⟩ := hf
  refine ⟨b,a,by rw [ha]; exact mul_ne_zero c.ne_zero hb,?_,?_⟩
  · rw [he, ← mul_assoc, Units.inv_mul, one_mul]
  · rw [ha, ← mul_assoc, Units.inv_mul, one_mul]

open FractionalIdeal in
theorem move {I J : Ideal R} {i j : (FractionalIdeal R⁰ K)ˣ}
    (hi : i.val = I) (hj : j.val = J) (he : toPrincipalIdeal R K f * j = i)
    {b : R} (hb : b ∈ J) : ∃ a ∈ I, algebraMap R K a = f.val * algebraMap R K b := by
  apply (mem_coeIdeal R⁰).mp
  rw [← hi, ← he, Units.val_mul, coe_toPrincipalIdeal, hj]
  exact mul_mem_mul (mem_spanSingleton_self _ _) (mem_coeIdeal_of_mem _ hb)

theorem exists_of_ratio {I J : Ideal R} {i j : (FractionalIdeal R⁰ K)ˣ}
    (hi : i.val = I) (hj : j.val = J) (he : toPrincipalIdeal R K f * j = i)
    (ha : ¬ I ≤ RingHom.ker ev) (hb : ¬ J ≤ RingHom.ker ev) : ∃ c, At ev f c := by
  have ht : toPrincipalIdeal R K f⁻¹ * i = j := by
    rw [map_inv, ← he, inv_mul_cancel_left]
  obtain ⟨a,hia,hna⟩ := Set.not_subset.mp ha
  obtain ⟨b,hjb,hnb⟩ := Set.not_subset.mp hb
  change ev a ≠ 0 at hna
  change ev b ≠ 0 at hnb
  obtain ⟨x,_,hx⟩ := move hi hj he hjb
  obtain ⟨y,_,hy⟩ := move hj hi ht hia
  have hr : x*y = b*a := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_mul, hx, hy, mul_mul_mul_comm, Units.mul_inv, one_mul]
  have hn : ev x ≠ 0 := by
    intro h
    have h' := congrArg ev hr
    rw [map_mul,map_mul,h,zero_mul] at h'
    exact mul_ne_zero hnb hna h'.symm
  exact ⟨Units.mk0 (ev x / ev b) (div_ne_zero hn hnb),x,b,hnb,hx,
    (div_mul_cancel₀ _ hnb).symm⟩

end At

variable {P : Type*} [DecidableEq k] {W : Affine k}

omit [DecidableEq k] in
theorem ratio_product {p : P → W.Point} {Z : FreeAbelianGroup P} {f : W.FunctionFieldˣ}
    (hf : Represents p Z f) :
    toPrincipalIdeal W.CoordinateRing W.FunctionField f *
      (∏ x ∈ Z.support, ideal (p x) ^ (-(coeff x Z)).toNat) =
        ∏ x ∈ Z.support, ideal (p x) ^ (coeff x Z).toNat := by
  rw [hf, product_expansion, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add]
  congr 1
  omega

omit [DecidableEq k] in
theorem coe_product (p : P → W.Point) (s : Finset P) (n : P → ℕ) :
    (∏ x ∈ s, ideal (p x)^n x).val = (∏ x ∈ s, integral (p x)^n x : Ideal W.CoordinateRing) := by
  rw [Units.coe_prod]
  change _ = FractionalIdeal.coeIdealHom W.CoordinateRing⁰ W.FunctionField _
  simp only [map_prod, map_pow, integral_coe, Units.val_pow_eq_pow_val]

theorem product_avoids (p : P → W.Point) (s : Finset P) (n : P → ℕ)
    {U : W.Point} (hU : U ≠ 0) (hs : ∀ x ∈ s, p x ≠ U) :
    ¬ (∏ x ∈ s, integral (p x)^n x) ≤ integral U := by
  have hm : (integral U).IsPrime := (integral_max hU).isPrime
  intro h
  obtain ⟨x,hx,he⟩ := hm.prod_le.mp h
  exact hs x hx (integral_le hU (Ideal.IsPrime.le_of_pow_le he))

theorem Represents.evaluates {p : P → W.Point} {Z : FreeAbelianGroup P} {f : W.FunctionFieldˣ}
    (hf : Represents p Z f) {U : W.Point} (hU : U ≠ 0) (hs : ∀ x ∈ Z.support, p x ≠ U)
    {ev : W.CoordinateRing →+* k} (hev : RingHom.ker ev = integral U) :
    ∃ c, At ev f c := by
  refine At.exists_of_ratio (coe_product p _ (fun x => (coeff x Z).toNat))
    (coe_product p _ (fun x => (-(coeff x Z)).toNat)) (ratio_product hf) ?_ ?_
  · rw [hev]
    exact product_avoids p Z.support _ hU hs
  · rw [hev]
    exact product_avoids p Z.support _ hU hs

end BinaryCircle.Weight.Divisors.Weierstrass
