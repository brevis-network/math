import BinaryTwo.Multiplicity
import BinaryTwo.BoundCard

/-!
# Common factors and a canonical minimum-degree pair

After centering, the two true polynomials divide the corresponding
components of every solution. The first component is normalized at
zero. Therefore minimizing just its degree recovers it exactly, and
evaluation at the sample points then determines the other component.
-/

namespace BinaryTwo.Factors

open BinaryHermite BinaryLog.Radix Polynomial

variable {K : Type*} [Field K] {d s : ℕ} {D D' A A' : K[X]} {u : K}
  {Ω : Finset K} {R : K → K}

/-- Distinct local orders combine into a single polynomial divisor. -/
theorem powers_of_orders (b : Fin d → K) (hb : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    (y : Fin d → ℕ) (ho : ∀ i, y i ≤ read b D i) : powers b y ∣ D := by
  apply BinaryHermite.Projection.powers_dvd _ _ hi
  intro i
  have hl : y i ≤ rootMultiplicity (-(b i)⁻¹) D := ho i
  exact (pow_dvd_pow_of_dvd (BinaryHermite.Projection.factor_dvd_root (hb i)) _).trans
    ((pow_dvd_pow _ hl).trans (pow_rootMultiplicity_dvd _ _))

/-- The zero-th value fixes the scalar ambiguity of equal-degree multiples. -/
theorem normalized_eq (hx : D.eval 0 = 1) (hy : D'.eval 0 = 1)
    (hdiv : D' ∣ D) (hdeg : D.natDegree ≤ D'.natDegree) : D = D' := by
  obtain ⟨P,rfl⟩ := hdiv
  rw [eval_mul,hy,one_mul] at hx
  have h₁ : D' ≠ 0 := fun h => by simp [h] at hy
  have h₂ : P ≠ 0 := fun h => by simp [h] at hx
  rw [natDegree_mul h₁ h₂] at hdeg
  rw [eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0),coeff_zero_eq_eval_zero,
    hx,map_one,mul_one]

/-- At nonzero table values the second polynomial is fixed by the first. -/
theorem right_unique (hcard : d*s < Ω.card) (hn : ∀ z ∈ Ω, R z ≠ 0)
    (h₁ : Fits d s Ω R D A) (h₂ : Fits d s Ω R D' A') (he : D = D') : A = A' := by
  subst D'
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (Subtype.val_injective : Function.Injective (fun z : Ω => z.val))
  · intro z
    rw [eval_sub,sub_eq_zero]
    exact mul_left_cancel₀ (hn z.val z.property)
      ((h₁.value _ z.property).symm.trans (h₂.value _ z.property))
  · rw [Fintype.card_coe]
    exact (natDegree_sub_le _ _).trans_lt ((max_le h₁.right h₂.right).trans_lt hcard)

theorem sample_nonzero (b : Fin d → K) (y : Fin d → ℕ) (hu : u ≠ 0)
    (hR : ∀ z ∈ Ω, R z = (actual b y u).eval z) (hn : ∀ z ∈ Ω, (F b).eval z ≠ 0) :
    ∀ z ∈ Ω, R z ≠ 0 := by
  intro z hz
  have h := hn z hz
  rw [F,eval_prod] at h
  rw [hR _ hz,actual,eval_mul,eval_C]
  exact mul_ne_zero hu (BinaryHermite.Projection.powers_eval_ne _ _
    (fun i => Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)))

variable [CharP K 2]

/-- Both divisibilities in the second interpolation step, including the
constant in the right polynomial. -/
theorem divisibility (sz : Size d s) (b : Fin d → K) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective b) (x : ℕ) (u : K) (hu : u ≠ 0)
    (hz : ∀ z ∈ Ω, z^(s*s)=z)
    (hF : ∀ z ∈ Ω, (F b).eval z ^ (s*s) = (F b).eval z)
    (hR : ∀ z ∈ Ω, R z = (actual b (unpack (s*s) d x) u).eval z)
    (hl : Divide.Bound d s Ω) (hfit : Fits d s Ω R D A)
    (hn : ∀ z ∈ Ω, (F b).eval z ≠ 0) (hc : Central s d x) :
    trueD s x b ∣ D ∧ trueA s x b u ∣ A := by
  have hord := Multiplicity.exact_of_fits sz b hb hi x u hu (hl.card sz) hz hF hR hl hfit hn hc
  constructor
  · exact powers_of_orders _ (fun i => pow_ne_zero s (hb i))
      (Multiplicity.raised_injective sz b hi) _ (fun i => (hord i).1)
  · obtain ⟨P,hP⟩ := powers_of_orders b hb hi (fun j => s-low s d x j) (D:=A)
      (fun i => (hord i).2)
    refine ⟨C u * P,?_⟩
    rw [trueA,mul_mul_mul_comm (C u⁻¹),← map_mul,inv_mul_cancel₀ hu,map_one,one_mul,hP]

/-- A pair is recovered by minimizing only the degree of the first
component. Even when there are several solutions the second component
of a minimizing solution is fixed. -/
theorem minimal_pair (sz : Size d s) (b : Fin d → K) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective b) (x : ℕ) (u : K) (hu : u ≠ 0)
    (hz : ∀ z ∈ Ω, z^(s*s)=z)
    (hF : ∀ z ∈ Ω, (F b).eval z ^ (s*s) = (F b).eval z)
    (hR : ∀ z ∈ Ω, R z = (actual b (unpack (s*s) d x) u).eval z)
    (hl : Divide.Bound d s Ω) (hfit : Fits d s Ω R D A)
    (hn : ∀ z ∈ Ω, (F b).eval z ≠ 0) (hc : Central s d x)
    (hdeg : D.natDegree ≤ (trueD s x b).natDegree) :
    D = trueD s x b ∧ A = trueA s x b u := by
  have ht := fits_true sz b x u hu hR
  have hdiv := (divisibility sz b hb hi x u hu hz hF hR hl hfit hn hc).1
  have he := normalized_eq hfit.one ht.one hdiv hdeg
  exact ⟨he,right_unique (hl.card sz) (sample_nonzero _ _ hu hR hn) hfit ht he⟩

/-- The two true polynomials also characterize the common divisors of
the entire affine family of solutions. -/
theorem common_iff (sz : Size d s) (b : Fin d → K) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective b) (x : ℕ) (u : K) (hu : u ≠ 0)
    (hz : ∀ z ∈ Ω, z^(s*s)=z)
    (hF : ∀ z ∈ Ω, (F b).eval z ^ (s*s) = (F b).eval z)
    (hR : ∀ z ∈ Ω, R z = (actual b (unpack (s*s) d x) u).eval z)
    (hl : Divide.Bound d s Ω) (hn : ∀ z ∈ Ω, (F b).eval z ≠ 0) (hc : Central s d x)
    (P Q : K[X]) :
    (∀ D A, Fits d s Ω R D A → P ∣ D ∧ Q ∣ A) ↔ P ∣ trueD s x b ∧ Q ∣ trueA s x b u := by
  constructor
  · exact fun h => h _ _ (fits_true sz b x u hu hR)
  · rintro ⟨hp,hq⟩ D A hfit
    obtain ⟨hD,hA⟩ := divisibility sz b hb hi x u hu hz hF hR hl hfit hn hc
    exact ⟨hp.trans hD,hq.trans hA⟩


omit [CharP K 2] in
/-- Proportional right components force equality of both normalized
pairs. Only injectivity of the Frobenius on the sample set is used. -/
theorem proportional (hcard : d*s < Ω.card) (hz : ∀ z ∈ Ω, z^(s*s)=z)
    (h₁ : Fits d s Ω R D A) (h₂ : Fits d s Ω R D' A')
    (c : K) (he : A = A' * C c) : D = D' ∧ A = A' := by
  have hi : Function.Injective (fun z : Ω => z.val^s) := by
    intro z w he
    have h := congrArg (fun a : K => a ^ s) he
    change (z.val^s)^s = (w.val^s)^s at h
    rw [← pow_mul,← pow_mul,hz _ z.property,hz _ w.property] at h
    exact Subtype.ext h
  have hd : D = D' * C c := by
    apply sub_eq_zero.mp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro z
      rw [eval_sub,eval_mul,h₁.value z.val z.property,h₂.value z.val z.property,he,
        eval_mul,eval_C,eval_C,mul_assoc,sub_self]
    · rw [Fintype.card_coe]
      apply (natDegree_sub_le _ _).trans_lt
      apply lt_of_le_of_lt _ hcard
      apply max_le h₁.left
      apply natDegree_mul_le.trans
      rw [natDegree_C,add_zero]
      exact h₂.left
  have hc := h₁.one
  rw [hd,eval_mul,h₂.one,eval_C,one_mul] at hc
  rw [hd,he,hc,map_one,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

/-- With the existing column order the solver minimizes the degree
of A. Its unknown leading scale is fixed by D(0)=1. -/
theorem minimal_right (sz : Size d s) (b : Fin d → K) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective b) (x : ℕ) (u : K) (hu : u ≠ 0)
    (hz : ∀ z ∈ Ω, z^(s*s)=z)
    (hF : ∀ z ∈ Ω, (F b).eval z ^ (s*s) = (F b).eval z)
    (hR : ∀ z ∈ Ω, R z = (actual b (unpack (s*s) d x) u).eval z)
    (hl : Divide.Bound d s Ω) (hfit : Fits d s Ω R D A)
    (hn : ∀ z ∈ Ω, (F b).eval z ≠ 0) (hc : Central s d x)
    (hdeg : A.natDegree ≤ (trueA s x b u).natDegree) :
    D = trueD s x b ∧ A = trueA s x b u := by
  have ht := fits_true sz b x u hu hR
  obtain ⟨P,hP⟩ := (divisibility sz b hb hi x u hu hz hF hR hl hfit hn hc).2
  have hne := hfit.right_ne (hl.card sz) hz
  rw [hP] at hne hdeg
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hne
  rw [natDegree_mul h₁ h₂] at hdeg
  exact proportional (hl.card sz) hz hfit ht (P.coeff 0)
    (hP.trans (congrArg _ (eq_C_of_natDegree_eq_zero (by omega : P.natDegree=0))))

end BinaryTwo.Factors
