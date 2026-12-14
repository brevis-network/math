import BinaryCircle.FourExpansion

/-!
# Five local coefficients distinguish the doubled points

Normalize the two nonzero starting abscissae in a bilinear section.
The first five equations for a vanishing section then force equality
of the coordinates of the two doubled points. Ramification is handled
separately by the first four coefficients.
-/

namespace BinaryCircle.Plane.Local

open PowerSeries BinaryHecke.Model

variable {K : Type*} [Field K] [CharP K 2]

theorem fifth_algebra {a z r H J e t u f : K} (hn : e ≠ 0 ∨ t ≠ 0 ∨ u ≠ 0 ∨ f ≠ 0)
    (h₀ : e+t+u+f=0) (h₁ : t+u=0)
    (h₂ : e*(J+H+1)+t*H+u*J=0)
    (h₃ : t*(H+a)+u*(J+a)=0)
    (h₄ : e*(a*(H+J)+z^2+r^2+H*J)+t*((1+a)*H+a+z^2)+u*((1+a)*J+a+r^2)=0) :
    H^2+H+a = J^2+J+a ∧ H*(H^2+H+a)+z^2 = J*(J^2+J+a)+r^2 := by
  have heq := CharTwo.add_eq_zero.mp h₁
  subst u
  by_cases ht : t = 0
  · have he : e ≠ 0 := by grind
    have hh : J+H+1=0 := by
      apply mul_left_cancel₀ he
      grind
    have h : a*(H+J)+z^2+r^2+H*J=0 := by
      apply mul_left_cancel₀ he
      grind
    grind
  have heq : H=J := by
    apply mul_left_cancel₀ ht
    grind
  subst J
  have he : e=0 := by grind
  have hz : z^2=r^2 := by
    apply mul_left_cancel₀ ht
    grind
  rw [hz]
  exact ⟨rfl,rfl⟩

theorem finite_five (a c z w r v : K) (B : Raw K)
    (hz : BinaryHecke.Kloosterman.eqn a c z w)
    (hr : BinaryHecke.Kloosterman.eqn a c r v)
    (hv : ∀ i ≤ 4, coeff i (Covers.section B (translatedX a c z w,1)
      (translatedX a c r v,1)) = 0) :
    let H := z^2+z+w
    let J := r^2+r+v
    B.e*z*r+B.t*z+B.u*r+B.f=0 ∧ B.t*z+B.u*r=0 ∧
    B.e*(z*J+H*r+z*r)+B.t*H+B.u*J=0 ∧
    B.t*(H+a*z)+B.u*(J+a*r)=0 ∧
    B.e*(a*(H*r+J*z)+z^3*r+r^3*z+H*J)+
      B.t*((1+a)*H+a*z+z^3)+B.u*((1+a)*J+a*r+r^3)=0 := by
  obtain ⟨z₀,z₁,z₂,z₃⟩ := translatedX_coeff a c z w
  obtain ⟨r₀,r₁,r₂,r₃⟩ := translatedX_coeff a c r v
  have z₄ := translatedX_four a c z w hz
  have r₄ := translatedX_four a c r v hr
  have h₀ := hv 0 (by decide)
  have h₁ := hv 1 (by decide)
  have h₂ := hv 2 (by decide)
  have h₃ := hv 3 (by decide)
  have h₄ := hv 4 (by decide)
  simp only [Covers.section,mul_one,one_mul,map_add,coeff_C_mul]
    at h₀ h₁ h₂ h₃ h₄
  simp only [Covers.coeff_product] at h₀ h₁ h₂ h₃ h₄
  norm_num [Finset.sum_range_succ,coeff_one,coeff_C,z₀,z₁,z₂,z₃,z₄,r₀,r₁,r₂,r₃,r₄]
    at h₀ h₁ h₂ h₃ h₄
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [mul_assoc] using h₀
  · clear * - h₁
    grind
  · clear * - h₂
    grind
  · clear * - h₃
    grind
  · clear * - h₄
    grind

theorem infinite_four (a c z w : K) (B : Raw K) (hB : B.Nonzero) (hz : z ≠ 0)
    (hv : ∀ i ≤ 4, coeff i (Covers.section B (1,inverseX a c)
      (translatedX a c z w,1)) = 0) : False := by
  obtain ⟨z₀,z₁,z₂,z₃⟩ := translatedX_coeff a c z w
  obtain ⟨s₀,s₁,_⟩ := S_coeff a c
  have h₀ := hv 0 (by decide)
  have h₁ := hv 1 (by decide)
  have h₂ := hv 2 (by decide)
  have h₃ := hv 3 (by decide)
  simp only [Covers.section,mul_one,one_mul,map_add,coeff_C_mul]
    at h₀ h₁ h₂ h₃
  simp only [Covers.coeff_product] at h₀ h₁ h₂ h₃
  norm_num [Finset.sum_range_succ,coeff_one,coeff_C,z₀,z₁,z₂,z₃,inverseX,coeff_X_pow_mul',s₀,s₁]
    at h₀ h₁ h₂ h₃
  unfold Raw.Nonzero at hB
  grind

end BinaryCircle.Plane.Local
