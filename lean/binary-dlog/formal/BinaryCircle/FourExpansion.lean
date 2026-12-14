import BinaryCircle.JetLocal
import BinaryCircle.FourChord

/-!
# One more coefficient of the horizontal coordinate

At a finite point with nonzero abscissa z, write H for one plus the
tangent slope. The translated abscissa divided by z then has coefficients
1, 1, H, H+A, (1+A)H+A+z². The doubled point has coordinates
H²+H+A and H(H²+H+A)+z².
-/

namespace BinaryCircle.Plane.Local

open PowerSeries BinaryHecke.Model

variable {K : Type*} [Field K] [CharP K 2]

theorem S_three (a c : K) : coeff 3 (S a c) = 1 := by
  have he := congrArg (coeff 3) (S_eq a c)
  obtain ⟨_,h1,h2⟩ := S_coeff a c
  norm_num [coeff_succ_X_mul,coeff_X_pow_mul',coeff_C_mul,h1,h2] at he
  grind

theorem rho_three (a c z w : K) : coeff 3 (rho a c z w) = z+w*(1+a)+z*w := by
  have h := congrArg (coeff 3) (rho_eq a c z w)
  obtain ⟨s0,s1,s2⟩ := S_coeff a c
  obtain ⟨r0,r1,r2⟩ := rho_coeff a c z w
  simp only [inverseX,Covers.coeff_product,map_add] at h
  norm_num [Finset.sum_range_succ,coeff_X,coeff_X_pow,coeff_C,coeff_one,
    s0,s1,s2,S_three] at h
  simp only [← coeff_zero_eq_constantCoeff_apply] at h
  grind

theorem translatedX_four (a c z w : K) (h : BinaryHecke.Kloosterman.eqn a c z w) :
    coeff 4 (translatedX a c z w) = (1+a)*(z^2+z+w)+a*z+z^3 := by
  obtain ⟨h0,h1,h2⟩ := rho_coeff a c z w
  have h3 := rho_three a c z w
  obtain ⟨s0,_,_⟩ := S_coeff a c
  unfold BinaryHecke.Kloosterman.eqn at h
  simp only [translatedX,map_add,coeff_X_pow_mul',coeff_succ_X_mul]
  norm_num [sq,Covers.coeff_product,Finset.sum_range_succ,coeff_C,h0,h1,h2,h3,s0]
  grind

variable {k : Type*} [Field k] [Algebra k K] {A c : k} [DecidableEq K]

theorem tangent_data {P : Point K A c} (hp : x P ≠ 0) :
    ∃ H : K, x P^2+x P+y P=H*x P ∧
      x (2 • P) = H^2+H+algebraMap k K A ∧
      y (2 • P) = H*x (2 • P)+x P^2 := by
  have hn : P ≠ 0 := by
    intro h
    subst P
    exact hp rfl
  have h₂ : P+P ≠ 0 := by rwa [ne_eq,← two_nsmul,← x_eq_zero_iff]
  obtain ⟨m,b,hm,hb,hy,_,hz⟩ := Quartic.chord P P hn hn h₂
  rw [two_nsmul]
  exact ⟨m+1,by grind,by grind,by grind⟩

end BinaryCircle.Plane.Local
