import BinaryHecke.SlopeOrbit
import BinaryHecke.OrbitWeights

/-!
# The secant on the target curve

For two cosets distinct up to sign we prove distinctness of the image
abscissae and calculate the target secant directly from the two orbit
sums. The target constant coefficient is assumed to be nonzero. This
was proved from the Lang point in QuotientCoordinates.coefficient_ne.
-/

namespace BinaryHecke.SlopeFractions

open BinaryHecke.Model BinaryHecke.PairedSum BinaryHecke.SecantCocycle
  BinaryHecke.KernelOutside BinaryHecke.ParityKernel BinaryHecke.OrbitWeights
  BinaryHecke.OrbitFractions BinaryHecke.QuotientCoordinates BinaryHecke.SlopeOrbit
  BinaryHecke.EvenCoordinates Finset

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A C : k} {n : ℕ} {Q U V : Point K A C}

omit [DecidableEq K] in
private theorem corr_diff {ι : Type*} [Fintype ι] (t : ι → K) (p a : K)
    (hp : ∀ i, p+t i ≠ 0) (ha : ∀ i, a+t i ≠ 0) (h : p+a ≠ 0) :
    (p*correction t p + a*correction t a)/(p+a) =
      ∑ i, t i/(a+t i)*(t i/(p+t i)) := by
  rw [correction,correction,mul_sum,mul_sum,← sum_add_distrib,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl (fun i _ => by rw [← div_eq_mul_inv]; exact correction_difference (hp i) (ha i) h)

variable (hn : 0 < n) (hQ : addOrderOf Q = 2*n)

include hn hQ in
theorem expansion (h : Apart Q U V) :
    slope U V = (slopeSum Q n U+slopeSum Q n V)*frac (x V) (x U) + slopeSum Q n V +
      ∑ j, abscissa Q n j/(x V+abscissa Q n j)*(abscissa Q n j/(x U+abscissa Q n j)) := by
  obtain ⟨hu,ht,_⟩ := outside Q U hn hQ h.left
  obtain ⟨hv,hs,_⟩ := outside Q V hn hQ h.right
  rw [← corr_diff _ _ _ ht hs h.distinct,slope,slopeSum,slopeSum,frac]
  have := h.distinct
  field_simp
  grind

include hQ in
theorem pole_mean (hu : Outside Q U) (j : Fin (n-1)) :
    ∑ i ∈ range (2*n), abscissa Q n j/(x (U+i • Q)+abscissa Q n j) = 0 := by
  have hh := frac_zero hQ hu 1 0 (j.val+1) (by omega) (by omega) (zero_mul _)
  simp only [zero_mul,add_zero,one_mul] at hh
  have hs (i : ℕ) : abscissa Q n j / (x (U+i • Q)+abscissa Q n j) =
      1+frac (x ((j.val+1) • Q)) (x (U+i • Q)) := by
    rw [abscissa,frac]
    have := (hu.shift i).denom hQ (i:=j.val+1) (by omega) (by omega)
    field_simp
    grind
  simp_rw [hs]
  rw [sum_add_distrib,hh,add_zero,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),zero_mul,zero_mul]

include hn hQ in
theorem translated_slope (h : Apart Q U V) :
    slopeSum Q n (U+V) + slopeSum Q n U =
      (slopeSum Q n U+slopeSum Q n V) * F Q n U V + F₁ Q n U V := by
  let G := fun (i : ℕ) (j : Fin (n-1)) =>
    abscissa Q n j/(x V+abscissa Q n j)*(abscissa Q n j/(x (U+i • Q)+abscissa Q n j))
  have hg : ∑ i ∈ range (2*n), ∑ j, G i j = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    unfold G
    rw [← mul_sum,pole_mean hQ h.left j,mul_zero]
  have he (i : ℕ) :
      slope (U+i • Q) V =
      ((slopeSum Q n U+slopeSum Q n V)*frac (x V) (x (U+i • Q))+
        (i:K)*frac (x V) (x (U+i • Q)))+slopeSum Q n V+∑ j, G i j := by
    rw [expansion hn hQ (h.shift i),slope_shift hn hQ h.left,
      add_right_comm (slopeSum Q n U) (i:K),add_mul]
  rw [slope_add hn hQ h,cosetSum]
  simp_rw [he]
  rw [sum_add_distrib,hg,add_zero,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),zero_mul,zero_mul,add_zero,
    sum_add_distrib,← mul_sum]
  rfl

omit [DecidableEq K] in
private theorem solve {a b c d u v w f g B : K} (hB : B ≠ 0)
    (hc : c*(a+c)=B) (hd : d*(b+d)=B)
    (hf : f*(a+b)=a) (hg : g*(c+(b+d))=c)
    (hw : w+u=(u+v)*f+g) :
    a+b ≠ 0 ∧ (u+v+w)*(a+b)=(u*a+c)+(v*b+d) := by
  have hn : c+(b+d) ≠ 0 := by
    intro he
    rw [he,mul_zero] at hg
    rw [← hg,zero_mul] at hc
    exact hB hc.symm
  have he : g*(a+b)=c+d := by
    apply mul_right_cancel₀ hn
    rw [mul_right_comm,hg]
    grind
  constructor
  · intro hz
    rw [hz,mul_zero] at hf he
    have hab := CharTwo.add_eq_zero.mp hz
    have hcd := CharTwo.add_eq_zero.mp he.symm
    exact hn (by rw [← hab,← hf,hcd,zero_add,CharTwo.add_self_eq_zero])
  · calc
      _ = (((u+v)*f+g)+v)*(a+b) := by rw [← hw]; ring
      _ = _ := by rw [add_mul,add_mul,he,mul_assoc,hf]; grind

include hn hQ in
theorem target_slope (hB : B₁ Q n ≠ 0) (h : Apart Q U V) :
    X Q n U+X Q n V ≠ 0 ∧
      (slopeSum Q n U+slopeSum Q n V+slopeSum Q n (U+V))*(X Q n U+X Q n V) =
        Y Q n U+Y Q n V :=
  solve hB (parity_product Q U hn hQ h.left) (parity_product Q V hn hQ h.right)
    (full_orbit hn hQ h) (odd_orbit hn hQ h) (translated_slope hn hQ h)

end BinaryHecke.SlopeFractions
