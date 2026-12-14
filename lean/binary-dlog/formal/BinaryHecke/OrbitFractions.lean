import BinaryHecke.ParityProduct

/-!
# Partial fraction identities on a finite orbit

Two weights are needed in the application. Constant weight one selects
the full orbit and the natural cast of the index selects the odd orbit.
All hypotheses on the weights and the orbit are explicit.
-/

namespace BinaryHecke.OrbitFractions

open BinaryHecke.ParityProduct Finset

variable {K ι ι' : Type*} [Field K] [CharP K 2]

def frac (a x : K) := x/(x+a)

theorem difference {x a t : K} (c : K) (hx : x+t ≠ 0) (ha : a+t ≠ 0) (h : x+a ≠ 0) :
    frac a x * (term t c x + term t c a) =
      c/(a+t)^2 *((a+t)*(frac t x)^2+t*frac t x) := by
  unfold frac term
  field_simp
  grind

theorem weighted_term (s : Finset ι) (v b : ι → K) {a t c e : K}
    (hx : ∀ i ∈ s, v i+t ≠ 0) (ha : a+t ≠ 0) (h : ∀ i ∈ s, v i+a ≠ 0)
    (hb : ∀ i ∈ s, b i ^ 2 = b i) (he : e^2=e)
    (hs : ∑ i ∈ s, e*b i*frac t (v i) = 0) :
    ∑ i ∈ s, b i*frac a (v i)*(term t (e*c) (v i)+term t (e*c) a) = 0 := by
  have h' (i : ι) (hi : i ∈ s) :
      b i*frac a (v i)*(term t (e*c) (v i)+term t (e*c) a) =
        (c/(a+t)^2*(a+t))*(e*b i*frac t (v i))^2+
        (c/(a+t)^2*t)*(e*b i*frac t (v i)) := by
    rw [mul_assoc,difference _ (hx i hi) ha (h i hi),mul_pow,mul_pow,he,hb i hi]
    ring
  rw [sum_congr rfl h',sum_add_distrib,← mul_sum,← mul_sum,← CharTwo.sum_sq,hs]
  simp

variable [Fintype ι']

/-- The logarithmic derivative identity, proved termwise so it remains
valid in the presence of repeated values away from the denominators. -/
theorem orbit (s : Finset ι) (v b : ι → K) (t c e : ι' → K) (a B : K)
    (hx : ∀ i ∈ s, ∀ j, v i+t j ≠ 0) (ha : ∀ j, a+t j ≠ 0)
    (h : ∀ i ∈ s, v i+a ≠ 0)
    (hb : ∀ i ∈ s, b i ^ 2 = b i) (he : ∀ j, e j^2=e j)
    (hs : ∀ j, ∑ i ∈ s, e j*b i*frac (t j) (v i) = 0)
    (hv : ∀ i ∈ s, b i*whole t (fun j => e j*c j) (v i) = b i*B) :
    (∑ i ∈ s, b i*frac a (v i))*(B+whole t (fun j => e j*c j) a) = ∑ i ∈ s, b i*v i := by
  let f (i : ι) (j : ι') := b i*frac a (v i)*
    (term (t j) (e j*c j) (v i)+term (t j) (e j*c j) a)
  have hrow (i : ι) (hi : i ∈ s) :
      b i*frac a (v i)*(B+whole t (fun j => e j*c j) a) = b i*v i + ∑ j, f i j := by
    have hstep : b i*frac a (v i)*B =
        b i*frac a (v i)*whole t (fun j => e j*c j) (v i) := by
      rw [mul_right_comm,mul_right_comm (b i) _ (whole _ _ _),hv i hi]
    have hfirst : b i*frac a (v i)*(v i+a) = b i*v i := by
      rw [mul_assoc,frac,div_mul_cancel₀ _ (h i hi)]
    rw [mul_add,hstep,← mul_add,whole,whole,add_add_add_comm,mul_add,hfirst,
      ← sum_add_distrib,mul_sum]
  have hsum : ∑ i ∈ s, ∑ j, f i j = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    exact weighted_term s v b (c:=c j) (fun i hi => hx i hi j) (ha j) h hb (he j) (hs j)
  rw [sum_mul,sum_congr rfl hrow,sum_add_distrib,hsum,add_zero]

theorem correction_difference {x a t : K} (hx : x+t ≠ 0) (ha : a+t ≠ 0)
    (h : x+a ≠ 0) :
    (x*(t/(x+t))+a*(t/(a+t)))/(x+a) = t/(a+t)*(t/(x+t)) := by
  field_simp
  grind

end BinaryHecke.OrbitFractions
