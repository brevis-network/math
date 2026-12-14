import BinaryHecke.EvenCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The product of the two partial sums of translates

This is the field algebra for a cyclic quotient in characteristic two.
The finite index type contains one entry for each opposite pair and
one additional entry for the nonzero point of order two. Its abscissa
is zero. The geometric input is a weighted row identity at every other
entry. It will be obtained by translating the kernel and pairing terms.
-/

namespace BinaryHecke.ParityProduct

open Finset
variable {K ι : Type*} [Field K] [CharP K 2]

def term (a c x : K) : K := c*x/(x+a)^2
def pole (a x : K) : K := a^2/(x+a)^2
def entry (a b c e : K) : K := c*e/(a+b)^2

theorem term_mul_x {a c x : K} (h : x+a ≠ 0) :
    x*term a c x = c + pole a x*c := by
  unfold term pole
  field_simp
  grind

theorem term_mul {a b c e x : K} (ha : x+a ≠ 0) (hb : x+b ≠ 0) (hab : a ≠ b) :
    term a c x * term b e x = (pole a x + pole b x)*entry a b c e := by
  have hn : a+b ≠ 0 := fun h => hab (CharTwo.add_eq_zero.mp h)
  unfold term pole entry
  field_simp
  grind

omit [CharP K 2] in
theorem entry_symm (a b c e : K) : entry a b c e = entry b a e c := by
  rw [entry,entry,mul_comm c,add_comm a]

variable [Fintype ι]

/-- An abstract identity for the off-diagonal sum. Its diagonal is
cancelled by the cross-free squaring operation in characteristic two. -/
theorem cross_sum (g p b : ι → K) (M : ι → ι → K)
    (hb : ∀ i, b i ^ 2 = b i)
    (hs : ∀ i j, M i j = M j i)
    (hc : ∀ i j, i ≠ j → g i*g j = (p i + p j)*M i j) :
    (∑ i, b i*g i)^2 + (∑ i, b i*g i)*(∑ i, g i) =
      ∑ i, p i*(∑ j, (b i + b j)*M i j) := by
  classical
  have hr (i : ι) : b i*g i^2 + (∑ j, b i*g i*g j) =
      ∑ j, (p i * (b i*M i j) + p j * (b i*M i j)) := by
    have hh (j : ι) :
        (if i=j then b i*g i^2 else 0) + b i*g i*g j =
          p i*(b i*M i j)+p j*(b i*M i j) := by
      by_cases h : i=j
      · subst j
        simp only [if_true,pow_two,mul_assoc,CharTwo.add_self_eq_zero]
      · rw [if_neg h,zero_add,mul_assoc,hc i j h]
        ring
    have h := sum_congr (s₁:=univ) rfl (fun j _ => hh j)
    simpa only [sum_add_distrib,sum_ite_eq,mem_univ,if_true] using h
  rw [CharTwo.sum_sq,sum_mul_sum]
  simp only [mul_pow,hb]
  rw [← sum_add_distrib]
  simp_rw [hr,sum_add_distrib]
  rw [sum_comm (f:=fun i j => p j * (b i * M i j))]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [hs j i,add_mul,mul_add]

def oddPart (t c b : ι → K) (x : K) : K := ∑ i, b i*term (t i) (c i) x
def whole (t c : ι → K) (x : K) : K := x + ∑ i, term (t i) (c i) x

theorem product (t c b : ι → K) (x : K) (hinj : Function.Injective t)
    (hx : ∀ i, x+t i ≠ 0)
    (hb : ∀ i, b i ^ 2 = b i)
    (hr : ∀ i, t i ≠ 0 → b i*c i+
      (∑ j, (b i+b j)*entry (t i) (t j) (c i) (c j)) = 0) :
    oddPart t c b x * (whole t c x + oddPart t c b x) = ∑ i, b i*c i := by
  let g (i : ι) := term (t i) (c i) x
  let p (i : ι) := pole (t i) x
  let M (i j : ι) := entry (t i) (t j) (c i) (c j)
  let U := ∑ i, b i*g i
  have hcross : U^2+U*(∑ i, g i) = ∑ i, p i*(∑ j,(b i+b j)*M i j) :=
    cross_sum g p b M hb (fun i j => entry_symm _ _ _ _)
      (fun i j h => term_mul (hx i) (hx j) (fun he => h (hinj he)))
  have hid (i : ι) : x*(b i*g i)+p i*(∑ j,(b i+b j)*M i j) = b i*c i := by
    rw [mul_left_comm x,show x*g i = c i+p i*c i from term_mul_x (hx i)]
    by_cases h : t i = 0
    · simp [p,pole,h]
    · have hm : ∑ j, (b i+b j)*M i j = b i*c i := (CharTwo.add_eq_zero.mp (hr i h)).symm
      rw [hm,mul_add,mul_left_comm (b i) (p i),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  change U * ((x+∑ i, g i)+U) = _
  rw [show U * ((x+∑ i, g i)+U)=x*U+(U^2+U*(∑ i, g i)) by ring,hcross]
  unfold U
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => hid i)

theorem curve {A X Y L Z B : K} (hL : L^2+L=X+A)
    (hY : Y=L*X+Z) (hB : Z*(X+Z)=B) :
    Y^2+X*Y=X^3+A*X^2+B := by
  rw [hY,← hB,CharTwo.add_sq]
  grind

end BinaryHecke.ParityProduct
