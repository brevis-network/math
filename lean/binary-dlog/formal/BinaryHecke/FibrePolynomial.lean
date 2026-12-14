import BinaryHecke.EvenCoordinates
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Polynomial equations for a Lang point and a quotient fibre

The Lang input is the ordinary curve equation at the marked point and
the slope for a sum of distinct abscissae. For the quotient, the index
type lists each pair of nonzero opposite points apart from the point of
order two. The geometrical summation of the two translates is checked
from their slopes. A monic polynomial of the predicted degree is
obtained after clearing denominators. For distinct nonzero abscissae
and nonzero c, no pole occurs as a root of this polynomial.
-/

namespace BinaryHecke.FibrePolynomial

open BinaryHecke.EvenCoordinates

variable {K : Type*} [Field K] [CharP K 2] {A c a w x y z r : K}

/-- The expression before dividing by the nonzero abscissa a. -/
def numerator (A c a w x z : K) : K :=
  x^3 + A*x^2 + c^2 + w^2 + w*(x+a) + (z+x+a+A)*(x+a)^2

theorem numerator_simple (hQ : onCurve A c a w) :
    numerator A c a w x z = z*(x+a)^2 + a*x^2 + (a^2+w)*x := by
  unfold numerator
  unfold onCurve at hQ
  grind

/-- The slope determines the ordinate used in the finite computation. -/
theorem ordinate_from_slope (ha : a ≠ 0) (h : onCurve A c x y)
    (hr : r*(x+a)=y+w) (hz : z = r^2+r+x+a+A) :
    y = numerator A c a w x z / a := by
  rw [eq_div_iff ha]
  unfold numerator
  unfold onCurve at h
  have hr₂ := congrArg (fun t => t^2) hr
  change (r*(x+a))^2=(y+w)^2 at hr₂
  grind

/-- The extra root of the affine elimination equation is accounted
for by the squared factor on the right. -/
theorem clear_ordinate (hQ : onCurve A c a w) :
    (numerator A c a w x z)^2 + a*x*(numerator A c a w x z) +
      a^2*(x^3+A*x^2+c^2) = (x+a)^2*translate c a x z := by
  rw [numerator_simple hQ]
  unfold translate
  unfold onCurve at hQ
  grind

theorem ordinate_equation (hQ : onCurve A c a w) (ha : a ≠ 0) :
    let g := numerator A c a w x z / a
    g^2+x*g+x^3+A*x^2+c^2 = ((x+a)/a)^2*translate c a x z := by
  dsimp only
  rw [div_pow,div_pow]
  field_simp
  convert clear_ordinate (x:=x) (z:=z) hQ using 1
  ring

/-- In the paired sum the ordinates of opposite points are w and w+a. -/
theorem paired_abscissae {r' z' : K} (hxa : x+a ≠ 0)
    (hr : r*(x+a)=y+w) (hr' : r'*(x+a)=y+(w+a))
    (hz : z = r^2+r+x+a+A) (hz' : z' = r'^2+r'+x+a+A) :
    z+z' = a*x/(x+a)^2 := by
  have h : r+r' = a/(x+a) := by
    rw [eq_div_iff hxa,add_mul,hr,hr']
    grind
  calc
    _ = (r+r')^2+(r+r') := by rw [hz,hz',CharTwo.add_sq]; grind
    _ = _ := by rw [h,div_pow]; field_simp; grind

theorem torsion_abscissa (hx : x ≠ 0) (he : onCurve A c x y)
    (hz : z = ((y+c)/x)^2+(y+c)/x+x+A) : z = c/x := by
  rw [hz,complete_square hx he]
  grind

section Poly

open Polynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def denom (t : ι → K) (s : Finset ι) : K[X] :=
  ∏ i ∈ s, (X + C (t i))^2

noncomputable def fibre (t : ι → K) (c z : K) : K[X] :=
  denom t univ * (X^2 + (C z * X + C c)) +
    ∑ i, C (t i) * X^2 * denom t (univ.erase i)

omit [CharP K 2] [Fintype ι] [DecidableEq ι] in
theorem denom_degree (t : ι → K) (s : Finset ι) :
    IsMonicOfDegree (denom t s) (s.card*2) := by
  unfold denom
  have hh (i : ι) : IsMonicOfDegree ((X + C (t i))^2) 2 :=
    (isMonicOfDegree_X_add_one (t i)).pow 2
  constructor
  · rw [natDegree_prod_of_monic _ _ (fun i _ => (hh i).monic)]
    simp only [(hh _).natDegree_eq, Finset.sum_const,smul_eq_mul]
  · exact monic_prod_of_monic _ _ (fun i _ => (hh i).monic)

omit [CharP K 2] in
theorem fibre_degree (t : ι → K) (c z : K) :
    IsMonicOfDegree (fibre t c z) (Fintype.card ι*2+2) := by
  have ha : IsMonicOfDegree (denom t univ) (Fintype.card ι*2) := by
    simpa only [card_univ] using denom_degree t univ
  have hb : IsMonicOfDegree (X^2+(C z * X + C c)) 2 := by
    apply (isMonicOfDegree_X_pow K 2).add_right
    have h := natDegree_C_mul_le z X
    rw [natDegree_X] at h
    exact lt_of_le_of_lt (natDegree_add_le_of_degree_le h
      (by rw [natDegree_C]; decide)) (by decide)
  apply (ha.mul hb).add_right
  apply lt_of_le_of_lt _ (show Fintype.card ι*2 < Fintype.card ι*2+2 by omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply le_trans natDegree_mul_le
  have hh := natDegree_C_mul_le (t i) (X^2)
  rw [natDegree_X_pow] at hh
  have hc : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [(denom_degree _ _).natDegree_eq,card_erase_of_mem hi, card_univ]
  omega

omit [CharP K 2] [Fintype ι] [DecidableEq ι] in
theorem denom_eval (t : ι → K) (s : Finset ι) (x : K) :
    (denom t s).eval x = ∏ i ∈ s, (x+t i)^2 := by
  simp only [denom,eval_prod,eval_pow,eval_add,eval_X,eval_C]

omit [CharP K 2] in
theorem fibre_eval (t : ι → K) (hx : x ≠ 0) (ht : ∀ i, x+t i ≠ 0) (c z : K) :
    (fibre t c z).eval x = x*(∏ i, (x+t i)^2) * (sumX t x + c/x + z) := by
  simp only [fibre,eval_add,eval_mul,denom_eval,eval_pow,eval_C,eval_X,eval_finsetSum]
  rw [sumX, add_right_comm x, add_right_comm (x+c/x), mul_add (x*(∏ i, (x+t i)^2)),Finset.mul_sum]
  congr 1
  · field_simp
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_prod_erase _ (fun j => (x+t j)^2) hi]
    have h := ht i
    field_simp

theorem fibre_root (t : ι → K) (hx : x ≠ 0) (ht : ∀ i, x+t i ≠ 0) (c z : K) :
    (fibre t c z).eval x = 0 ↔ sumX t x + c/x = z := by
  rw [fibre_eval t hx ht, mul_eq_zero_iff_left, CharTwo.add_eq_zero]
  exact mul_ne_zero hx (prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (ht i)))

omit [CharP K 2] in
theorem no_zero (t : ι → K) (hc : c ≠ 0) (ht : ∀ i, t i ≠ 0) (z : K) :
    (fibre t c z).eval 0 ≠ 0 := by
  have hn : (∏ i, (t i)^2) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (ht i))
  simpa [fibre,denom_eval,eval_finsetSum] using mul_ne_zero hn hc

theorem no_paired_pole (t : ι → K) (ht : ∀ i, t i ≠ 0) (hinj : Function.Injective t)
    (c z : K) (i : ι) :
    (fibre t c z).eval (t i) ≠ 0 := by
  simp only [fibre,eval_add,eval_mul,denom_eval,eval_pow,eval_C,eval_X,eval_finsetSum]
  have hzero : (∏ j, (t i+t j)^2) = 0 :=
    Finset.prod_eq_zero (mem_univ i) (by rw [CharTwo.add_self_eq_zero]; exact zero_pow (by decide))
  rw [hzero, zero_mul,zero_add,Finset.sum_eq_single_of_mem i (mem_univ i)]
  · refine mul_ne_zero (mul_ne_zero (ht i) (pow_ne_zero _ (ht i))) ?_
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply pow_ne_zero
    exact fun he => (Finset.mem_erase.mp hj).1 (hinj (CharTwo.add_eq_zero.mp he)).symm
  · intro j _ hj
    have hz : (∏ l ∈ univ.erase j, (t i+t l)^2) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩) ?_
      rw [CharTwo.add_self_eq_zero]
      exact zero_pow (by decide)
    rw [hz,mul_zero]

theorem fibre_root_iff (t : ι → K) (ht : ∀ i, t i ≠ 0) (hinj : Function.Injective t)
    (hc : c ≠ 0) (x z : K) :
    (fibre t c z).eval x = 0 ↔
      x ≠ 0 ∧ (∀ i, x+t i ≠ 0) ∧ sumX t x+c/x=z := by
  constructor
  · intro he
    have hx : x ≠ 0 := by rintro rfl; exact no_zero t hc ht z he
    have hn : ∀ i, x+t i ≠ 0 := by
      intro i h
      rw [CharTwo.add_eq_zero.mp h] at he
      exact no_paired_pole t ht hinj c z i he
    exact ⟨hx,hn,(fibre_root t hx hn c z).mp he⟩
  · rintro ⟨hx,hn,he⟩
    exact (fibre_root t hx hn c z).mpr he

end Poly

end BinaryHecke.FibrePolynomial
