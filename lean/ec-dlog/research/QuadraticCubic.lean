import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local calculations in quadratic-cubic.md. -/
namespace ECIdentity.QuadraticCubic
variable {F : Type*} [Field F]

theorem mobius (x y a b c : F) (hx : x-b ≠ 0) (hy : y-b ≠ 0) :
    (a+c/(y-b))-(a+c/(x-b))=c*(x-y)/((x-b)*(y-b)) := by
  field_simp
  ring

theorem root_eq (Y b m c : F) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hx : Y-b ≠ 0) (h : Y^p = -m-c/(Y-b)) :
    (Y-b)^(p+1)-(-m-b^p)*(Y-b)+c=0 := by
  rw [pow_succ, sub_pow_char, h]
  field_simp
  ring

theorem branch_difference (x y a b c : F) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hx : x-b ≠ 0) (hy : y-b ≠ 0) (hc : c ≠ 0)
    (xroot : x^p = -a-c/(x-b)) (yroot : y^p=a+c/(y-b)) :
    x^2-y^2=(y-b)*(x-b)/c*(x+y)^(p+1) := by
  rw [pow_succ (x+y) p, add_pow_char x y p, xroot, yroot]
  field_simp
  ring

theorem inv_change (S Z A l : F) (hz : Z-A ≠ 0) (hl : l ≠ 0)
    (hu : Z-A-l ≠ 0) :
    let W := fun z => S*(z-A+l)/(z-A-l)
    W (A+l^2/(Z-A))= -W Z := by
  dsimp
  rw [add_sub_cancel_left,
    show l^2/(Z-A)-l= -l*(Z-A-l)/(Z-A) by field_simp; ring]
  field_simp
  ring

theorem transported (Z A l : F) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hz : Z-A^p ≠ 0)
    (h : Z^p=A^p+(l^2)^p/(Z-A^p)) :
    (Z-A^p)^(p+1)-(A-A^p)^p*(Z-A^p)=l^(2*p) := by
  rw [pow_succ, sub_pow_char, sub_pow_char, h, pow_mul]
  field_simp
  ring

theorem cusp_sum (S A l : F) (h : -A-l ≠ 0) (h' : 1-A-l ≠ 0) :
    S*(-A+l)/(-A-l)+S*(1-A+l)/(1-A-l)=
    2*S*(A*(A-1)-l^2)/((-A-l)*(1-A-l)) := by
  field_simp
  ring

theorem cusp_pole (A l a : F) (h : a=A+l) (hf : l^2=A*(A-1)) :
    (2*a-1)*A=a^2 := by
  rw [h]
  linear_combination -hf

theorem section_square (J G R δ i l : F) (p e D : ℕ)
    (he : e*2=p-1) (hD : D*2=p+1)
    (hi : i^2= -1) (hG : G ≠ 0)
    (hR : R= -(J^(p*(p-1)))/(G^(p+1)))
    (hl : l=i*δ^D*J^(p*e)/G^D) :
    l^2=δ^(p+1)*R := by
  rw [hl, div_pow, mul_pow, mul_pow, hi, ← pow_mul δ, ← pow_mul J, ← pow_mul G,
      mul_assoc p e 2, he, hD, hR]
  field_simp

theorem ratio_square (x y c : F) (p e : ℕ)
    (hp : p=e*2+1) (hy : y ≠ 0) (h : x=c*y^p) :
    x/y=c*(y^e)^2 := by
  rw [h, hp, pow_succ, pow_mul]
  field_simp

theorem label_shift (j T : F) (p : ℕ) [Fact p.Prime] [CharP F p] :
    ((T+1)^p+j)^(p-1)=(T^p+(j+1))^(p-1) := by
  rw [add_pow_char T 1 p, one_pow, add_right_comm, add_assoc]

#print axioms mobius
#print axioms root_eq
#print axioms branch_difference
#print axioms inv_change
#print axioms transported
#print axioms cusp_sum
#print axioms cusp_pole
#print axioms section_square
#print axioms ratio_square
#print axioms label_shift
end ECIdentity.QuadraticCubic
