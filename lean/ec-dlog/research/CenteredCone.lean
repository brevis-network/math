import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer arithmetic at the two walls. All centered coordinates use
doubled numerators, so even b and points right on a wall are included. -/
namespace ECIdentity.CenteredCone

def D (b : ℤ) := b*b-1
def W (b w : ℤ) := 2*w-b+1
def X (b w i : ℤ) := D b*(2*i-1)-b*W b w
def Y (b w j : ℤ) := 2*D b*j-W b w
def E (b w i j : ℤ) := i*(i-1)+j*(j+1)+2*j*(w-b*i)
def left (b i j : ℤ) := 1+2*b*j-i
def right (b w i j : ℤ) := -1-2*w+2*b*i-j
def H (a : ℤ) := if 0≤a then (1:ℤ) else 0

theorem reflectLeft (b i j : ℤ) :
    left b (left b i j) j=i ∧ left b i j≠i := by
  unfold left
  simp only [mul_assoc 2 b]
  constructor <;> omega

theorem reflectRight (b w i j : ℤ) :
    right b w i (right b w i j)=j ∧ right b w i j≠j := by
  unfold right
  simp only [mul_assoc 2 b]
  constructor <;> omega

theorem flipLeft (b i j : ℤ) :
    (left b i j+j)%2=1-(i+j)%2 := by
  unfold left
  simp only [mul_assoc 2 b]
  omega

theorem flipRight (b w i j : ℤ) :
    (i+right b w i j)%2=1-(i+j)%2 := by
  unfold right
  simp only [mul_assoc 2 b]
  omega

theorem energyLeft (b w i j : ℤ) : E b w (left b i j) j=E b w i j := by
  unfold E left
  ring

theorem energyRight (b w i j : ℤ) : E b w i (right b w i j)=E b w i j := by
  unfold E right
  ring

theorem completeSquare (b w i j : ℤ) :
    (4*E b w i j+1)*(D b)^2 =
       D b*(W b w)^2+(X b w i)^2+(Y b w j)^2-2*b*X b w i*Y b w j := by
  unfold D X Y E W
  unfold D
  ring

theorem quadrant (x y : ℤ) (h : H y-H x≠0) : x*y≤0 := by
  unfold H at h
  split at h <;> split at h
  · omega
  · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
  · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  · omega

theorem positiveD (b : ℤ) (hb : 2≤b) : 0<D b := by
  unfold D
  nlinarith

theorem support (b w i j : ℤ) (hb : 2≤b)
    (h : H (Y b w j)-H (X b w i)≠0) :
    D b*(W b w)^2+(X b w i)^2+(Y b w j)^2 ≤
      (4*E b w i j+1)*(D b)^2 := by
  rw [completeSquare,mul_assoc (2*b)]
  have ht := mul_nonpos_of_nonneg_of_nonpos (show 0≤2*b by omega) (quadrant _ _ h)
  omega

theorem energyNonnegative (b w i j : ℤ) (hb : 2≤b)
    (h : H (Y b w j)-H (X b w i)≠0) :
    0≤E b w i j := by
  have hd := positiveD b hb
  have h0 := support b w i j hb h
  have h1 : 0≤(4*E b w i j+1)*(D b)^2 := by
    refine le_trans ?_ h0
    exact add_nonneg (add_nonneg (mul_nonneg hd.le (sq_nonneg _))
      (sq_nonneg _)) (sq_nonneg _)
  have := nonneg_of_mul_nonneg_left h1 (sq_pos_of_pos hd)
  omega

theorem wbound (b w i j K : ℤ) (hb : 2≤b)
    (h : H (Y b w j)-H (X b w i)≠0)
    (hk : E b w i j ≤ 2*K) : (W b w)^2≤D b*(8*K+1) := by
  have hd := positiveD b hb
  have h0 := support b w i j hb h
  have h1 := mul_le_mul_of_nonneg_right (show 4*E b w i j+1≤8*K+1 by omega)
    (sq_nonneg (D b))
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [h0,h1,sq_nonneg (X b w i),sq_nonneg (Y b w j)]

theorem periodicCoordinates (b w i j : ℤ) :
    X b (w+D b) (i+b)=X b w i ∧ Y b (w+D b) (j+1)=Y b w j := by
  unfold X Y W
  constructor <;> ring

theorem periodicEnergy (b w i j : ℤ) :
    E b (w+D b) (i+b) (j+1)=E b w i j+2*w+b*(b-1) := by
  unfold E D
  ring

theorem tightRadius (b x y R : ℤ) :
    x^2+y^2+2*b*x*y≤R ↔ (y+b*x)^2≤R+D b*x^2 := by
  unfold D
  constructor <;> intro h <;> linarith

section Pairing
open Finset
variable {ι R : Type*} [AddCommGroup R]

theorem cancellation (I : Finset ι) (f : ι → R) (s : ι → ι)
    (hm : ∀ i ∈ I,s i∈I) (ht : ∀ i ∈ I,s (s i)=i)
    (hn : ∀ i ∈ I,s i≠i) (ha : ∀ i ∈ I,f (s i)= -f i) :
    (∑ i ∈ I,f i)=0 := by
  refine sum_involution (fun i _ => s i) ?_ ?_ hm ?_
  · intro i hi
    rw [ha i hi,add_neg_cancel]
  · intro i hi _
    exact hn i hi
  · intro i hi
    exact ht i hi

end Pairing

section Triangular

theorem divided (b w h i j : ℤ) (he : E b w i j=h*(h-1)) :
    (h-i)*(h+i-1)=j*(j+1+2*(w-b*i)) := by
  unfold E at he
  linear_combination -he

theorem divisor (b w h i j : ℤ) (he : E b w i j=h*(h-1)) :
    j ∣ (h-i)*(h+i-1) := ⟨_, divided b w h i j he⟩

theorem triangular (h i : ℤ) (he : i*(i-1)=h*(h-1)) : i=h ∨ i=1-h := by
  have hh : (i-h)*(i+h-1)=0 := by linear_combination he
  rcases mul_eq_zero.mp hh with a|a
  · left; omega
  · right; omega

theorem nonzero_solutions (b w h i j : ℤ)
    (he : E b w i j=h*(h-1)) (hi : i=h ∨ i=1-h) :
    j=0 ∨ j=right b w i 0 := by
  have hz : j*(j+1+2*(w-b*i))=0 := by
    rw [← divided b w h i j he]
    rcases hi with rfl|rfl <;> ring
  rcases mul_eq_zero.mp hz with h0|h0
  · exact Or.inl h0
  · right
    unfold right
    linear_combination h0

theorem strict_factor (j k : ℤ)
    (hc : (0<j ∧ 0≤k) ∨ (j<0 ∧ k<0)) : 0<j*(j+1+2*k) := by
  rcases hc with ⟨hj,hk⟩|⟨hj,hk⟩
  · exact mul_pos hj (by omega)
  · exact mul_pos_of_neg_of_neg hj (by omega)

theorem reflectedX (b w i j : ℤ) :
    X b w (left b i j)=2*b*Y b w j-X b w i := by
  unfold X Y left
  ring

theorem reflectedY (b w i j : ℤ) :
    Y b w (right b w i j)=2*b*X b w i-Y b w j := by
  unfold X Y right D W
  ring

theorem smaller (b x y : ℤ) (hb : 2≤b) (hxy : 0<x*y)
    (hx : y^2≤x^2) (h : 0<x^2+y^2-2*b*x*y) :
    (2*b*y-x)^2 < x^2 := by
  have h1 : b*y*y < x*y := by
    apply lt_of_not_ge
    intro hn
    have hs : (x*y)^2≤(b*y*y)*(x*y) :=
      by simpa [pow_two] using mul_le_mul_of_nonneg_right hn hxy.le
    have hy : 0<y^2 := sq_pos_of_ne_zero (by intro hy; rw [hy,mul_zero] at hxy; omega)
    have he : x^2≤b*x*y := by
      apply le_of_mul_le_mul_right _ hy
      nlinarith only [hs]
    nlinarith only [he,hx,h]
  have hp := mul_pos (show 0<b by omega) (sub_pos.mpr h1)
  nlinarith only [hp]

theorem far_bound (b h w i : ℤ) (hb : 8≤b) (hh : 8≤h)
    (hw : 8*|W b w|≤b*h) (hshort : 8*|w-b*i|<b*h) :
    |i|≤2*h ∧ i≠h ∧ i≠1-h := by
  unfold W at hw
  have hw₁ := (le_abs_self (2*w-b+1))
  have hw₂ := (neg_le_abs (2*w-b+1))
  have hk₁ := le_abs_self (w-b*i)
  have hk₂ := neg_le_abs (w-b*i)
  have he : 2*|i|<h := by
    apply lt_of_mul_lt_mul_left _ (show 0≤b by omega)
    rcases le_total i 0 with hi|hi
    · rw [abs_of_nonpos hi]
      nlinarith
    · rw [abs_of_nonneg hi]
      nlinarith
  have h₁ := le_abs_self i
  have h₂ := neg_le_abs i
  omega

def OffList (b h w : ℤ) : Prop :=
  ∀ i j : ℤ, |i|≤2*h → i≠h → i≠1-h → j≠0 →
     (h-i)*(h+i-1)≠j*(j+1+2*(w-b*i))

theorem longIndex (b h w i j : ℤ) (hb : 8≤b) (hh : 8≤h)
    (hw : 8*|W b w|≤b*h) (ho : OffList b h w)
    (he : E b w i j=h*(h-1)) : b*h ≤ 8*|w-b*i| := by
  by_contra! hi
  obtain ⟨h1,h2,h3⟩ := far_bound b h w i hb hh hw hi
  by_cases hj : j=0
  · subst j
    have he' : i*(i-1)=h*(h-1) := by simpa [E] using he
    exact h3 ((triangular h i he').resolve_left h2)
  · exact ho i j h1 h2 h3 hj (divided b w h i j he)

end Triangular

#print axioms reflectLeft
#print axioms reflectRight
#print axioms flipLeft
#print axioms flipRight
#print axioms energyLeft
#print axioms energyRight
#print axioms completeSquare
#print axioms quadrant
#print axioms positiveD
#print axioms support
#print axioms energyNonnegative
#print axioms wbound
#print axioms periodicCoordinates
#print axioms periodicEnergy
#print axioms tightRadius
#print axioms cancellation
#print axioms divided
#print axioms divisor
#print axioms triangular
#print axioms nonzero_solutions
#print axioms strict_factor
#print axioms reflectedX
#print axioms reflectedY
#print axioms smaller
#print axioms far_bound
#print axioms longIndex

end ECIdentity.CenteredCone
